"""Exact common dual certificate for arbitrary stacks of uniform signed collars.
Standard-library integer replay; no search over demand size or external executable.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
import ast,json,hashlib
root=Path(__file__).parent;P=root.parent
def pinned(path,sha):
 b=path.read_bytes();assert hashlib.sha256(b).hexdigest()==sha;return b
source=pinned(root/'three-layer-arrays.py','e2bffed6bb2cf42fdcfd2263146a63829be57344592a1e067e78b8c453a33ca9')
T=ast.literal_eval(next(x.value for x in ast.parse(source.decode('utf-8-sig')).body if isinstance(x,ast.Assign) and any(isinstance(y,ast.Name) and y.id=='T' for y in x.targets)))
data=json.loads(pinned(root/'phase-optima.json','eb770637be12a370286e217b2b4982ae7e0fe753ba882ca3ca993501049ecec4'))
D={t:tuple(tuple(v-t for v in x) for x in rows) for t,rows in T.items()}
pts=((0,0),(0,1),(0,2),(1,0),(2,0));swap=(0,3,4,1,2)
forms=[()]+[(i,) for i in range(5)]+[(1,4),(3,2),(2,4)]
# Each unit at any actual site can serve at most one receiver of any form.
for form in forms:
 assert all(abs(pts[i][0]-pts[j][0])+abs(pts[i][1]-pts[j][1])>=3 for i,j in product(form,repeat=2) if i!=j)
# All five relevant receivers and literal coverage; explicit closed-form dual
# agrees with the constructive repair even for signed raw deficits.
for d in product(range(-2,4),repeat=5):
 a,b,c,e,f=(max(0,x) for x in d)
 v=max(a,b+f,e+c,c+f)
 assert v==max(sum(d[i] for i in form) for form in forms)
 x=max(0,a-c-f,b-c,e-f)
 assert x+c+f==v
 print('',end='') if False else None
idx={(r['t'],r['m'],r['n']):r for r in data['rows']}
def optimum(t,m,n):
 L=len(D[t][0]);a,b=8+(m-8)%L,8+(n-8)%L
 r=idx[t,min(a,b),max(a,b)]
 return r['joint_repair']+((m-a)//L+(n-b)//L)*r['increment']
@lru_cache(None)
def signatures(t,l,p):
 A=D[t];L=len(A[0])
 raw=sum(A[d][(p+j)%L] for d in range(3) for j in range(l))
 ends=[]
 for reverse in (False,True):
  def f(i,j):return A[i][(p+(l-1-j if reverse else j))%L] if 0<=i<3 and 0<=j<l else 0
  ends.append(tuple(t*(i==0)-sum(f(x,y) for x,y in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1))) for i,j in pts))
 return raw,*ends
@lru_cache(None)
def side(t,l,vertical):
 L=len(D[t][0]);S=[signatures(t,l,p) for p in range(L)]
 fs=[tuple(swap[i] for i in f) if vertical else f for f in forms]
 return tuple(tuple(min(raw+sum(a[i] for i in u)+sum(b[i] for i in v) for raw,a,b in S) for v in fs) for u in fs)
def val(t,m,n,k):
 tl,tr,bl,br=k;H=side(t,n,False);V=side(t,m,True)
 return H[tl][tr]+H[bl][br]+V[tl][bl]+V[tr][br]
W=[]
for m in range(18,48):
 for n in range(m,48):
  opt=tuple(optimum(t,m,n) for t in (3,4,5))
  common=None
  for k in product(range(len(forms)),repeat=4):
   v=tuple(val(t,m,n,k) for t in (3,4,5))
   assert all(x<=y for x,y in zip(v,opt))
   if v==opt:
    common=k;break
  assert common is not None,(m,n,opt)
  for t,o in zip((3,4,5),opt):
   assert val(t,m+30,n,common)==o+2*sum(map(sum,D[t]))*(30//len(D[t][0]))
   assert val(t,m,n+30,common)==o+2*sum(map(sum,D[t]))*(30//len(D[t][0]))
  W.append([m,n,*common,*opt])
assert len(W)==465
out={'schema':'signed-collar.common-corner-dual/v1','forms':forms,'rows':W,'scope':'Every m,n>=8, any nonnegative multiplicities of t=3,4,5, arbitrary independent side phases and nonnegative repairs, exact within this collar class only'}
raw=json.dumps(out,separators=(',',':'),sort_keys=True).encode()
path=root/'common-corner-dual.json'
if path.exists():assert path.read_bytes()==raw
else:path.write_bytes(raw)
print('PASS 465 common dual witnesses, signed repair identities',6**5,'period controls',465*6,'SHA',hashlib.sha256(raw).hexdigest())
