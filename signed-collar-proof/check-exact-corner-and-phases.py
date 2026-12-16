"""Independent closed-form repair of five actual corner receivers and envelope comparison.
No donor script execution or alteration; read pinned data and recompute actual loads.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
import ast,json,hashlib
from fractions import Fraction as Q
root=Path(__file__).parent;P=root.parent
def pinned(path,sha):
 b=path.read_bytes();assert hashlib.sha256(b).hexdigest()==sha,(path,hashlib.sha256(b).hexdigest());return b
source=pinned(root/'three-layer-arrays.py','e2bffed6bb2cf42fdcfd2263146a63829be57344592a1e067e78b8c453a33ca9')
T=ast.literal_eval(next(x.value for x in ast.parse(source.decode('utf-8-sig')).body if isinstance(x,ast.Assign) and any(isinstance(y,ast.Name) and y.id=='T' for y in x.targets)))
data=json.loads(pinned(root/'phase-optima.json','eb770637be12a370286e217b2b4982ae7e0fe753ba882ca3ca993501049ecec4'))
D={t:tuple(tuple(v-t for v in x) for x in rows) for t,rows in T.items()}
pts=((0,0),(0,1),(0,2),(1,0),(2,0))
def cross(i,j):return [(x,y) for x,y in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if x>=0 and y>=0]
def repair(d):
 a,b,c,e,f=d
 # additions at corner, tangential step1, normal step1.
 x=max(0,a-c-f,b-c,e-f)
 return x+c+f,(x,c,f)
def check_repair(d):
 # independent exhaustive cover of every maximal move, compare exact minimum.
 M=max(d);v,w=repair(d)
 for x,y,z in product(range(M+1),repeat=3):
  if x+y+z>=v:continue
  assert not (x+y+z>=d[0] and x+y>=d[1] and y>=d[2] and x+z>=d[3] and z>=d[4])
 x,y,z=w
 assert x+y+z>=d[0] and x+y>=d[1] and y>=d[2] and x+z>=d[3] and z>=d[4]
for d in product(range(5),repeat=5):check_repair(d)
print('closed-form repair controls',5**5,flush=True)
def raw_side(t,l,p):
 L=len(D[t][0]);k,j=divmod(l,L)
 return k*sum(map(sum,D[t]))+sum(row[(p+i)%L] for row in D[t] for i in range(j))
def corner(t,m,n,p,q,b,r):
 A=D[t];L=len(A[0])
 def f(i,j):return t+(A[i][(p+(n-1-j if r else j))%L] if i<3 else 0)+(A[j][(q+(m-1-i if b else i))%L] if j<3 else 0)
 return tuple(5*t-sum(f(a,c) for a,c in cross(i,j)) for i,j in pts) # SIGNED!
def raw(t,m,n,ps):
 return 2*0+raw_side(t,n,ps[0])+raw_side(t,n,ps[1])+raw_side(t,m,ps[2])+raw_side(t,m,ps[3])
def deficits(t,m,n,ps):
 return [corner(t,m,n,ps[b],ps[2+r],b,r) for b,r in product(range(2),repeat=2)]
def score(m,n,blocks):
 t=sum(x for x,_ in blocks);ds=[deficits(x,m,n,p) for x,p in blocks]
 d=[tuple(max(0,sum(z[c][i] for z in ds)) for i in range(5)) for c in range(4)]
 return sum(raw(x,m,n,p) for x,p in blocks)+sum(repair(z)[0] for z in d)
def actual(m,n,blocks):
 t=sum(x for x,_ in blocks);f=[[t]*n for _ in range(m)]
 for x,ps in blocks:
  L=len(D[x][0])
  for s,p in enumerate(ps):
   for j in range(n if s<2 else m):
    for d,row in enumerate(D[x]):
     i,k=((d,j),(m-1-d,j),(j,d),(j,n-1-d))[s]
     f[i][k]+=row[(p+j)%L]
 assert min(map(min,f))>=0
 def load(i,j):return sum(f[x][y] for x,y in cross(i,j) if x<m and y<n)
 ds={(i,j):max(0,5*t-load(i,j)) for i,j in product(range(m),range(n))}
 covered=set()
 for b,r in product(range(2),repeat=2):
  def pos(i,j):return (m-1-i if b else i,n-1-j if r else j)
  deficit=tuple(ds[pos(i,j)] for i,j in pts);covered.update(pos(i,j) for i,j in pts)
  for (i,j),v in zip(((0,0),(0,1),(1,0)),repair(deficit)[1]):
   x,y=pos(i,j);f[x][y]+=v
 assert all(not v or p in covered for p,v in ds.items())
 assert all(load(i,j)>=5*t for i,j in product(range(m),range(n)))
 assert sum(map(sum,f))-t*m*n==score(m,n,blocks)
def optim(t,m,n):
 L=len(D[t][0]);rh=[raw_side(t,n,p) for p in range(L)];rv=[raw_side(t,m,p) for p in range(L)]
 C=[[[tuple(max(0,x) for x in corner(t,m,n,p,q,b,r)) for q in range(L)] for p in range(L)] for b,r in product(range(2),repeat=2)]
 def solve(mode):
  V=[[[sum(z) if mode==0 else repair(z)[0] for z in row] for row in M] for M in C]
  return min((rh[a]+rh[b]+min(rv[c]+V[0][a][c]+V[2][b][c] for c in range(L))+min(rv[d]+V[1][a][d]+V[3][b][d] for d in range(L))) for a,b in product(range(L),repeat=2))
 return solve(0),solve(1)
index={}
for r in data['rows']:
 t,m,n,L=r['t'],r['m'],r['n'],r['L'];assert optim(t,m,n)==(r['pointwise'],r['joint_repair'])
 ps=tuple(r['phases']);assert score(m,n,[(t,ps)])==r['joint_repair']
 actual(m,n,[(t,ps)]);actual(m+L,n,[(t,ps)]);actual(m,n+L,[(t,ps)])
 index[t,m,n]=r
assert len(index)==190
print('donor all 190 residues and 570 literal rectangles independently matched',flush=True)
def entry(t,m,n):
 L=len(D[t][0]);a,b=8+(m-8)%L,8+(n-8)%L
 r=index[t,min(a,b),max(a,b)]
 ps=tuple(r['phases']);pp=tuple(r['pointwise_phases'])
 if a>b:ps=ps[2:]+ps[:2];pp=pp[2:]+pp[:2]
 inc=((m-a)//L+(n-b)//L)*r['increment']
 return r['joint_repair']+inc,r['pointwise']+inc,ps,pp
# Strong retained constructive envelope: exact RECT2, compatible q3, two q3 banks,
# literal q4 bank, area/perimeter, profile, and unrestricted demand partitions.
q3a=json.loads(pinned(root/'demand-three-period-ten-bank.json','8b6520aec9e60de0e747b086915fb7982e350303094774bad13b4275b807fbac'))
q3b=json.loads(pinned(root/'demand-three-signed-upper-bank.json','c0d90d803ef50a22bf37ed09f22b3d7c62506c7e797caa98f535bb2e8bf89534'))
q4=json.loads(pinned(root/'demand-four-upper-bank.json','22f82d97c4366066ce7de9c2a80a68633b7d5dc94093f8b22e43d0888e1dd367'))
def bank(rows,L,m,n,q,keys):
 r,k,e=keys
 v=[(q*m*n*L//5+z[k][0]*n+z[k][1]*m+z[e])//L for z in rows if z[r]==[m%L,n%L]]
 return min(v) if v else 10**20
def ceil(x):return -(-x.numerator//x.denominator) if isinstance(x,Q) else x
@lru_cache(None)
def prof_axis(k,t):
 # exact Thomas elimination of (3I+T)a=1.
 u=[Q(3)];v=[Q(1)]
 for _ in range(1,k):u.append(3-1/u[-1]);v.append(1-v[-1]/u[-2])
 a=[Q(0)]*k;a[-1]=v[-1]/u[-1]
 for i in range(k-2,-1,-1):a[i]=(v[i]-a[i+1])/u[i]
 h=0
 while 12*t*Q(2,5)**(h+1)>1:h+=1
 return tuple(ceil(5*t*x) if min(i+1,k-i)<=h else t for i,x in enumerate(a))
def profile(m,n,t):
 x=prof_axis(m,t);y=prof_axis(n,t)
 return n*sum(x)+m*sum(y)-t*m*n+2*sum(max(0,v-t) for v in x)+2*sum(max(0,v-t) for v in y)
def envelope(m,n,q,mode):
 a,b=sorted((m,n));U={1:(m*n+2*m+2*n)//5,2:(2*m*n+2*m+2*n+6)//5,3:(3*m*n+2*max(m,n)+4*min(m,n)+6)//5,4:(4*m*n+4*m+4*n+8)//5,5:m*n+2*((m+2)//3+(n+2)//3)}
 if a>=16:U[1]=min(U[1],(m+2)*(n+2)//5-4)
 if a>=18:U[2]=(2*m*n+2*m+2*n)//5-int(m%5==n%5==4)
 elif a>=13:
  E={13:{13,15,18,20},14:{15,17,22},15:{15,20,21},16:{16,17,19},17:{17}}
  U[2]=(2*m*n+2*m+2*n)//5-int(m%5==n%5==4)-int(b in E[a])
 elif a==11:U[2]=24*b//5+4-int(b in {14,15,17,19,20,24,25,29})
 elif a==12:U[2]=26*b//5+4-int(b==21)
 if a>=12:U[3]=min(U[3],bank(q3a['rows'],10,m,n,3,('residues','coefficients','constant')),bank(q3b['rows'],30,m,n,3,('residues','coefficients','constant')))
 if a>=14:
  if (m%5,n%5) in {(1,4),(2,4),(4,1),(4,2),(4,4)}:U[3]=min(U[3],(3*m*n+2*(m+n)+8)//5)
  U[4]=min(U[4],bank(q4,10,m,n,4,('res','k','e')))
 for t in range(1,q//5+1):U[5*t]=min(U.get(5*t,10**20),profile(m,n,t))
 for t in D:
  if 5*t<=q:
   j,p,_,_=entry(t,m,n);U[5*t]=min(U.get(5*t,10**20),t*m*n+(j if mode else p))
 dp=[0]+[10**20]*q
 for i in range(1,q+1):
  dp[i]=min(dp[i-k]+v for k,v in U.items() if k<=i)
 return dp[q]
# Exact q15/20/25 donor effects on a complete residue block with min>=18:
# avoid comparing to less complete small-size upper envelope.
counts={};examples=[]
for t in D:
 L=len(D[t][0]);gain=0;direct=0
 for m in range(18,18+L):
  for n in range(m,18+L):
   old=envelope(m,n,5*t,0);new=envelope(m,n,5*t,1)
   if new<old:
    gain+=1;examples.append((5*t,m,n,old,new))
 counts[t]=gain
print('strict improvement against retained strong envelope',counts,flush=True)
# New constructive shared repair across two independently optimized collar layers.
# Fixed phases are valid for all periodic extensions, and signed slacks can cancel.
newfam=[]
for a,b in [(3,3),(3,4),(3,5),(4,4),(4,5),(5,5)]:
 L=__import__('math').lcm(len(D[a][0]),len(D[b][0]))
 for m in range(18,18+L):
  for n in range(m,18+L):
   ja,pa,sa,ta=entry(a,m,n);jb,pb,sb,tb=entry(b,m,n)
   k=5*(a+b)
   # Check both chosen donor phase pairs and their orientation reversals.
   optsA={sa,ta};optsB={sb,tb}
   def reflected(p,t):
    # A pure normal reflection swaps parallel sides; no tangent reversal needed.
    return (p[1],p[0],p[2],p[3])
   optsA|={reflected(p,a) for p in list(optsA)};optsB|={reflected(p,b) for p in list(optsB)}
   best,ps,qs=min((score(m,n,[(a,p),(b,q)]),p,q) for p,q in product(optsA,optsB))
   old=envelope(m,n,k,1)
   if (a+b)*m*n+best<old:
    actual(m,n,[(a,ps),(b,qs)]);actual(m+L,n,[(a,ps),(b,qs)]);actual(m,n+L,[(a,ps),(b,qs)])
    newfam.append((k,m,n,L,old,(a+b)*m*n+best,a,b,ps,qs,best))
print('new cross-demand shared-repair families',len(newfam),'examples',newfam[:12],flush=True)
print('base examples',examples[:20],flush=True)
out={'donor_replay':190,'closed_form_controls':5**5,'strong_envelope_counts':counts,'base_examples':examples,'joint_families':newfam}
path=root/'corner-and-envelope-results.json'
raw=json.dumps(out,indent=2).encode()
if path.exists():assert path.read_bytes()==raw
else:path.write_bytes(raw)
print('result sha',hashlib.sha256(raw).hexdigest(),flush=True)
