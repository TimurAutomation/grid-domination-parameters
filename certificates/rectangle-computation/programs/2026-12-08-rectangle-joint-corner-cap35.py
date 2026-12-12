"""Complete signed corner endpoint bank up to C=33 using exact shared-face quotient."""
from pathlib import Path
import hashlib,json,numpy as np,struct
from collections import Counter
from itertools import product
from functools import lru_cache
src=Path('programs/2026-12-08-rectangle-joint-signed-corner.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='1c6fc8eea048053bd9b25f3222066b1db8f7bebe6c8c4c2956dbe3b42da5ffe3'
exec(compile(src.read_text(encoding='utf-8').split('bank,visits=enumerate_prefix')[0],str(src),'exec'),globals())
CAP=35
bank,visits=enumerate_prefix(18,9,CAP//2,tab)
print('BANK',len(bank),visits,flush=True)
B=((np.arange(K)[:,None]//pw)%3).astype(np.int16)
B8=B[:,:8];last=B[:,-1];lastsets=[np.flatnonzero(last==i) for i in range(3)]
erows={}
for key in keys:
 A,b=divmod(key,K);v=d.get(b*K+A,0)-d.get(key,0)
 if v:erows.setdefault(A,[]).append((b,v))
assert sum(map(len,erows.values()))==2*len(ep)
@lru_cache(maxsize=256)
def evec(A):
 z=np.zeros(K,dtype=np.int16)
 rows=erows.get(A,[])
 if rows:
  k,v=np.array(rows).T;z[k]=v
 return z
def half(f):
 q=prefix(f,18)
 if q is None:return 1000000
 p,k=q;return p+int(end[k])
# Quotient is exact: outward physical profiles, first-eight face deficits,
# shared corner partial cross, and fixed charge determine all ghost costs.
# Keep least fixed charge for each simultaneous pair of face keys.
groups={};prune=Counter();seen=set()
for f,c in bank:
 z=cross(f)
 if np.any(z[:8,:8]<2):prune['infeasible']+=1;continue
 base=2*(int(f[0].sum())+int(f[:,0].sum())+int(np.maximum(0,z-2).sum()))
 if base-8>CAP:prune['raw']+=1;continue
 other=half(f.T)
 if c+other>CAP:prune['half']+=1;continue
 A=int(f[:,-1]@pw);Q=int(f[-1,:]@pw)
 x=(A,tuple(map(int,np.maximum(0,2-z[:8,-1]))))
 y=(Q,tuple(map(int,np.maximum(0,2-z[-1,:8]))))
 k=(min(x,y),max(x,y),max(0,2-int(z[-1,-1])))
 old=groups.get(k,1000000)
 groups[k]=min(base,old)
print('GROUPS',len(groups),'prune',dict(prune),flush=True)
del bank

# Exact sparse exception pricing: peer QAS bitmask method, simultaneous ghost
# pairs retained rather than independent marginal endpoints.
def mask(x):return int.from_bytes(np.packbits(x,bitorder='little').tobytes(),'little')
ALL=(1<<K)-1
digit=[[mask(B8[:,i]>=k) for k in range(3)] for i in range(8)]
tot=B8.sum(axis=1);sums=[mask(tot==k) for k in range(17)]
last_masks=[mask(last==k) for k in range(3)]
@lru_cache(maxsize=256)
def ex(A):
 rr=tuple(sorted(erows.get(A,())))
 return rr,sum(1<<b for b,c in rr)
@lru_cache(maxsize=2048)
def sparse(key):
 A,r=key;shift=-2*sum(r);feasible=ALL
 for i,j in enumerate(r):feasible&=digit[i][j]
 rr,emask=ex(A);normal=feasible&~emask;mins=[1000000]*3
 for j,mm in enumerate(last_masks):
  p=normal&mm
  for t,sm in enumerate(sums):
   if p&sm:mins[j]=2*t+shift;break
 special=[[],[],[]]
 for b,e in rr:
  if (feasible>>b)&1:
   j=int(last[b]);c=2*int(tot[b])+shift-e
   mins[j]=min(mins[j],c);special[j].append((b,c))
 return normal,shift,special,mins
def candidates(x,j,cap):
 normal,shift,special,_=x
 out=[];valid=normal&last_masks[j]
 for t,sm in enumerate(sums):
  c=2*t+shift
  if c>cap:break
  z=valid&sm
  while z:
   a=z&-z;z^=a;out.append((a.bit_length()-1,c))
 out.extend((b,c) for b,c in special[j] if c<=cap)
 return out
C={};feas=0;checks=0
for i,((x,y,r),base) in enumerate(sorted(groups.items())):
 X=sparse(x);Y=sparse(y);xm=X[3];ym=Y[3]
 jj=[[2*(a+b-r) if a+b>=r else 1000000 for b in range(3)] for a in range(3)]
 best=min(base+xm[a]+ym[b]+jj[a][b] for a in range(3) for b in range(3))
 assert best>=30
 # Independent dense checks: all of first64 + every 97th group.
 control=i<64 or i%97==0
 if control:
  def dense(a):
   A,r=a;v=B8-np.array(r)[None,:]
   return np.where((v>=0).all(axis=1),2*v.sum(axis=1)-evec(A),1000000)
  xx=dense(x);yy=dense(y)
  assert xm==[int(xx[kk].min()) for kk in lastsets]
  assert ym==[int(yy[kk].min()) for kk in lastsets]
  checks+=1
 if best>CAP:continue
 feas+=1
 for a,b in product(range(3),repeat=2):
  cap=CAP-base-jj[a][b]
  if xm[a]+ym[b]>cap:continue
  xs=candidates(X,a,cap-ym[b]);ys=candidates(Y,b,cap-xm[a])
  if control:
   assert dict(xs)=={int(k):int(xx[k]) for k in lastsets[a] if xx[k]<=cap-ym[b]}
   assert dict(ys)=={int(k):int(yy[k]) for k in lastsets[b] if yy[k]<=cap-xm[a]}
  for u,c in xs:
   for v,d0 in ys:
    w=base+c+d0+jj[a][b]
    if w>CAP:continue
    k=x[0]*K+u;l=y[0]*K+v;assert w>=30
    for q in ((k,l),(l,k)):C[q]=min(C.get(q,1000000),w)
 if (i+1)%10000==0:print('PRICED',i+1,len(C),flush=True)
print('CAP35 JOINT KEYS',len(C),dict(Counter(C.values())), 'feasible',feas,'dense controls',checks,flush=True)
assert min(C.values())==30
Path('rectangle-joint-corner-cap35.bin').write_bytes(b''.join(struct.pack('<IIB',a,b,c-30) for (a,b),c in sorted(C.items())))
Path('rectangle-joint-corner-cap35.json').write_text(json.dumps(dict(status='PASS',groups=len(groups),visits=visits,prune=dict(prune),joint_keys=len(C),hist=dict(Counter(C.values())),dense_controls=checks,feasible=feas,sha256=hashlib.sha256(Path('rectangle-joint-corner-cap35.bin').read_bytes()).hexdigest()),indent=2),encoding='utf-8')
