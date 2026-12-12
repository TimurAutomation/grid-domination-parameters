"""Complete signed corner endpoint bank up to C=33 using exact shared-face quotient."""
from pathlib import Path
import hashlib,json,numpy as np,struct
from collections import Counter
from functools import lru_cache
src=Path('programs/2026-12-08-rectangle-joint-signed-corner.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='1c6fc8eea048053bd9b25f3222066b1db8f7bebe6c8c4c2956dbe3b42da5ffe3'
exec(compile(src.read_text(encoding='utf-8').split('bank,visits=enumerate_prefix')[0],str(src),'exec'),globals())
CAP=33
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
@lru_cache(maxsize=256)
def line(a):
 A,r=a
 r=np.array(r,dtype=np.int16)
 delta=B8-r[None,:]
 ok=(delta>=0).all(axis=1)
 cost=2*delta.sum(axis=1)-evec(A)
 return np.where(ok,cost,1000000)

C={};hist=Counter()
for (x,y,r),base in sorted(groups.items()):
 xx=line(x);yy=line(y)
 xm=np.array([xx[kk].min() for kk in lastsets]);ym=np.array([yy[kk].min() for kk in lastsets])
 jj=np.array([[2*max(0,i+j-r) if i+j>=r else 1000000 for j in range(3)] for i in range(3)])
 vx=base+xx+(jj+ym[None,:]).min(axis=1)[last]
 for u in np.flatnonzero(vx<=CAP):
  vy=base+xx[u]+yy+jj[last[u],last]
  for v in np.flatnonzero(vy<=CAP):
   a=x[0]*K+int(u);b=y[0]*K+int(v);c=int(vy[v]);assert c>=30
   for key in ((a,b),(b,a)):C[key]=min(C.get(key,1000000),c)
print('JOINT KEYS',len(C),dict(Counter(C.values())),flush=True)
assert min(C.values())==30

Path('rectangle-joint-corner-cap33.bin').write_bytes(b''.join(struct.pack('<IIB',a,b,c-30) for (a,b),c in sorted(C.items())))

