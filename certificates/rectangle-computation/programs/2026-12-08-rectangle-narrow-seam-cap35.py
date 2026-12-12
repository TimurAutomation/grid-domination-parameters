


"""Exact coupled triangular core growth, total corner excess budget <=1.
All actual low-C initial physical interfaces, both arm transitions, exact
cross sums on every core receiver left behind a growing antidiagonal.
No assumption of phase or recurrent endpoints."""
from pathlib import Path
import hashlib,json,struct,zlib,numpy as np
from collections import Counter
from functools import lru_cache
K=3**9;S=K*K
src=Path('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677'
D=dict(struct.iter_unpack('<QB',zlib.decompress(src.read_bytes())))
rev=lambda k:(k%K)*K+k//K
def E(k):return D.get(rev(k),0)-D.get(k,0)
def H(k):return D.get(rev(k),0)+D.get(k,0)
B=((np.arange(K)[:,None]//(3**np.arange(8,-1,-1)))%3).astype(np.int16)
profiles=[tuple(map(int,b)) for b in B]
v=B.copy();v[:,1:]+=B[:,:-1];v[:,:-1]+=B[:,1:]
@lru_cache(maxsize=20000)
def edges(k,g,cap):
 a,b=divmod(k,K)
 z=B[a]+v[b];z[-1]+=g
 lo=np.maximum(0,2-z)
 w=int(B[b,0]+(z+lo-2).sum())
 wmax=(cap+2-E(k)+4)//2
 if w>wmax:return ()
 out=[]
 def dfs(i,p,rem,inc):
  if i==9:
   k2=b*K+p;cost=2*(w+inc-1)+E(k)-E(k2)
   assert cost>=abs(H(k2)-H(k))
   if cost<=cap:out.append((k2,cost))
   return
  for x in range(int(lo[i]),min(2,int(lo[i])+rem)+1):
   q=x-int(lo[i]);dfs(i+1,3*p+x,rem-q,inc+q)
 dfs(0,0,wmax-w,0)
 return tuple(out)

raw=Path('rectangle-joint-corner-cap35.bin').read_bytes()
C={(a,b):c for a,b,c in struct.iter_unpack('<IIB',raw)}
assert min(C.values())==0 and max(C.values())<=5
CAP=5
dp={(a,b,(),()):c for (a,b),c in C.items()}
rows=[];banks={};marginals=[]
def project(dp):
 out={}
 for (a,b,p,q),c in dp.items():out[b]=min(out.get(b,6),c)
 return out
marginals.append(project(dp))
# Include all possible receiver excess, not just zero-core branches.
def diags(a,b,p,q,g,k,cap):
 def rec(u,i,c):
  if i==k:yield tuple(u),c;return
  up=q[i-1] if i>0 else profiles[a//K][-1]
  left=q[i] if i<k-1 else profiles[b//K][-1]
  low=2-p[i]-up-left-u[-1]
  for e in range((cap-c)//2+1):
   x=low+e
   if 0<=x<=2:yield from rec(u+[x],i+1,c+2*e)
 yield from rec([g],0,0)
for k in range(4):
 nxt={};visits=0
 for (a,b,p,q),c in dp.items():
  for g in range(3):
   for u,e in diags(a,b,p,q,g,k,CAP-c):
    for a2,x in edges(a,g,CAP-c-e):
     for b2,y in edges(b,u[-1],CAP-c-e-x):
      visits+=1;cost=c+e+x+y
      if cost>CAP:continue
      key=(a2,b2,u,p)
      nxt[key]=min(nxt.get(key,CAP+1),cost)
 dp=nxt;row=dict(t=k+1,states=len(dp),costs=dict(Counter(dp.values())),visits=visits)
 rows.append(row);marginals.append(project(dp));print('CAP35',row,flush=True)
 if k>=3:
  assert all(2<=c<=5 for c in dp.values())
  banks[k+1]=[dict(a=a,b=b,p=p,q=q,c=c) for (a,b,p,q),c in sorted(dp.items())]
 if not dp:break
 if len(dp)>500000:raise RuntimeError('RESOURCE')

mins=[0,0,0,1,2]
records=[]
for m in range(18,26):
 best=0;rr=[]
 for a in range(5):
  b=m-18-a
  if not 0<=b<=4:continue
  # Pair with cost <= 35+min(local lower) is complete in cap35.
  cutoff=5+min(mins[a],mins[b])
  vals=[c+marginals[b][rev(k)] for k,c in marginals[a].items() if rev(k) in marginals[b]]
  lower=min(cutoff+1,min(vals,default=100))
  rr.append([a,b,lower+60,min(vals,default=100)+60,cutoff+60])
  best=max(best,60+lower)
 records.append(dict(m=m,end_lower=best,allocations=rr))
 print('NARROW SEAM',m,best,rr,flush=True)
Path('rectangle-narrow-seam-cap35.json').write_text(json.dumps(dict(status='PASS',scope='Necessary paired local triangle lower by zero-length seam; original min18..25',marginal_counts=[len(x) for x in marginals],records=records),indent=2),encoding='utf-8')
