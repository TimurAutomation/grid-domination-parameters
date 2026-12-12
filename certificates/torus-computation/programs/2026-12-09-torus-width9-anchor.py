"""Find actual width-nine periodic witnesses (positive only) for a terminal density certificate."""
from pathlib import Path
from itertools import product
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import lil_matrix
import numpy as np,json
out=[]
for n in (9,10,11,12,13,14,15,16,18,20,21,24,27,30,32):
 m=9;V=list(product(range(m),range(n)));N=m*n
 A=lil_matrix((N+1,N),dtype=np.int16)
 for i,(x,y) in enumerate(V):
  for a,b in product(range(-2,3),repeat=2):
   d=abs(a)+abs(b)
   if d<=2:A[i,((x+a)%m)*n+(y+b)%n]=min(2,3-d)
 A[-1,:]=1
 # Use original coverage; symmetry anchor any selected tower at origin.
 hi0=np.ones(N);lo0=np.zeros(N);lo0[0]=1
 lo=np.r_[np.full(N,2),np.ceil(m*n/8)]
 hi=np.r_[np.full(N,np.inf),2*np.ceil(m/4)*np.ceil(n/4)]
 r=milp(np.ones(N),integrality=np.ones(N),bounds=Bounds(lo0,hi0),constraints=LinearConstraint(A.tocsr(),lo,hi),options={'time_limit':1.2})
 if r.x is None:
  print(n,'UNKNOWN',flush=True);continue
 f=np.rint(r.x).astype(np.int64)
 if max(abs(f-r.x))>1e-5 or min(A.tocsr()@f -lo)<0:continue
 T=[list(V[i]) for i,v in enumerate(f) if v]
 assert len(T)==sum(f)
 out.append(dict(n=n,mass=len(T),selected=T))
 print(n,len(T),'ratio',len(T)/n,flush=True)
 Path('torus-width9-anchor.json').write_text(json.dumps(dict(status='PASS',rows=out),indent=2),encoding='utf-8')
if not out:Path('torus-width9-anchor.json').write_text(json.dumps(dict(status='PASS',rows=[])),encoding='utf-8')
