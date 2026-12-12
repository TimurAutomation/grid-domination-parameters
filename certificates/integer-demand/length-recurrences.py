"""Exact min-plus recurrence for complete infinite open-rectangle families.
All original profiles; hash is ONLY a candidate lookup, exact replay verifies equality."""
from pathlib import Path
import numpy as np
from itertools import product
import hashlib,json
INF=2**29
def domain(m,q):
 b=q+1
 P=np.array(list(product(range(b),repeat=m)),dtype=np.int16)
 K=len(P);mass=P.sum(axis=1).astype(np.int32)
 V=P.copy();V[:,1:]+=P[:,:-1];V[:,:-1]+=P[:,1:]
 need=np.zeros((K,K),dtype=np.int32)
 for i in range(m):need+=np.maximum(0,q-V[:,i,None]-P[None,:,i]).astype(np.int32)*b**(m-1-i)
 return P,mass,V,need
def initial(mass):
 dp=np.full((len(mass),len(mass)),INF,dtype=np.int32)
 dp[0,:]=mass
 return dp
def step(dp,m,q,mass,need):
 K=len(mass);b=q+1
 z=dp.T.copy().reshape((K,)+(b,)*m)
 # A ranges over coordinatewise upper orthant: cumulative minimum along each axis.
 for i in range(1,m+1):
  z[:]=np.flip(np.minimum.accumulate(np.flip(z,axis=i),axis=i),axis=i)
 z=z.reshape(K,K)
 return np.minimum(np.take_along_axis(z,need,axis=1)+mass,INF).astype(np.int32)
def verify_step(dp,m,q,P,mass,V,need):
 # Alternate suffix sweep, literal receiver check for a small exact set of coordinates.
 K=len(mass);b=q+1
 z=dp.T.copy().reshape((K,)+(b,)*m)
 for i in range(m,0,-1):
  for j in range(q-1,-1,-1):
   a=[slice(None)]*(m+1);c=a.copy();a[i]=j;c[i]=j+1
   np.minimum(z[tuple(a)],z[tuple(c)],out=z[tuple(a)])
 got=np.minimum(z.reshape(K,K)[np.arange(K)[:,None],need]+mass,INF)
 for B,C in [(0,0),(K-1,0),(0,K-1),(K//2,K//3),(K//3,K//2),(K-1,K-1)]:
  ok=np.all(P+V[B]+P[C]>=q,axis=1)
  assert got[B,C]==min(INF,int(dp[ok,B].min())+int(mass[C]))
 return got
def norm(dp):
 assert np.max(dp)<INF
 lo=int(dp.min());z=dp-lo
 return lo,hashlib.sha256(z.tobytes()).hexdigest()
def solve(m,q):
 P,mass,V,need=domain(m,q);K=len(P)
 dp=initial(mass);seen={};vals=[];checks=0
 # State range is bounded after three columns: any finite minimum can be
 # connected to any endpoint pair by a bridge with two all-q columns,
 # plus endpoint, at bounded additive cost. Finite normalized vectors
 # guarantee eventual repeat; diagnostic limit below is NOT a proof.
 for n in range(1,151):
  # cost of valid end with zero ghost C, min over B.
  end=step(dp,m,q,mass,need)[:,0]
  vals.append(int(end.min()))
  if n>=3:
   lo,h=norm(dp)
   if h in seen:
    old,base=seen[h];prev=initial(mass)
    for _ in range(1,old):prev=step(prev,m,q,mass,need)
    inc=lo-base
    assert np.array_equal(dp,prev+inc)
    assert inc>0 and n>old
    # Alternative exact transition from both equality states.
    a=verify_step(prev,m,q,P,mass,V,need);b=verify_step(dp,m,q,P,mass,V,need)
    assert np.array_equal(b,a+inc)
    assert np.array_equal(a,step(prev,m,q,mass,need))
    assert np.array_equal(b,step(dp,m,q,mass,need))
    checks+=12
    assert vals[n-1]==vals[old-1]+inc
    return dict(width=m,demand=q,states=K*K,start=old,period=n-old,increment=inc,values=vals[:n-1],equality_hash=h,base_min=base,repeat_min=lo,literal_transition_checks=checks,state='EXACT')
   seen[h]=(n,lo)
  nxt=step(dp,m,q,mass,need)
  if n<=3:
   assert np.array_equal(nxt,verify_step(dp,m,q,P,mass,V,need));checks+=6
  dp=nxt
 return dict(width=m,demand=q,state='UNKNOWN',observed=vals)
# independent exhaustive controls of initialization and wrap-free open boundaries.
for m,q in [(1,3),(2,2),(2,3)]:
 P,mass,V,need=domain(m,q);dp=initial(mass)
 for n in (1,2,3):
  v=int(step(dp,m,q,mass,need)[:,0].min());best=INF
  for x in product(range(q+1),repeat=m*n):
   f=np.array(x).reshape(m,n);E=f.copy();E[1:]+=f[:-1];E[:-1]+=f[1:];E[:,1:]+=f[:,:-1];E[:,:-1]+=f[:,1:]
   if np.min(E)>=q:best=min(best,int(f.sum()))
  assert v==best
  dp=step(dp,m,q,mass,need)
rows=[]
for m,q in [(3,q) for q in range(3,11)]+[(4,q) for q in range(3,6)]+[(5,3)]:
 r=solve(m,q);rows.append(r)
 print(r,flush=True)
 Path('rectangle-demand-open-recurrence.json').write_text(json.dumps(dict(status='PASS',records=rows,boundary='Exact if full state equality, not just output repeat; UNKNOWN diagnostic limits do not establish recurrence.'),indent=2),encoding='utf-8')
print(dict(exact=sum(r['state']=='EXACT' for r in rows),total=len(rows)),flush=True)
