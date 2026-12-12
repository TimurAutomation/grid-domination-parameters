"""Exact cyclic quotient + suffix min-plus potentials + physical inverse branch.
Every low-cost absence is exhaustive, every upper is literal. No solver or search deadline.
Runs a specified rectangle, all q residues, then exact positive-ray addition."""
from fractions import Fraction as F
from math import gcd,lcm,ceil
from pathlib import Path
import numpy as np
import sys,json,time
def invdet(M):
 n=len(M);a=[[F(int(M[i,j])) for j in range(n)]+[F(i==j) for j in range(n)] for i in range(n)]
 det=F(1)
 for j in range(n):
  k=next(k for k in range(j,n) if a[k][j])
  if k!=j:a[j],a[k]=a[k],a[j];det=-det
  z=a[j][j];det*=z;a[j]=[x/z for x in a[j]]
  for k in range(n):
   if k==j:continue
   z=a[k][j]
   if z:a[k]=[x-z*y for x,y in zip(a[k],a[j])]
 assert det.denominator==1
 D=abs(int(det));X=[[D*x for x in r[n:]] for r in a]
 assert all(z.denominator==1 for row in X for z in row)
 return D,np.array(X,dtype=np.int64)
def inverse(m,n):
 N=m*n
 A=np.array([[int(abs(i//m-j//m)+abs(i%m-j%m)<=1) for j in range(N)] for i in range(N)],dtype=np.int64)
 V=np.eye(m,dtype=np.int64)+np.eye(m,k=1,dtype=np.int64)+np.eye(m,k=-1,dtype=np.int64)
 P=[np.zeros((m,m),dtype=np.int64),np.eye(m,dtype=np.int64)]
 for _ in range(n):P.append(-V@P[-1]-P[-2])
 D,B=invdet(P[n+1])
 T=np.hstack(P[n:0:-1]);X0=-B@T
 U=np.zeros_like(X0);X=[]
 for j in range(n):
  X.append(X0)
  rhs=np.zeros_like(X0);rhs[:,j*m:(j+1)*m]=D*np.eye(m,dtype=np.int64)
  U,X0=X0,rhs-V@X0-U
 assert not X0.any()
 X=np.vstack(X)
 assert np.array_equal(A@X,D*np.eye(N,dtype=np.int64))
 Y=X.sum(axis=1);assert min(Y)>0
 factor=gcd(D,*map(int,Y));d=D//factor;W=Y//factor
 assert np.array_equal(A@W,np.full(N,d))
 S=int(W.sum())
 # Certify one scalar congruence characterizes all signed integral solutions.
 R=None
 for row in X:
  row=row%D
  i=next((i for i,z in enumerate(row) if gcd(int(z),D)==1),None)
  if i is None:continue
  factorv=(X[:,i]*pow(int(row[i]),-1,D))%D
  if np.array_equal(X%D,(factorv[:,None]*row[None,:])%D):
   R=row.copy();break
 assert R is not None
 assert np.all((R@A)%D==0)
 g=(-R)%D;b=int(R.sum()%D)
 assert d*b%D==0
 return A,D,X,Y,d,W,S,g,b,R
def suffixes(g,W,D):
 N=len(W);INF=1<<50
 H=np.full((N+1,D),INF,dtype=np.int64);H[N,0]=0
 for j in range(N-1,-1,-1):
  a=H[j+1].copy();w=int(W[j]);z=int(g[j]);o=D//gcd(z,D);v=1
  while v<o:
   a=np.minimum(a,np.roll(a,z)+w)
   v*=2;z=z*2%D;w*=2
  # Infinity sentinel may grow only in a proposed term, minimum retains exact INF.
  H[j]=a
  assert H[j,0]==0 and np.all(H[j]<=H[j+1])
  assert np.all(H[j]<=np.roll(H[j],int(g[j]))+int(W[j]))
 assert np.all(H[0]<INF)
 for z,w in zip(g,W):assert np.all(H[0]<=np.roll(H[0],int(z))+int(w))
 return H
def solve(m,n):
 A,D,X,Y,d,W,S,g,base,R=inverse(m,n);N=len(W)
 order=np.array(sorted(range(N),key=lambda j:(-int(W[j]),j)),dtype=np.int64)
 ws=W[order];gs=g[order];cols=X[:,order].T.copy()
 H=suffixes(gs,ws,D)
 # For each physical coordinate, a safe exact upper on remaining signed gain per cost.
 scale=256;ub=np.zeros((N+1,N),dtype=np.int64)
 for j in range(N-1,-1,-1):
  ub[j]=np.maximum(ub[j+1],-((-scale*cols[j])//int(ws[j])))
 assert np.all(ub>=0)
 print('PARAMS',m,n,'quotient',D,'ray',d,'rho',str(F(S,d)),flush=True)
 counts={'nodes':0,'modular_pruned':0,'physical_pruned':0,'leaf_negative':0}
 results=[];costs=[None]*d;totalneg=0
 for q in range(3,d+3):
  target=q*base%D;lo=int(H[0,target]);assert (S*q+lo)%d==0
  z=np.zeros(N,dtype=np.int64);num0=q*Y
  # First feasible mass need not equal signed modular optimum.
  ceilv=(num0+D-1)//D;assert min(A@ceilv)>=q
  upper=int(ceilv.sum())*d-S*q
  assert upper>=lo and (upper-lo)%d==0
  start_nodes=counts['nodes'];excluded=[]
  def dfs(j,u,b,num):
   counts['nodes']+=1
   if H[j,u]>b:counts['modular_pruned']+=1;return None
   if np.any(scale*num+b*ub[j]<0):counts['physical_pruned']+=1;return None
   if b==0:
    if u:return None
    if np.min(num)<0:counts['leaf_negative']+=1;return None
    assert np.all(num%D==0)
    return z.copy(),num//D
   if j==N:return None
   w=int(ws[j]);g=int(gs[j])
   ts=np.arange(b//w+1,dtype=np.int64)
   rr=b-ts*w;uu=(u-ts*g)%D
   legal=ts[H[j+1,uu]<=rr]
   # Small signed correction first, retaining all alternatives.
   for v in legal:
    v=int(v);z[j]=v
    f=dfs(j+1,(u-v*g)%D,b-v*w,num+v*cols[j])
    if f is not None:return f
   z[j]=0
   return None
  # q-independent signed shortest cost; physical inverse now decides every gap.
  for B in range(lo,upper+1,d):
   z.fill(0);got=dfs(0,target,B,num0)
   if got is None:
    excluded.append(B);totalneg+=1
    print('EXCLUDED',m,n,q,'cost',B,'nodes',counts['nodes']-start_nodes,flush=True)
    continue
   zr,f=got;e=np.zeros(N,dtype=np.int64);e[order]=zr
   # Variables past the early terminal may retain stale values in z; recompute
   # literal residual, and require that the actual physical cost matches B.
   e=A@f-q
   assert min(f)>=0 and min(e)>=0 and int(f.sum())*d==S*q+B
   assert int(W@e)==B and (int(g@e)-target)%D==0
   assert np.array_equal(X@(q+e),D*f)
   costs[q%d]=B
   threshold=max(F(0),*(F(-int(a),int(b)) for a,b in zip(X@e,Y)))
   t0=ceil(threshold);t0+=(q-t0)%d;assert t0<=q
   results.append(dict(q=q,modular_cost=lo,cost=B,excluded=excluded,first_seed=t0,f=f.tolist(),slack=e.tolist(),nodes=counts['nodes']-start_nodes))
   # If B>lo, a later demand may improve. Do not assume exact all-demand
   # periodicity for an unattainable modular optimum at the first q.
   break
  else:raise AssertionError(('rounding upper not found',m,n,q))
  if q%10==0 or q==d+2:print('BASE',m,n,q,'/',d+2,'nodes',counts['nodes'],'excluded',totalneg,flush=True)
 # Exact original periodic formula if every residue attains its signed minimum.
 exact=all(row['cost']==row['modular_cost'] for row in results)
 # If first q has extra cost, only claim its own exact value until first modular
 # optimum threshold evaluated. Direct exact tail from a signed shortest word.
 tails=[]
 for row in results:
  if row['cost']==row['modular_cost']:continue
  q=row['q'];u=q*base%D;B=row['modular_cost'];zz=np.zeros(N,dtype=np.int64)
  for j in range(N):
   w=int(ws[j]);g=int(gs[j]);v=next(v for v in range(B//w+1) if H[j+1,(u-v*g)%D]==B-v*w)
   zz[j]=v;u=(u-v*g)%D;B-=v*w
  assert u==B==0
  e=np.zeros(N,dtype=np.int64);e[order]=zz
  threshold=max(F(0),*(F(-int(a),int(b)) for a,b in zip(X@e,Y)))
  t=max(q,ceil(threshold));t+=(q-t)%d
  f=(X@(t+e))//D;assert np.array_equal(A@f,t+e) and min(f)>=0
  tails.append(dict(residue=q%d,first_known_tail=t,modular_cost=row['modular_cost'],f=f.tolist(),slack=e.tolist()))
 corr=[(S*r+c)//d-ceil(F(S*r,d)) for r,c in enumerate(costs)]
 out=dict(status='PASS',m=m,n=n,D=D,d=d,S=S,ray=W.tolist(),inverse=X.tolist(),R=R.tolist(),base=base,order=order.tolist(),minimum=H[0].tolist(),base_results=results,tail_seeds=tails,all_residues_exact_from_q3=exact,corrections=corr,counts=counts,edge_checks=D*N)
 Path(f'rectangle-suffix-inverse-{m}x{n}.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
 print('RESULT',m,n,'exact',exact,'hist',{c:corr.count(c) for c in sorted(set(corr))},'nonmodular_prefix',len(tails),'counts',counts,flush=True)
if __name__=='__main__':solve(*map(int,sys.argv[1:]))
