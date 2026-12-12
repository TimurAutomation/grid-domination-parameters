"""Exact minimum-slack census for exceptional residues. No numerical solver."""
import json,sys,hashlib
from math import gcd
from pathlib import Path
import numpy as np
p=Path(sys.argv[1]);a=json.loads(p.read_bytes())
m,n,D,d,S=(a[k] for k in ('m','n','D','d','S'))
N=m*n;W=np.array(a['ray'],dtype=np.int64);X=np.array(a['inverse'],dtype=np.int64)
R=np.array(a['R'],dtype=np.int64);base=a['base'];Y=X.sum(axis=1)
A=np.array([[int(abs(i//m-j//m)+abs(i%m-j%m)<=1) for i in range(N)]for j in range(N)],dtype=np.int64)
assert min(W)>0 and min(Y)>0 and np.array_equal(A@X,D*np.eye(N,dtype=np.int64))
assert np.array_equal(A@W,np.full(N,d)) and W.sum()==S
assert np.all((R@A)%D==0) and base==sum(R)%D and d*base%D==0
order=sorted(range(N),key=lambda j:(-int(W[j]),j))
w=W[order];g=(-R[order])%D;cols=X[:,order]
# Independently compute suffix shortest paths using repeated doubling, then verify every edge.
INF=1<<50;H=np.full((N+1,D),INF,dtype=np.int64);H[N,0]=0
for j in range(N-1,-1,-1):
 h=H[j+1].copy();k=1;o=D//gcd(int(g[j]),D)
 while k<o:
  h=np.minimum(h,np.roll(h,int(k*g[j]%D))+int(k*w[j]));k*=2
 H[j]=h
 assert h[0]==0 and np.all(h<=H[j+1]) and np.all(h<=np.roll(h,int(g[j]))+w[j])
assert np.array_equal(H[0],np.array(a['minimum']))
for i in range(N):
 assert np.all(H[0]<=np.roll(H[0],int(-R[i]%D))+W[i])
out=[]
for row in a['base_results']:
 q=row['q'];f=np.array(row['f']);e=A@f-q
 assert min(f)>=0 and min(e)>=0 and int(W@e)==row['cost']==d*int(f.sum())-S*q
 B=int(H[0,q*base%D])
 if row['cost']==B:continue
 assert row['cost']==B+d
 nodes=leaves=0;z=np.zeros(N,dtype=np.int64);best=None;bestz=None
 def rec(j,u,b,num):
  global nodes,leaves,best,bestz
  nodes+=1
  if b==0:
   if u:return
   leaves+=1
   assert np.all((num+q*Y)%D==0)
   t=max(0,max((-int(x)+int(y)-1)//int(y) for x,y in zip(num,Y)))
   t=max(t,q);t+=(q-t)%d
   if best is None or t<best:best=t;bestz=z.copy()
   return
  if j==N:return
  for v in range(b//int(w[j])+1):
   rem=b-v*int(w[j]);u2=(u-v*int(g[j]))%D
   if H[j+1,u2]>rem:continue
   z[j]=v;rec(j+1,u2,rem,num+v*cols[:,j])
  z[j]=0
 rec(0,q*base%D,B,np.zeros(N,dtype=np.int64))
 assert best is not None and best>q
 e=np.zeros(N,dtype=np.int64);e[order]=bestz
 f=X@(best+e)//D
 assert np.array_equal(A@f,best+e) and min(f)>=0 and int(W@e)==B
 out.append(dict(residue=q%d,first_q=q,threshold=best,modular_cost=B,base_cost=row['cost'],leaves=leaves,nodes=nodes,f=f.tolist(),slack=e.tolist()))
 print('THRESHOLD',out[-1]['residue'],best,'nodes',nodes,'leaves',leaves,flush=True)
result=dict(status='PASS',source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),m=m,n=n,d=d,S=S,thresholds=out,base_count=len(a['base_results']),modular_exact_count=len(a['base_results'])-len(out))
Path(sys.argv[2]).write_text(json.dumps(result,indent=2),encoding='utf-8')
print('PASS',[(r['residue'],r['threshold']) for r in out])
