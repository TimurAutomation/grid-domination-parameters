"""Literal exact core fill for final four cases and conditional local tasks."""
from pathlib import Path
import numpy as np,struct,json,zlib,hashlib
from itertools import product
from collections import Counter
src=Path('programs/2026-12-08-rectangle-final-nine-core-filter.py')
exec(compile(src.read_text(encoding='utf-8').split("data=json.loads(Path('rectangle-final-nine-collars.json')")[0],str(src),'exec'),globals())
def canon(t,a,b,p,q):
 x=(t,a,b,tuple(p),tuple(q));y=(t,b,a,tuple(reversed(p)),tuple(reversed(q)))
 return min(x,y)
def make(t,a,b,p,q,l):
 assert a>=0 and b>=0
 return canon(t,a,b,p,q),l
cases={}
d=json.loads(Path('rectangle-square20-balanced.json').read_bytes())
rows=[]
for z in d['cases']:
 for g,v,cs in z['core']:
  tasks=[make(1,a,b,(g[i],),(),v[i]) for i,(a,b) in enumerate(z['keys'])]
  rows.append(dict(tasks=tasks,other=sum(cs),budget=134,core=g))
cases['20x20']=rows
filt=json.loads(Path('rectangle-final-nine-core-filter.json').read_bytes())
for name in ('20x23','21x21','21x22'):
 dat=filt[name];m,n=map(int,name.split('x'));B,a,b=dat['B'],dat['a'],dat['b'];G=geom(m,n,a,b);N,ext,R,H,V,coef,core,CS,sides=G;h=m-18;w=n-18;rows=[];checks=0
 for row in dat['collars']:
  F=np.full(m*n,-1,dtype=np.int16);kk,v=zip(*row);F[list(kk)]=v
  corner,paid=calc(m,n,a,b,F,G)
  assert all(x[1] is not None for x in corner)
  known=np.zeros(len(core),dtype=np.int16);unknown=known.copy()
  charged=set.union(*R);extra=np.array([k not in charged for k in core]).reshape(h,w)
  for ii,k in enumerate(core):
   for j in N[k]:
    if j in CS:continue
    if F[j]<0:unknown[ii]+=1
    else:known[ii]+=F[j]
  f=F[core];u=np.flatnonzero(f<0)
  NN=3**len(u);checks+=NN
  z=np.broadcast_to(f,(NN,len(f))).copy()
  z[:,u]=(np.arange(NN,dtype=np.int64)[:,None]//3**np.arange(len(u)))%3
  z=z.reshape(-1,h,w);s=z.copy();s[:,1:]+=z[:,:-1];s[:,:-1]+=z[:,1:];s[:,:,1:]+=z[:,:,:-1];s[:,:,:-1]+=z[:,:,1:]
  s+=known.reshape(h,w);ok=(s+2*unknown.reshape(h,w)>=2).all(axis=(1,2))
  cost=2*(np.maximum(0,s-2)*extra).sum(axis=(1,2))+paid
  l=[]
  for lo,base,terms in corner:l.append(lo+(base+(z*terms).sum(axis=(1,2))-lo)%10)
  ok&=(cost+sum(l)<=120+B)
  for idx in np.flatnonzero(ok):
   g=z[idx];tasks=[]
   for i,t in enumerate((a,b,b,a)):
    hk=key(F,H[i]);vk=key(F,V[i]);gg=g if i==0 else g[:,::-1] if i==1 else g[::-1,:] if i==2 else g[::-1,::-1]
    p=tuple(int(gg[j,t-1-j]) for j in range(t)) if t else ()
    q=tuple(int(gg[j,t-2-j]) for j in range(t-1)) if t>=2 else ()
    tasks.append(make(t,hk,vk,p,q,int(l[i][idx])))
   rows.append(dict(tasks=tasks,other=int(cost[idx]),budget=120+B,core=g.tolist()))
 print('LITERAL CORE',name,len(dat['collars']),checks,len(rows),flush=True)
 assert rows
 cases[name]=rows
# Independent cost identity: literal coefficient over local receiver region.
# All free block cells coefficient10 except fixed central q in t2.
def offset(t,a,b,p,q):
 M=8+t;L=M+1;N=L+1
 A,B=P[list(divmod(a,K))];Q,G=P[list(divmod(b,K))]
 f=np.full((N,N),-1,dtype=np.int16)
 f[:9,M]=A;f[:9,M+1]=B;f[M,:9]=Q;f[M+1,:9]=G
 if t==0:
  assert A[8]==Q[8]
 elif t==1:f[M,M]=p[0]
 elif t==2:f[9,10]=p[0];f[10,9]=p[1];f[9,9]=q[0]
 c=np.zeros_like(f)
 R=[(i,j) for i in range(L) for j in range(L) if min(i,j)<9 or i+j<=16+t]
 assert len(R)==81+18*t+t*(t-1)//2
 for i,j in R:
  for x,y in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)):
   if 0<=x<N and 0<=y<N:c[x,y]+=2
  c[i,j]+=2*(int(i==0)+int(j==0))
 free=np.zeros_like(f,dtype=bool);free[:M,:M]=True
 if t==2:
  assert c[9,9]==6;c[9,9]-=10
  free[9,9]=False
 assert np.all(c[free]==10)
 assert np.all(f[(~free)&(c!=0)]>=0),(t,a,b,p,q)
 return int((np.maximum(f,0)*c).sum())-4*len(R)-4*t-E(a)-E(b)
tasks={}
for name,rows in cases.items():
 for r in rows:
  for k,l in r['tasks']:
   t,a,b,p,q=k
   if l>35:
    k=(t,a,b,tuple(p),tuple(q))
    tasks[k]=offset(*k)
    assert (tasks[k]-l)%10==0,(name,k,tasks[k],l)
 print('CONDITIONAL',name,'rows',len(rows),'unique high',len({tuple([*k[:3],tuple(k[3]),tuple(k[4])]) for r in rows for k,l in r['tasks'] if l>35}),flush=True)
for t in range(3):
 z=[(k,v) for k,v in sorted(tasks.items()) if k[0]==t]
 with Path(f'rectangle-final-cond-{t}.txt').open('w') as f:
  for i,((_,a,b,p,q),c) in enumerate(z):
   f.write(' '.join(map(str,(i,a//K,b//K,b%K,a%K,*p,*q)))+'\n')
 print('TASKS',t,len(z),flush=True)
Path('rectangle-final-conditional-tasks.json').write_text(json.dumps(dict(cases=cases,tasks=[dict(key=k,offset=v) for k,v in sorted(tasks.items())]),indent=2))
