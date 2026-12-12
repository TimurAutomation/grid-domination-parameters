"""Finite actual collar check: exact signed local charge congruences and
small full core language, all receiver constraints. Unknown exterior
neighbors relaxed independently, never asserted feasible.
"""
from pathlib import Path
import numpy as np,struct,zlib,json,hashlib
from collections import Counter,defaultdict
from itertools import product
from functools import lru_cache
K=19683;rev=lambda k:(k%K)*K+k//K
D=dict(struct.iter_unpack('<QB',zlib.decompress(Path('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib').read_bytes())))
E=lambda k:D.get(rev(k),0)-D.get(k,0)
P=((np.arange(K)[:,None]//3**np.arange(8,-1,-1))%3).astype(np.int16)
powers=3**np.arange(8,-1,-1)
C=[]
for t in range(3):
 H={(a,b):c for a,b,c in struct.iter_unpack('<IIB',Path(f'evidence/rectangle-narrow-pair-proof-20261208/inputs/rectangle-narrow-corner-t{t}.bin').read_bytes())}
 C.append(H)
def geom(m,n,a,b):
 N=[];ext=[]
 for i,j in product(range(m),range(n)):
  N.append([r*n+c for r,c in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=r<m and 0<=c<n])
  ext.append(int(i in (0,m-1))+int(j in (0,n-1)))
 R=[];H=[];V=[];coeff=[];tseq=[a,b,b,a];core=list(i*n+j for i in range(9,m-9) for j in range(9,n-9));core_set=set(core)
 for side,t in enumerate(tseq):
  def xy(i,j):return (i if side<2 else m-1-i)*n+(j if side%2==0 else n-1-j)
  r={xy(i,j) for i in range(9+t) for j in range(9+t) if min(i,j)<9 or i+j<=16+t}
  assert len(r)==81+18*t+t*(t-1)//2
  R.append(r);H.append([xy(i,8+t+z) for z in range(2) for i in range(9)]);V.append([xy(8+t+z,j) for z in range(2) for j in range(9)])
  c=np.zeros(m*n,dtype=np.int16)
  for k in r:
   c[N[k]]+=2;c[k]+=2*ext[k]
  coeff.append(c)
 assert sum(map(len,R))==len(set.union(*R))
 # Known middle physical strip centers and their two endpoints.
 sides=[]
 for bot,t in ((False,a),(True,b)):
  def xy(i,j):return (m-1-i if bot else i)*n+j
  centers=[[xy(i,j) for i in range(9)] for j in range(9+t,n-9-(b if not bot else a))]
  assert len(centers)==n-m
  for cells in centers:assert not set(cells)&set.union(*R)
  sides.append(centers)
 return N,ext,R,H,V,np.array(coeff),core,core_set,sides
def key(F,ids):
 q=F[ids]
 if np.min(q)<0:return -1
 return int(q[:9]@powers)*K+int(q[9:]@powers)
def calc(m,n,a,b,F,G):
 N,ext,R,H,V,coef,core,CS,sides=G
 ts=[a,b,b,a];h=m-18;w=n-18;corner=[]
 for i,t in enumerate(ts):
  hk=key(F,H[i]);vk=key(F,V[i])
  # Ignore absent horizontal interface for the completely unbound strip.
  if hk<0 or vk<0:
   corner.append((30,None,None));continue
  lo=30+C[t].get((hk,vk),6)
  c=coef[i]%10
  free=np.flatnonzero((F<0)&(c>0))
  assert all(k in CS for k in free),(m,n,i,free.tolist())
  base=(int((np.maximum(F,0)*c).sum())-4*len(R[i])-4*t-E(hk)-E(vk))%10
  # Treat ALL core terms as variables for later evaluation.
  base=(base-int((np.maximum(F[core],0)*c[core]).sum()))%10
  z=c[core].reshape(h,w)
  # Cheap preliminary lower using all possible residuals of unfixed core
  # boundary cells, with fixed ones included.
  opts={base}
  for k,cc in zip(core,c[core]):
   if not cc:continue
   opts={(r+int(cc)*v)%10 for r in opts for v in ([int(F[k])] if F[k]>=0 else (0,1,2))}
  bound=min(lo+(r-lo)%10 for r in opts)
  corner.append((lo,base,z))
  if bound>44:return None
 # Compute known middle-side charges from actual full profiles and ghosts.
 paid=0
 for cells in sides:
  if not cells:continue
  for col in cells:
   if any(F[k]<0 or any(F[q]<0 for q in N[k]) for k in col):
    # All actual paid edges >=0. If unbound, discard charge.
    continue
   k=col[0];j=k%n;A=key(F,[q-1 for q in col]+col);B=key(F,col+[q+1 for q in col])
   assert A>=0 and B>=0
   w0=int(F[k])+sum(sum(int(F[q]) for q in N[v])-2 for v in col)
   p=2*(w0-1)+E(A)-E(B);assert p>=0
   paid+=p
 return corner,paid
@lru_cache(maxsize=8)
def corebank(h):
 Q=((np.arange(3**h)[:,None]//3**np.arange(h-1,-1,-1))%3).astype(np.int16)
 V=Q.copy();V[:,1:]+=Q[:,:-1];V[:,:-1]+=Q[:,1:]
 return Q,V
def run(m,n,F,G,corner,paid,B):
 N,ext,R,H,V,coef,core,CS,sides=G;h=m-18;w=n-18
 Q,V=corebank(h);nf=F[core].reshape(h,w)
 # Each corner cost base + contributions of actual core cells mod10.
 # Set minimum price30..35 or36+ from complete endpoint bank. Any unknown
 # horizontal key gets only unconditional30.
 lb=sum(x[0] for x in corner)
 budget=120+B-paid
 if lb>budget:return False,'rawbank'
 # Actual contributions from known outside-core weights, and count of
 # unknown outside-core variables (relaxed independently per receiver).
 known=np.zeros((h,w),dtype=np.int16);unknown=known.copy()
 charged=set.union(*R)
 extra=np.array([k not in charged for k in core]).reshape(h,w)
 for ii,k in enumerate(core):
  for q in N[k]:
   if q in CS:continue
   if F[q]>=0:known.flat[ii]+=int(F[q])
   else:unknown.flat[ii]+=1
 # Initial residues for corners whose entire interface is known.
 init=tuple(c[1] or 0 for c in corner)
 # All variable residue contributions included, even fixed core values.
 terms=np.array([c[2] if c[2] is not None else np.zeros((h,w),dtype=np.int16) for c in corner])
 # Cheap independent congruence bound before coupled core transfer.
 lows=[]
 for i,(l,base,z) in enumerate(corner):
  if base is None:lows.append(l);continue
  opts={base}
  for j,k in enumerate(core):
   t=int(z.flat[j])
   if not t:continue
   opts={(r+t*v)%10 for r in opts for v in ([int(F[k])] if F[k]>=0 else (0,1,2))}
  lows.append(min(l+(r-l)%10 for r in opts))
 if sum(lows)>budget:return False,'congruence'
 # Build allowed core profiles, precompute receiver transitions for each
 # column from actual known outside weights. Previous/next are zero ghosts
 # outside core; exterior contributions are already in known/unknown.
 allowed=[np.flatnonzero(((nf[:,j]<0)|(Q==nf[:,j])).all(axis=1)).tolist() for j in range(w)]
 rr=[Q@terms[:,:,j].T%10 for j in range(w)]
 # Process whole core, retain all residues until their final boundary col.
 end=[max(np.flatnonzero(np.any(terms[i]!=0,axis=0)),default=-1) if corner[i][1] is not None else -1 for i in range(4)]
 base_cost=0
 start=list(init)
 for i in range(4):
  if end[i]<0:
   l,b,z=corner[i]
   base_cost+=l if b is None else l+(start[i]-l)%10;start[i]=-1
 if base_cost+sum(lows[i] for i in range(4) if end[i]>=0)>budget:return False,'congruence'
 # Each state price includes finalized corner charges and core excess.
 # Future bound sum of independent corner minima.
 def update(res,q,j,price):
  z=list(res)
  for i in range(4):
   if z[i]<0:continue
   z[i]=(z[i]+int(rr[j][q,i]))%10
   if end[i]==j:
    l=corner[i][0];price+=l+(z[i]-l)%10;z[i]=-1
  if price+sum(lows[i] for i in range(4) if z[i]>=0)>budget:return None
  return tuple(z),price
 f={}
 for q in allowed[0]:
  z=update(start,q,0,base_cost)
  if z is not None:f[0,q,z[0]]=z[1]
 for j in range(w):
  g={};cands=allowed[j+1] if j+1<w else [0]
  for (p,q,res),cost in f.items():
   t=Q[p]+V[q]+known[:,j]
   Z=Q[cands]+t
   ok=(Z+2*unknown[:,j]>=2).all(axis=1)
   z=2*(np.maximum(0,Z-2)*extra[:,j]).sum(axis=1)
   for ii in np.flatnonzero(ok&(z+cost<=budget)):
    u=cands[ii];c=cost+int(z[ii])
    if j+1<w:
     v=update(res,u,j+1,c)
     if v is None:continue
     r,c=v
    else:r=res
    k=q,u,r
    if c<g.get(k,1000):g[k]=c
  f=g
  if not f:return False,'core'
  if len(f)>500000:return True,'resource' # retain, no exclusion
 return True,'survive'
data=json.loads(Path('rectangle-final-nine-collars.json').read_bytes())
out={}
for name,dat in data.items():
 m,n=map(int,name.split('x'));B,a,b=dat['B'],dat['a'],dat['b'];G=geom(m,n,a,b)
 stats=Counter();keep=[]
 for i,row in enumerate(dat['collars']):
  F=np.full(m*n,-1,dtype=np.int16);k,v=zip(*row);F[list(k)]=v
  z=calc(m,n,a,b,F,G)
  if z is None:stats['rawbank']+=1;continue
  corner,paid=z
  ok,why=run(m,n,F,G,corner,paid,B);stats[why]+=1
  if ok:keep.append(row)
  if (i+1)%10000==0:print('FILTER',name,i+1,stats,flush=True)
 print('FINAL FILTER',name,dict(stats),'remain',len(keep),flush=True)
 out[name]=dict(B=B,a=a,b=b,stats=stats,collars=keep)
 Path('rectangle-final-nine-core-filter.json').write_text(json.dumps(out,separators=(',',':')))
