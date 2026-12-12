"""Width18 one-step strengthened end bank, exact known edges and wildcard lower."""
from pathlib import Path
import numpy as np,struct,json,zlib
from collections import Counter
from functools import lru_cache
K=19683;rev=lambda k:(k%K)*K+k//K
D=dict(struct.iter_unpack('<QB',zlib.decompress(Path('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib').read_bytes())))
E=lambda k:D.get(rev(k),0)-D.get(k,0)
P=((np.arange(K)[:,None]//(3**np.arange(8,-1,-1)))%3).astype(np.int16)
V=P.copy();V[:,1:]+=P[:,:-1];V[:,:-1]+=P[:,1:]
# Every nonzero E(dest) covered by support of sparse potential and reversal.
pos={}
for k in set(D)|{rev(k) for k in D}:
 e=E(k)
 if e>0:pos.setdefault(k//K,[]).append((k%K,e))
pos={k:(np.array([x for x,e in v]),np.array([e for x,e in v])) for k,v in pos.items()}
@lru_cache(maxsize=90000)
def cost(k,g):
 a,b=divmod(k,K);Z=P[a]+V[b];Z[-1]+=g
 lo=np.maximum(0,2-Z);w=int(P[b,0])+int(np.maximum(0,Z-2).sum())
 base=2*(w-1)+E(k)
 # If E(B,lo)<=0, exact normal choice may cost above base,
 # so base is safely a lower bound. Positive exceptions all tested.
 best=base
 if b in pos:
  ids,es=pos[b];q=P[ids]-lo
  good=(q>=0).all(axis=1)
  if good.any():best=min(best,int((base+2*q[good].sum(axis=1)-es[good]).min()))
 return max(0,best)
root='evidence/rectangle-narrow-pair-proof-20261208/inputs/'
def read(p):return list(struct.iter_unpack('<IIB',Path(root+p).read_bytes()))
C=read('rectangle-narrow-corner-t0.bin');Q=read('rectangle-narrow-pair-18-0-0.bin')
R={}
for x,y,c in Q:
 if c>12:continue
 q=max(c,2)+cost(x,int(P[y%K,-1]))+cost(y,int(P[x%K,-1]))
 if q<=14:R[x,y]=q
for x,y,c in C:
 q=c+6+min(cost(x,g) for g in range(3))
 if q<=14:
  R[x,-1]=min(R.get((x,-1),100),q);R[-1,x]=min(R.get((-1,x),100),q)
R[-1,-1]=12
print('FIRST LOWER',min(R.values()),Counter(R.values()),'cache',cost.cache_info(),flush=True)
for B in (10,12,14):
 print('BUDGET',B,'cheap',sum(c<=B//2 for c in R.values()),'eligible',sum(c<=B-min(R.values()) for c in R.values()),'min keys',[(k,c) for k,c in R.items() if c<=B//2][:40],flush=True)
Path('rectangle-width18-first-bank.bin').write_bytes(b''.join(struct.pack('<iiB',x,y,c) for (x,y),c in sorted(R.items())))
