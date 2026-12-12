"""Exact boundary survivor census for the three B=12 thin classes."""
from pathlib import Path
import struct,json,numpy as np
from collections import Counter,defaultdict
cfg={20:(0,2,4,3),21:(1,2,5,1),22:(2,2,4,2)}
def read(p):return list(struct.iter_unpack('<IIB',Path(p).read_bytes()))
res={}
for m,(a,b,L,r) in cfg.items():
 B=12
 Q=read(f'rectangle-narrow-pair-{m}-{a}-{b}.bin')
 C=[read(f'rectangle-narrow-corner-t{i}.bin') for i in (a,b)]
 R={(x,y):c for x,y,c in Q if c<=B-L}
 for k,cc in enumerate(C):
  for x,y,c in cc:
   if c+6<=B-L:
    z=(x,-1) if k==0 else (-1,x);R[z]=min(R.get(z,100),c+6)
 R={k:max(c,L) for k,c in R.items() if max(c,L)<=B-L}
 P={k:c for k,c in R.items() if c<=B//2}
 D=defaultdict(dict)
 for x,y,j,c in struct.iter_unpack('<IIBB',Path(f'rectangle-ns-{m}-forward.bin').read_bytes()):
  if j==(r-m)%5:D[x][y]=c
 rr=list(R);u=np.array([v[1] for v in rr]);v=np.array([v[0] for v in rr]);cost=np.array(list(R.values()))
 survivors=[]
 for (x,y),c in P.items():
  z0=np.array([0 if x<0 or k<0 else D[x].get(k,4) for k in set(u)])
  z1=np.array([0 if y<0 or k<0 else D[y].get(k,4) for k in set(v)])
  uq,ui=np.unique(u,return_inverse=True);vq,vi=np.unique(v,return_inverse=True)
  z0=np.array([0 if x<0 or k<0 else D[x].get(k,4) for k in uq])
  z1=np.array([0 if y<0 or k<0 else D[y].get(k,4) for k in vq])
  total=c+cost+z0[ui]+z1[vi]
  for j in np.flatnonzero(total<=B):
   survivors.append([x,y,c,int(u[j]),int(v[j]),int(cost[j]),int(z0[ui[j]]),int(z1[vi[j]])])
 print('SURVIVORS',m,len(survivors),dict(Counter((s[2],s[5],s[6],s[7],sum(x<0 for x in (s[0],s[1],s[3],s[4]))) for s in survivors)),flush=True)
 print(survivors[:30],flush=True);res[m]=survivors
Path('rectangle-b12-survivors.json').write_text(json.dumps(res,indent=2))
