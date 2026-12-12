"""Width18: strengthen both physical ends by their disjoint first step, max with path bounds."""
from pathlib import Path
import numpy as np,struct,json
from collections import Counter,defaultdict
raw=Path('rectangle-width18-first-bank-priced.bin').read_bytes()
R=[(a if a!=2**32-1 else -1,b if b!=2**32-1 else -1,c,x,y) for a,b,c,x,y in struct.iter_unpack('<IIBBB',raw)]
assert len({(a,b) for a,b,c,x,y in R})==len(R)
f=Path('rectangle-ns-18-forward.bin').read_bytes();g=Path('rectangle-ns-18-reverse.bin').read_bytes()
F=set(struct.iter_unpack('<IIBB',f));G=set(struct.iter_unpack('<IIBB',g));assert F==G
# Matrix contains all needed original roots/endpoints; check literal file sets.
roots=set(np.fromfile('rectangle-ns-18-roots.bin',dtype='<u4').tolist());ends=set(np.fromfile('rectangle-ns-18-ends.bin',dtype='<u4').tolist())
out={}
for r,B in ((0,12),(3,14)):
 bank=[z for z in R if sum(z[2:])<=B-3]
 cheap=[z for z in bank if sum(z[2:])<=B//2]
 assert all(a<0 or a in roots for a,b,c,x,y in cheap) and all(b<0 or b in roots for a,b,c,x,y in cheap)
 assert all(a<0 or a in ends for a,b,c,x,y in bank) and all(b<0 or b in ends for a,b,c,x,y in bank)
 D=defaultdict(dict)
 for x,y,j,c in F:
  if j==(r-18)%5:D[x][y]=c
 # rotate right end180, swap actual top and bottom; local price unchanged.
 arr=np.array([(b,a,c,y,x) for a,b,c,x,y in bank],dtype=np.int64)
 U,ui=np.unique(arr[:,0],return_inverse=True);V,vi=np.unique(arr[:,1],return_inverse=True)
 surv=[];best=100
 for a,b,c,x,y in cheap:
  u=np.array([0 if a<0 or z<0 else D[a].get(z,4) for z in U])
  v=np.array([0 if b<0 or z<0 else D[b].get(z,4) for z in V])
  p0=np.maximum(u[ui],x+arr[:,3]);p1=np.maximum(v[vi],y+arr[:,4])
  z=c+arr[:,2]+p0+p1;best=min(best,int(z.min()))
  for j in np.flatnonzero(z<=B):
   t=arr[j];surv.append([a,b,c,int(t[0]),int(t[1]),int(t[2]),int(p0[j]),int(p1[j])])
 print('STRENGTHENED',r,B,len(cheap),len(bank),'lower',best,'surv',len(surv),'types',Counter((s[2],s[5],s[6],s[7],sum(x<0 for x in (s[0],s[1],s[3],s[4]))) for s in surv),flush=True)
 out[r]=dict(B=B,cheap=len(cheap),bank=len(bank),lower=best,survivors=surv)
Path('rectangle-width18-first-join.json').write_text(json.dumps(out,indent=2))
