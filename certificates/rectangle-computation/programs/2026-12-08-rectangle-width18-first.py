from pathlib import Path
import numpy as np,struct,zlib,json
from functools import lru_cache
K=19683;rev=lambda k:(k%K)*K+k//K
D=dict(struct.iter_unpack('<QB',zlib.decompress(Path('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib').read_bytes())))
E=lambda k:D.get(rev(k),0)-D.get(k,0)
P=((np.arange(K)[:,None]//(3**np.arange(8,-1,-1)))%3).astype(np.int16)
V=P.copy();V[:,1:]+=P[:,:-1];V[:,:-1]+=P[:,1:]
@lru_cache(None)
def edge(k,g,cap):
 a,b=divmod(k,K);Z=P+P[a]+V[b];Z[:,-1]+=g
 ok=(Z>=2).all(axis=1);w=int(P[b,0])+(Z-2).sum(axis=1);out=[]
 for i in np.flatnonzero(ok&(2*(w-1)<=cap-E(k)+4)):
  v=b*K+int(i);z=2*(int(w[i])-1)+E(k)-E(v);assert z>=0
  if z<=cap:out.append((v,z))
 return tuple(out)
ss=json.loads(Path('rectangle-width18-b10-survivors.json').read_bytes())
for s in ss:
 a,b,c,x,y,d,lx,ly=s;cap=10-c-d
 u=edge(a,int(P[b%K,-1]),cap-ly);v=edge(b,int(P[a%K,-1]),cap-lx)
 print(s,'first',len(u),len(v),sum(p+q<=cap for _,p in u for _,q in v))
