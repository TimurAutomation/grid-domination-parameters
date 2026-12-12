"""Width18 B10 exact perimeter survivors, sparse candidate union."""
from pathlib import Path
import struct,json,hashlib
from collections import defaultdict,Counter
root='evidence/rectangle-narrow-pair-proof-20261208/inputs/'
def read(p):return list(struct.iter_unpack('<IIB',Path(p).read_bytes()))
Q=read(root+'rectangle-narrow-pair-18-0-0.bin');C=read(root+'rectangle-narrow-corner-t0.bin')
B=10;L=2;r=2;m=18
R={(x,y):max(c,L) for x,y,c in Q if c<=B-L}
for x,y,c in C:
 if c+6<=B-L:
  for k in ((x,-1),(-1,x)):R[k]=min(R.get(k,100),c+6)
P={k:c for k,c in R.items() if c<=B//2}
D=defaultdict(dict)
f=Path('rectangle-ns-18-forward.bin').read_bytes();g=Path('rectangle-ns-18-reverse.bin').read_bytes()
assert set(struct.iter_unpack('<IIBB',f))==set(struct.iter_unpack('<IIBB',g))
for x,y,j,c in struct.iter_unpack('<IIBB',f):
 if j==(r-m)%5:D[x][y]=c
groups=defaultdict(list)
for (x,y),c in R.items():groups[y<0,x<0].append((y,x,c))
data={}
for pat,vs in groups.items():
 g0=defaultdict(list);g1=defaultdict(list);byc=defaultdict(list)
 for j,(u,v,c) in enumerate(vs):g0[u].append(j);g1[v].append(j);byc[c].append(j)
 data[pat]=(vs,g0,g1,byc)
found=[]
for (x,y),c in P.items():
 assert x>=0 and y>=0
 for pat,(vs,g0,g1,byc) in data.items():
  p=0 if pat[0] else 4;q=0 if pat[1] else 4
  ix=set()
  for cc,js in byc.items():
   if c+cc+p+q<=B:ix.update(js)
  if p:
   for k in D[x]:ix.update(g0.get(k,()))
  if q:
   for k in D[y]:ix.update(g1.get(k,()))
  for j in ix:
   u,v,d=vs[j];p0=D[x].get(u,4) if p else 0;q0=D[y].get(v,4) if q else 0
   if c+d+p0+q0<=B:found.append((x,y,c,u,v,d,p0,q0))
found=sorted(found)
print('SURVIVORS',len(found),Counter((s[2],s[5],s[6],s[7],sum(x<0 for x in (s[0],s[1],s[3],s[4]))) for s in found),flush=True)
print(found[:30],flush=True)
Path('rectangle-width18-b10-survivors.json').write_text(json.dumps(found,indent=2))
