from pathlib import Path
import struct,json
from collections import defaultdict,Counter
root='evidence/rectangle-narrow-pair-proof-20261208/inputs/'
def read(p):return list(struct.iter_unpack('<IIB',Path(p).read_bytes()))
res={}
for m,a,b,L,r in [(20,0,2,4,0),(21,1,2,5,2),(22,2,2,4,1)]:
 B=14;Q=read(root+f'rectangle-narrow-pair-{m}-{a}-{b}.bin');C=[read(root+f'rectangle-narrow-corner-t{i}.bin') for i in (a,b)]
 R={(x,y):max(c,L) for x,y,c in Q if c<=B-L}
 for i,CC in enumerate(C):
  for x,y,c in CC:
   if c+6<=B-L:
    k=(x,-1) if i==0 else (-1,x);R[k]=min(R.get(k,100),c+6)
 P={k:c for k,c in R.items() if c<=B//2}
 D=defaultdict(dict)
 f=Path(f'rectangle-ns-{m}-forward.bin').read_bytes();g=Path(f'rectangle-ns-{m}-reverse.bin').read_bytes()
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
  for pat,(vs,g0,g1,byc) in data.items():
   p=0 if x<0 or pat[0] else 5;q=0 if y<0 or pat[1] else 5
   ix=set()
   for cc,js in byc.items():
    if c+cc+p+q<=B:ix.update(js)
   if p:
    for k in D[x]:ix.update(g0.get(k,()))
   if q:
    for k in D[y]:ix.update(g1.get(k,()))
   for j in ix:
    u,v,d=vs[j];p0=D[x].get(u,5) if p else 0;q0=D[y].get(v,5) if q else 0
    if c+d+p0+q0<=B:found.append((x,y,c,u,v,d,p0,q0))
 found=sorted(found)
 print('SURVIVORS',len(found),Counter((s[2],s[5],s[6],s[7],sum(x<0 for x in (s[0],s[1],s[3],s[4]))) for s in found),flush=True)
 print(found[:30],flush=True)
 
 res[m]=found
Path('rectangle-b14-survivors.json').write_text(json.dumps(res,indent=2))
