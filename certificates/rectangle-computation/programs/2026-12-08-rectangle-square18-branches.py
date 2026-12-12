"""Square18 complete four-corner cheap-key joins, high branches explicitly separate."""
from pathlib import Path
import struct,json
from collections import defaultdict,Counter
K=19683;rev=lambda k:(k%K)*K+k//K
C={(a,b):c for a,b,c in struct.iter_unpack('<IIB',Path('evidence/rectangle-narrow-pair-proof-20261208/inputs/rectangle-narrow-corner-t0.bin').read_bytes())}
H=defaultdict(list);V=defaultdict(list)
for (a,b),c in C.items():H[a].append((b,c));V[b].append((a,c))
P=[tuple((k//3**i)%3 for i in range(8,-1,-1)) for k in range(K)]
def valid(a,b):
 A,B=P[a//K],P[a%K];D,E=P[b//K],P[b%K]
 return A[-1]==D[-1] and A[-1]+A[-2]+D[-2]+B[-1]+E[-1]>=2
# TL(a,b), TR(rev(a),d), BL(e,rev(b)), BR(rev(e),rev(d)).
# Rotate a minimum cheap corner to TL. All four cheap => TL<=3;
# exactly one high at BR => three cheap with sum<=8.
cnt=Counter();one={};zero=[];opp={};adj={}
for (a,b),c in C.items():
 if c<=3:
  for d,x in H.get(rev(a),()):
   for e,y in V.get(rev(b),()):
    z=C.get((rev(e),rev(d)),100)
    if c+x+y+z<=14:
     cnt['allcheap']+=1
     if len(zero)<100:zero.append([a,b,d,e,c,x,y,z])
 if c<=5:
  for d,x in H.get(rev(a),()):
   if c+x>8:continue
   for e,y in V.get(rev(b),()):
    if c+x+y>8:continue
    cnt['onehigh_pre']+=1
    k=(rev(e),rev(d))
    if valid(*k):
     cnt['onehigh_valid']+=1
     one[k]=min(one.get(k,100),c+x+y)
 if c<=2:
  for (x,y),d in []:pass
# Opposite high: cheap TL and BR, total cheap<=2.
L=[(a,b,c) for (a,b),c in C.items() if c<=2]
for a,b,c in L:
 for x,y,d in L:
  if c+d>2:continue
  cnt['opposite_pre']+=1
  k1=(rev(a),rev(y));k2=(rev(x),rev(b))
  if valid(*k1) and valid(*k2):
   cnt['opposite_valid']+=1;opp[k1,k2]=min(opp.get((k1,k2),100),c+d)
# Adjacent high: cheap TL,TR. Vertical outward keys of high BL,BR fixed.
for a,b,c in L:
 for y,d in H.get(rev(a),()):
  if c+d<=2:
   cnt['adjacent']+=1;k=(rev(b),rev(y));adj[k]=min(adj.get(k,100),c+d)
print('SQUARE18',dict(cnt),'unique',len(one),len(opp),len(adj),flush=True)
print('ZERO',zero[:10]);print('ONE',list(one.items())[:10]);print('OPP',list(opp.items())[:10]);print('ADJ',list(adj.items())[:10])
Path('rectangle-square18-branches.json').write_text(json.dumps(dict(counts=cnt,allcheap=zero,one=[[a,b,c] for (a,b),c in one.items()],opposite=[[a,b,c,d,e] for ((a,b),(c,d)),e in opp.items()],adjacent=[[a,b,c] for (a,b),c in adj.items()]),indent=2))
