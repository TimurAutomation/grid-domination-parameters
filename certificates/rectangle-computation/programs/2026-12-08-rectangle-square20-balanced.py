"""Balanced T1/T1 square20 actual corner seam enumeration (no strip paid).
All cheap/high branches, known cheap physical paired keys and actual core
receiver obligations, full congruence by original mass."""
from pathlib import Path
import struct,json,numpy as np,zlib
from collections import defaultdict,Counter
from itertools import product
K=19683;rev=lambda k:(k%K)*K+k//K
C={(a,b):c for a,b,c in struct.iter_unpack('<IIB',Path('evidence/rectangle-narrow-pair-proof-20261208/inputs/rectangle-narrow-corner-t1.bin').read_bytes())}
H=defaultdict(list);V=defaultdict(list)
for (a,b),c in C.items():H[a].append((b,c));V[b].append((a,c))
P=((np.arange(K)[:,None]//3**np.arange(8,-1,-1))%3).astype(np.int16)
S=P.sum(axis=1)
D=dict(struct.iter_unpack('<QB',zlib.decompress(Path('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib').read_bytes())))
E=lambda k:D.get(rev(k),0)-D.get(k,0)
def core_min(keys):
 # For each of four T1 corner keys, actual two neighboring strip
 # innermost profiles at first and second outward column/row determine
 # the actual cross sum at its one central core cell.
 out=[];lo=[];base=[]
 for a,b in keys:
  if a<0 or b<0:
   lo.append(36);base.append(None)
   out.append((None,None));continue
  A,B=P[list(divmod(a,K))];Q,G=P[list(divmod(b,K))]
  lo.append(30+C.get((a,b),6))
  # T1 excludes the single core receiver. Sum receiver excess and
  # exterior weights over region of 99 receivers, exact mass identity.
  base.append((-400-2*int(A[-1]+Q[-1])+2*int(B.sum()+G.sum()-A.sum()-Q.sum())-E(a)-E(b))%10)
  out.append((int(A[-1]),int(Q[-1])))
 if sum(lo)>134:return None
 ans=[]
 for g in product(range(3),repeat=4):
  # core cross at each core vertex: two actual outside neighbors
  # from inward faces plus adjacent two core cells. Unknown faces relax.
  cs=[];v=[]
  for i,(a,b) in enumerate(out):
   z=g[i]+g[i^1]+g[i^2]
   if a is not None:z+=a+b
   if a is not None and z<2:break
   cs.append(2*max(0,z-2))
   v.append(lo[i] if base[i] is None else lo[i]+(base[i]-6*g[i]-lo[i])%10)
  if len(v)==4 and sum(v)+sum(cs)<=134:ans.append((g,tuple(v),tuple(cs)))
 return ans
# For adjacent high, both high horizontal keys mutually unknown; keep
# their vertical literal keys. For every other branch all four keys fixed.
stats=Counter();cases={}
def add(keys,knownsum,mode):
 if knownsum>14:return
 stats[mode+'_pre']+=1
 if mode=='adjacent':
  # Both missing horizontal keys: actual lower >=36. If only one inward
  # face known, use the known innermost weight in core lower.
  pass
 ans=core_min(keys)
 if not ans:return
 stats[mode+'_surv']+=1
 cases[keys]=ans
# 0 or 1 high; choose TL/TR/BL cheap, BR may be high.
for (a,b),c in C.items():
 for d,x in H.get(rev(a),()):
  if c+x>14:continue
  for e,y in V.get(rev(b),()):
   if c+x+y>14:continue
   key=(rev(e),rev(d));z=C.get(key,6)
   if c+x+y+z>14:continue
   if z<6 and c>3:continue
   add(((a,b),(rev(a),d),(e,rev(b)),key),c+x+y+z,'allcheap' if z<6 else 'onehigh')
# Two opposite high, cheap TL/BR. For actual high with projected cheap
# minimum, it is covered by the preceding all-cheap/one-high cases.
L=[(a,b,c) for (a,b),c in C.items() if c<=2]
for a,b,c in L:
 for e,d,y in L:
  if c+y>2:continue
  k,l=(rev(a),rev(d)),(rev(e),rev(b))
  if k in C or l in C:continue
  add(((a,b),k,l,(e,d)),c+y+12,'opposite')
# Two adjacent high, cheap TL/TR. Unknown horizontal seam at BL/BR.
for a,b,c in L:
 for d,x in H.get(rev(a),()):
  if c+x>2:continue
  add(((a,b),(rev(a),d),(-1,rev(b)),(-1,rev(d))),c+x+12,'adjacent')
print('BALANCED SQUARE20',dict(stats),'cases',len(cases),flush=True)
print('SHAPES',Counter(sum(a<0 for a,b in k) for k in cases))
Path('rectangle-square20-balanced.json').write_text(json.dumps(dict(stats=stats,cases=[dict(keys=k,core=v) for k,v in cases.items()]),separators=(',',':')))
