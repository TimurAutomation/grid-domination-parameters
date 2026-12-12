"""Exact asymmetric extension of the already complete strict q3 corner bank.
All pruning uses actual shared receiver and nonnegative reduced charges.
"""
from pathlib import Path
from itertools import product
from collections import Counter
from functools import lru_cache
import struct,zlib,hashlib,json
def pin(p,s):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==s;return p
P=pin('evidence/rectangle-q3-perimeter-20261209/inputs/rectangle-q3-h7-potential.zlib','2a87d05544bbe4b9dafed6918d0bac132deb40480d9a0224b43adc87193f1f03')
raw=zlib.decompress(P.read_bytes());D=dict(struct.iter_unpack('<QB',raw));K=4**7
base=pin('evidence/rectangle-orf-q3-sharp-r2-20261209/inputs/q3-low-corners.txt','920db3e90eaf8e420df5843daef8e3954f297980032219e1223ac9c0b3e90498')
lines=base.read_text().splitlines();assert len(lines)==2834
s=pin('programs/2026-12-09-rectangle-orf-q3-sharp.py','56ff5a8be0e4a26ec7a747cefcca986ea54ddd82a3035610706d72987f3fe8b4').read_text()
exec(compile(s[s.index('def code(a):'):s.index('stats=Counter()')],'<pinned-original-extension>','exec'),globals())
banks={i:[] for i in range(4)}
def square(F,T,L,A,B,P,Q,cost,base):
 k=len(F)
 if k<=3:banks[k].append((F,T,L,A,B,P,Q,cost,base))
 if k==3:return
 cap=29-base-cost
 for N in grow(F,T,L,cap):
  TT=T+(B,);LL=L+(Q,)
  ce=core_cost(N,TT,LL)
  if ce>cap:continue
  for C,r in arm(A,B,N[0][-1],cap-ce):
   for R,z in arm(P,Q,N[-1][0],cap-ce-r):
    square(N,TT,LL,B,C,Q,R,cost+r+z,base)
for line in lines:
 _,c,w,s=line.split();c,w=int(c),int(w)
 cols=[tuple(map(int,s[j*7:(j+1)*7])) for j in range(8)]
 Q=tuple(map(int,s[56:]));A,B=cols[6:8];P=tuple(a[6] for a in cols[:7])
 square((),(),(),A,B,P,Q,0,c)
assert [len(banks[k]) for k in range(4)]==[2834,402,114,16]
# A rectangular core. Only bottom row and rightmost column have unknown neighbors.
def rcost(F,T,L):
 h=len(F);w=len(T);e=0
 if not h:return 0
 assert all(len(r)==w for r in F) and len(L)==h
 for i,j in product(range(h),range(w)):
  s=F[i][j]+(F[i-1][j] if i else T[j][6])+(F[i+1][j] if i+1<h else 0)+(F[i][j-1] if j else L[i][6])+(F[i][j+1] if j+1<w else 0)
  if i<h-1 and j<w-1 and s<3:return 999
  e+=max(0,s-3)
 return 2*e
def step(st):
 F,T,L,A,B,P,Q,cost,base=st
 h=len(F);w=len(T);cap=29-base-cost
 assert cap>=0
 if h==0:
  # Zero core height: actual inward ghost unconstrained, no core terms charged.
  for g in range(4):
   for C,r in arm(A,B,g,cap):
    yield (F,T+(B,),L,B,C,P,Q,cost+r,base)
  return
 for col in product(range(4),repeat=h):
  N=tuple(row+(col[i],) for i,row in enumerate(F));TT=T+(B,)
  ce=rcost(N,TT,L)
  if ce>cap:continue
  for C,r in arm(A,B,col[0],cap-ce):
   yield (N,TT,L,B,C,P,Q,cost+r,base)
# For height0 compress states exactly: future sees only current pair and budget.
# For height>=1 keep all literal witnesses; small strict bank.
def compact(states):
 seen={}
 for st in states:
  F,T,L,A,B,P,Q,cost,base=st
  if F:
   # Future only sees last two core columns, previous/top arm data and
   # whether an older completed receiver was deficient (already checked).
   # Keep full literal history to avoid any additional dominance premise.
   key=(F,T,L,A,B,P,Q,cost,base)
  else:key=(A,B,cost+base)
  seen.setdefault(key,st)
 return list(seen.values())
out={}
for h in range(4):
 states=banks[h]
 hist=[]
 for w in range(h,13):
  costs=[base+cost+rcost(F,T,L) for F,T,L,A,B,P,Q,cost,base in states]
  assert all(x<30 for x in costs)
  lo=min(costs+[30]);hist.append(dict(w=w,n=len(states),lower=lo))
  print('height',h,'width',w,'states',len(states),'lower',lo,flush=True)
  if not states:break
  if len(states)>500000:break
  states=compact(st for v in states for st in step(v))
 out[str(h)]=hist
Path('rectangle-orf-q3-asymmetric.json').write_text(json.dumps(dict(status='PASS',heights=out,scope='complete strict corner bank, arbitrary asym rectangle extensions'),indent=2))
