"""Exact paired ends using ONLY the previously complete C<30 bank.
For target56 both base corners <30 (other>=26).
For target58 and height gap>=4, width extension>=2, both base <30
(other's complete 2x2 corner extension>=28).
For target59 and height gap>=4, width extension>=4, both base <30
(other's complete 2x4 corner extension>=29).
No arbitrary larger bank or optimizer.
"""
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
from functools import lru_cache
import struct,zlib,hashlib,json,time
def pin(p,s):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==s;return p
P=pin('evidence/rectangle-q3-perimeter-20261209/inputs/rectangle-q3-h7-potential.zlib','2a87d05544bbe4b9dafed6918d0bac132deb40480d9a0224b43adc87193f1f03')
raw=zlib.decompress(P.read_bytes());D=dict(struct.iter_unpack('<QB',raw));K=4**7
base=pin('evidence/rectangle-orf-q3-sharp-r2-20261209/inputs/q3-low-corners.txt','920db3e90eaf8e420df5843daef8e3954f297980032219e1223ac9c0b3e90498')
lines=base.read_text().splitlines();assert len(lines)==2834
s=pin('programs/2026-12-09-rectangle-orf-q3-sharp.py','56ff5a8be0e4a26ec7a747cefcca986ea54ddd82a3035610706d72987f3fe8b4').read_text()
exec(compile(s[s.index('def code(a):'):s.index('def core_cost')],'<pinned-original-arm>','exec'),globals())
corners={}
for line in lines:
 _,c,w,s=line.split();c,w=int(c),int(w)
 cols=[tuple(map(int,s[j*7:(j+1)*7])) for j in range(8)]
 Q=tuple(map(int,s[56:]));A,B=cols[6:8];P=tuple(a[6] for a in cols[:7])
 assert c==2*w-(d(B,A)-d(A,B))-(d(Q,P)-d(P,Q))
 key=(A,B,P,Q)
 corners[key]=min(c,corners.get(key,30))
bottom=defaultdict(list)
for (A,B,P,Q),c in corners.items():
 bottom[(Q,P)].append((A,B,c)) # bottom outward pair reversed along down direction
print('distinct corner interfaces',len(corners),'vertical keys',len(bottom),flush=True)
LIMIT=450000
class TooLarge(Exception):pass
def keep(table,key,c):
 if c<table.get(key,100000):
  table[key]=c
  if len(table)>LIMIT:raise TooLarge
def initial(ell,target):
 # All top corner states in bank. Bottom matching is on the physical
 # short side; each interstitial row contributes actual strip charge and
 # the shared col6/col7 values for later horizontal core.
 cur={}
 for (A,B,P,Q),c in corners.items():
  if c+26<target:keep(cur,(A,B,P,Q,(),()),c)
 counts=[len(cur)]
 for _ in range(ell):
  nxt={}
  for (A,B,P,Q,X,Y),cost in cur.items():
   cap=target-1-26-cost
   assert cap>=0
   for g in range(4):
    for R,r in arm(P,Q,g,cap):
     keep(nxt,(A,B,Q,R,X+(Q[6],),Y+(g,)),cost+r)
  cur=nxt;counts.append(len(cur))
 # Complete physical reflection match of two outward endpoint pairs.
 paired={}
 for (A,B,P,Q,X,Y),cost in cur.items():
  for a,b,c in bottom.get((P,Q),()):
   if cost+c<target:keep(paired,(A,B,a,b,X,Y),cost+c)
 return paired,counts
def core_options(X,Y,up,dn,cap):
 h=len(X);assert h==len(Y)
 if not h:
  yield (),0;return
 s=tuple(X[i]+Y[i]+(Y[i-1] if i else up)+(Y[i+1] if i+1<h else dn) for i in range(h))
 lo=tuple(max(0,3-x)for x in s)
 base=sum(s[i]+lo[i]-3 for i in range(h))
 lim=cap//2-base
 if lim<0:return
 def dfs(i,z,b):
  if i==h:
   yield tuple(z),2*(base+lim-b);return
  for x in range(min(b,3-lo[i])+1):
   yield from dfs(i+1,z+[lo[i]+x],b-x)
 yield from dfs(0,[],lim)
def advance(cur,target):
 nxt={}
 for (A,B,a,b,X,Y),cost in cur.items():
  cap=target-1-cost
  g=Y[0] if Y else b[6]
  h=Y[-1] if Y else B[6]
  # Here each core receiver in the center column is fully determined,
  # including BOTH top/bottom real inward neighbors. Charge all excess.
  for Z,z in core_options(X,Y,B[6],b[6],cap):
   for C,r in arm(A,B,g,cap-z):
    for c,t in arm(a,b,h,cap-z-r):
     keep(nxt,(B,C,b,c,Y,Z),cost+z+r+t)
 return nxt
out=[]
for m,target,start in ((14,56,0),(16,56,0),(17,56,0),(18,58,2),(19,58,2),(18,59,4),(19,59,4)):
 ell=m-14
 try:
  cur,counts=initial(ell,target)
  hist=[]
  seen={}
  for w in range(13):
   n=len(cur);lo=min(cur.values(),default=target)
   hist.append(dict(w=w,n=n,lower=lo))
   print('width',m,'target',target,'end depth',w,'states',n,'min',lo,flush=True)
   if not cur:break
   cur=advance(cur,target)
  ok=[x['w'] for x in hist if x['w']>=start and not x['n']]
  out.append(dict(m=m,target=target,required_start=start,short_counts=counts,steps=hist,proved_at=min(ok) if ok else None,status='CLOSED' if ok else 'SURVIVORS'))
 except TooLarge:
  print('CAP',m,target,flush=True);out.append(dict(m=m,target=target,status='UNKNOWN_CAP'))
Path('rectangle-orf-q3-paired-existing.json').write_text(json.dumps(dict(status='PASS',interfaces=len(corners),cases=out,scope='Each CLOSED case proves paired actual end charge>=target for all lengths n>=14+2*depth; target56 all depths,58 depth>=2,59 depth>=4'),indent=2))
