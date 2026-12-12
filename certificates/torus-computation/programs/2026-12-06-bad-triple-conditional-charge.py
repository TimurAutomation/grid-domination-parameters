"""Conditional exact star/plaquette charges on the complete previously verified bad-triple rings."""
from pathlib import Path
from itertools import product
from functools import lru_cache
import hashlib,json,numpy as np
from collections import Counter
def load(p,h):
 b=Path(p).read_bytes();assert hashlib.sha256(b).hexdigest()==h
 return json.loads(b)
d=load('evidence/torus-MIXED-RIGIDITY-CORNER-20261205/inputs/mixed-rigidity-exact.json','a46f032e9e30d933c31f44c1046ce72a21f39e57c99fd7168d2f1ff935c88e6a')
ring=load('evidence/torus-BAD-TRIPLE-FORCED-RING-20261206/inputs/bad-triple-forced-ring.json','73246cd60cad1654c1084e527a8d6d13edbd5df56bfb2a182b1c6560d8fa4743')
tab=dict(zip(map(tuple,d['keys']),d['values']))
xy=((1,1),(1,0),(0,0),(0,1))
def rot(m,i):return ((m>>i)|(m<<(4-i)))&15
def ref(m):return (m&5)|((m&2)<<2)|((m&8)>>2)
F=np.empty((4,16,16,16,2),dtype=np.int32)
for i,m,n,e,b in product(range(4),range(16),range(16),range(16),range(2)):
 x,y,z=(rot(t,i) for t in (m,n,e));F[i,m,n,e,b]=tab[min((x,y,z,b),(ref(x),ref(z),ref(y),b))]
blocks=((0,0),(0,2),(2,2),(2,0));V=[(x+u,y+v) for x,y in blocks for u,v in xy]
Q=np.empty(65536,dtype=np.int32)
for A,B,C,D in product(range(16),repeat=4):
 Q[A|(B<<4)|(C<<8)|(D<<12)]=-F[0,A,B,D,(C>>2)&1]-F[1,B,C,A,(D>>3)&1]-F[2,C,D,B,A&1]-F[3,D,A,C,(B>>1)&1]
assert min(Q)>=0
@lru_cache(None)
def square(a,b):
 unk=65535&~(a|b);s=unk;best=10**9
 while True:
  best=min(best,int(Q[a|s]))
  if not best or not s:return best
  s=(s-1)&unk
def bits(V,pos,neg,o):
 x,y=o
 return (sum(1<<i for i,(u,v) in enumerate(V) if (x+u,y+v) in pos),sum(1<<i for i,(u,v) in enumerate(V) if (x+u,y+v) in neg))
dirs=((0,0),(0,2),(2,0),(0,-2),(-2,0))
diag=((2,2,2),(2,-2,3),(-2,-2,0),(-2,2,1))
con=np.zeros((5,16,4),dtype=np.int16)
for j,(x,y) in enumerate(dirs):
 for m in range(16):
  for i,(u,v) in enumerate(xy):
   con[j,m,i]=sum(max(0,min(2,3-abs(x+a-u)-abs(y+b-v))) for k,(a,b) in enumerate(xy) if m>>k&1)
opts={(a,b):np.array([m for m in range(16) if m&a==a and not m&b],dtype=np.int32) for a,b in product(range(16),repeat=2) if not a&b}
@lru_cache(None)
def star(K,di):
 M=[opts[z] for z in K];best=10**9
 for m in M[0]:
  N,E,S,W=np.ix_(*M[1:])
  shape=tuple(len(a) for a in M[1:])
  cost=np.full(shape,128*int(m).bit_count()-64,dtype=np.int32)
  ok=np.ones(shape,dtype=bool)
  for i,(a,b) in enumerate(((N,E),(E,S),(S,W),(W,N))):
   sig=con[0,m,i]+con[1,N,i]+con[2,E,i]+con[3,S,i]+con[4,W,i]
   f0=F[i,m,a,b,0];f1=F[i,m,a,b,1]
   if di[i]==0:ok&=sig>=2;cost+=f0
   elif di[i]==1:ok&=sig>=1;cost+=f1
   else:ok&=sig>=1;cost+=np.where(sig==1,f1,np.minimum(f0,f1))
  if np.any(ok):
   z=int(np.min(cost[ok]));assert z>=0
   best=min(best,z)
   if best==0:return 0
 return best
def t0(u,v):return u+v,u-v
def t1(u,v):return u+v+1,u-v
out=[]
for row in ring['rows']:
 C=set(map(tuple,row['shape']));forbid=set(map(tuple,row['forbidden_centers']))
 neg={t0(u+a,v+b) for u,v in C for a,b in product(range(-2,3),repeat=2)}-{t0(*p) for p in C}
 neg|={t1(*p) for p in forbid}
 rows=[]
 for pat in row['minimum_patterns']:
  pos={t0(*p) for p in C}|{t1(*p) for p in pat['sites']}
  assert not pos&neg
  # Only translations with a known selected bit for squares; for stars
  # check all whose central/cardinal or relevant diagonal site is fixed.
  sq_orig={(x-u,y-v) for x,y in pos for u,v in V}
  support=[(x+u,y+v) for x,y in dirs for u,v in xy]+[(x+xy[k][0],y+xy[k][1]) for x,y,k in diag]
  st_orig={(x-u,y-v) for x,y in pos|neg for u,v in support}
  for orig in (sq_orig,st_orig):
   assert all(max(p[i] for p in orig)-min(p[i] for p in orig)<20 for i in (0,1))
  sq=sum(square(*bits(V,pos,neg,o)) for o in sq_orig)
  st=0
  for x,y in st_orig:
   K=tuple(bits(xy,pos,neg,(x+u,y+v)) for u,v in dirs)
   di=tuple(1 if (x+u+xy[k][0],y+v+xy[k][1]) in pos else 0 if (x+u+xy[k][0],y+v+xy[k][1]) in neg else -1 for u,v,k in diag)
   st+=star(K,di)
  rows.append([sq,st,sq+st])
 print('shape',row['shape'],'minimum',min(v[2] for v in rows),'max',max(v[2] for v in rows),'above256',sum(v[2]>256 for v in rows),'above512',sum(v[2]>512 for v in rows),'cache',star.cache_info(),flush=True)
 out.append(rows)
Path('bad-triple-conditional-charge.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
