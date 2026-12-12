"""Independent dense exact truth-table replay of conditional bad-triple charges.
Rebuild actual physical star and square score tables, then take all-completion minima."""
from pathlib import Path
from itertools import product
from functools import lru_cache
import hashlib,json,numpy as np
def load(p,h):
 raw=Path(p).read_bytes();assert hashlib.sha256(raw).hexdigest()==h
 return json.loads(raw)
d=load('evidence/torus-MIXED-RIGIDITY-CORNER-20261205/inputs/mixed-rigidity-exact.json','a46f032e9e30d933c31f44c1046ce72a21f39e57c99fd7168d2f1ff935c88e6a')
rings=load('evidence/torus-BAD-TRIPLE-FORCED-RING-20261206/inputs/bad-triple-forced-ring.json','73246cd60cad1654c1084e527a8d6d13edbd5df56bfb2a182b1c6560d8fa4743')
old=load('evidence/torus-BAD-TRIPLE-CONDITIONAL-CHARGE-20261206/inputs/bad-triple-conditional-charge.json','f32ab4cece0d8dbac58a6ac4c69ef7d7218b1d5bf1ed0ca03d7baa537339409b')
tab=dict(zip(map(tuple,d['keys']),d['values']))
xy=((1,1),(1,0),(0,0),(0,1))
def perm(m,fn):return sum(1<<(fn(j)%4) for j in range(4) if m>>j&1)
def f(i,m,n,e,b):
 a,c,z=(perm(t,lambda j:j-i) for t in (m,n,e))
 return tab[min((a,c,z,b),(perm(a,lambda j:-j),perm(z,lambda j:-j),perm(c,lambda j:-j),b))]
F=np.array([f(i,m,n,e,b) for i,m,n,e,b in product(range(4),range(16),range(16),range(16),range(2))],dtype=np.int16).reshape(4,16,16,16,2)
# Independent physical square coordinates and corner origin reconstruction.
V=tuple(product(range(4),repeat=2))
bits=np.arange(65536,dtype=np.int32)
def cm(x,y):
 return sum(((bits>>V.index((x+u,y+v)))&1)<<i for i,(u,v) in enumerate(xy))
A,B,C,D=(cm(*o) for o in ((0,0),(0,2),(2,2),(2,0)))
Q=-(F[0,A,B,D,(C>>2)&1]+F[1,B,C,A,(D>>3)&1]+F[2,C,D,B,A&1]+F[3,D,A,C,(B>>1)&1])
assert min(Q)>=0
# Every possible 20-bit central/cardinal assignment. Four literal diagonal bits.
Z=np.arange(1<<20,dtype=np.int32)
m=[(Z>>(4*i))&15 for i in range(5)]
orig=((0,0),(0,2),(2,0),(0,-2),(-2,0))
Dg=((2,2,2),(2,-2,3),(-2,-2,0),(-2,2,1))
coords=[(x+u,y+v) for x,y in orig for u,v in xy]+[(x+xy[k][0],y+xy[k][1]) for x,y,k in Dg]
assert len(coords)==len(set(coords))==24
base=128*np.array([i.bit_count() for i in range(16)],dtype=np.int16)[m[0]]-64
sig=[]
for x,y in xy:
 signal=np.zeros(len(Z),dtype=np.int16)
 for j,(u,v) in enumerate(coords[:20]):
  w=max(0,min(2,3-abs(u-x)-abs(v-y)))
  if w:signal+=w*((Z>>j)&1)
 sig.append(signal)
T=np.empty((16,1<<20),dtype=np.int16)
for b in range(16):
 cost=base.copy();ok=np.ones(len(Z),dtype=bool)
 for i in range(4):
  bit=(b>>i)&1
  cost+=F[i,m[0],m[i+1],m[(i+1)%4+1],bit]
  ok&=(sig[i]+bit>=2)
 assert np.min(cost[ok])>=0
 T[b]=np.where(ok,cost,30000)
del Z,m,base,sig
T=T.reshape((16,)*6)
# All masks compatible with actual fixed bits; no symmetry reduction.
@lru_cache(None)
def options(a,b,k):return [z for z in range(1<<k) if (z&a)==a and not(z&b)]
def mk(V,P,N,ox,oy):
 return tuple(sum(1<<i for i,(x,y) in enumerate(V) if (x+ox,y+oy) in S) for S in (P,N))
@lru_cache(None)
def qmin(a,b):
 return int(min(Q[options(a,b,16)]))
@lru_cache(None)
def smin(a,b):
 O=[options((a>>(4*j))&15,(b>>(4*j))&15,4) for j in range(6)]
 best=30000
 for k in O[5]:
  z=int(T[k][np.ix_(*O[:5][::-1])].min())
  best=min(best,z)
  if best==0:break
 return best
phase=load('evidence/torus-BAD-TRIPLE-PHASE-CHARGE-20261206/inputs/bad-triple-phase-charge.json','55ecaebe63380877c28fbfa40fbee31ccf0dc69ac84665e49033a12b043f17ef')
branches=load('evidence/torus-BAD-TRIPLE-PHASE-BRANCH-20261206/inputs/bad-triple-phase-branch.json','87fe05031ec51aa3d832e49701cc2bd3cd5aec0d908b82418c610ca24a35bc7c')+load('evidence/torus-BAD-TRIPLE-PHASE-BRANCH-LAST-20261206/inputs/bad-triple-phase-branch-convertible.json','667b6e6aabea4233f24196035fb07772c50097356883737b2e2c8c1e35d3abb2')
proofs={x['index']:x['proof'] for x in branches}
assert len(proofs)==len(branches)==18
seen=set();leaves=0;remain=[]
for i,row in enumerate(rings['rows']):
 C=set(map(tuple,row['shape']))
 # Original coordinates: (u,v) -> (u+v,u-v), opposite square center shifted (1,0).
 P0={(u+v,u-v) for u,v in C}
 N={(u+v,u-v) for u in range(-2,3) for v in range(-2,6) if any(max(abs(u-x),abs(v-y))<=2 for x,y in C)}-P0
 N|={(u+v+1,u-v) for u,v in row['forbidden_centers']}
 vals=[]
 for j,rec in enumerate(row['minimum_patterns']):
  P=P0|{(u+v+1,u-v) for u,v in rec['sites']};assert not P&N
  # Enumerate a bounding box of origins; independent from translation-union discovery.
  def origins(S,V):
   a=[p[0] for p in S];b=[p[1] for p in S];x=[p[0] for p in V];y=[p[1] for p in V]
   return product(range(min(a)-max(x),max(a)-min(x)+1),range(min(b)-max(y),max(b)-min(y)+1))
  Qs=[]
  for x,y in origins(P,V):
   a,b=mk(V,P,N,x,y)
   if a:Qs.append(((x,y),qmin(a,b)))
  Ss=[]
  for x,y in origins(P|N,coords):
   a,b=mk(coords,P,N,x,y)
   if a|b:Ss.append(((x,y),smin(a,b)))
  for group in (Qs,Ss):
   for ax in (0,1):assert max(p[ax] for p,c in group)-min(p[ax] for p,c in group)<20
  q=sum(c for _,c in Qs);s=sum(c for _,c in Ss)
  assert [q,s,q+s]==old[i][j],(i,j,q,s,old[i][j])
  sums=[0]*4
  for (x,y),c in Qs+Ss:sums[2*(x%2)+y%2]+=c
  assert sums==phase[i][j]
  if max(sums)<=128:
   assert i==1 and j in proofs;seen.add(j)
   # Keep original factor origins; any further selected/absent bits restrict minima.
   def replay(node,p,n):
    global leaves
    if 'v' not in node:
     assert set(node)=={'phase','lower'} and 0<=node['phase']<4
     t=node['phase'];total=0
     for group,vs,fn in ((Qs,V,qmin),(Ss,coords,smin)):
      for (x,y),c in group:
       if 2*(x%2)+y%2==t:total+=fn(*mk(vs,p,n,x,y))
     assert total==node['lower'] and total>128
     leaves+=1;return
    assert set(node)=={'v','0','1'}
    z=tuple(node['v']);assert z not in p|n
    replay(node['0'],p,n|{z})
    replay(node['1'],p|{z},n)
   if proofs[j] is None:remain.append(j)
   else:replay(proofs[j],P,N)
  vals.append(q+s)
 print('PASS type',i,'patterns',len(vals),'minimum',min(vals),'above256',sum(v>256 for v in vals),'above512',sum(v>512 for v in vals),flush=True)
assert seen==set(proofs)
print('PASS all216 phase charge sums; all18 branch roots covered; exact leaves',leaves,'remaining',remain,flush=True)
assert not remain
