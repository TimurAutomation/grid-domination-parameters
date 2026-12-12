"""Exact local certificate on a literal zero-open-load domino.
Finite complete pair-witness roots, exact star/square minima for two verified
corner certificates. Positive local exclusion only if every root/leaf closes.
"""
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
import base64,zlib,struct,hashlib,json,numpy as np,time
from collections import defaultdict
t0=time.monotonic()
raw=zlib.decompress(base64.b64decode(Path('programs/2026-12-09-torus-orf-cut-certificate.b64').read_bytes()))
assert hashlib.sha256(raw).hexdigest()=='22167d3f3e223fad858b924c1c649b2218bd656e656d7d3d7e06cc42bc583a39'
cut=struct.unpack('<4224h',raw)
raw2=Path('evidence/torus-orf-aux-reprice-20261209/inputs/torus-orf-aux-reprice.json').read_bytes()
assert hashlib.sha256(raw2).hexdigest()=='9988588ea8cc58f6d4428a949ce18b523fdc9eab300f5707a85991fb2cd2c01c'
strong=json.loads(raw2)['certificate']['values']
scales=np.array([720,1024],dtype=np.int64)
def perm(m,f):return sum(1<<(f(j)%4) for j in range(4) if m>>j&1)
def key(i,m,n,e,d):
 x,y,z=(perm(t,lambda j:j-i) for t in (m,n,e))
 return min((x,y,z,d),(perm(x,lambda j:-j),perm(z,lambda j:-j),perm(y,lambda j:-j),d))
ids={};F=np.empty((2,4,16,16,16,2),dtype=np.int32)
for i,m,n,e,d in product(range(4),range(16),range(16),range(16),range(2)):
 q=key(i,m,n,e,d);k=ids.setdefault(q,len(ids));F[:,i,m,n,e,d]=(cut[k],strong[k])
assert len(ids)==4224
xy=((1,1),(1,0),(0,0),(0,1));dirs=((0,0),(0,2),(2,0),(0,-2),(-2,0));diag=((2,2,2),(2,-2,3),(-2,-2,0),(-2,2,1))
blocks=((0,0),(0,2),(2,2),(2,0));V=tuple((x+u,y+v) for x,y in blocks for u,v in xy)
S=tuple((x+u,y+v) for x,y in dirs for u,v in xy)+tuple((x+xy[k][0],y+xy[k][1]) for x,y,k in diag)
assert len(set(S))==24
a,b,c,d=np.indices((16,)*4,dtype=np.int32).reshape(4,-1)
m=a|(b<<4)|(c<<8)|(d<<12)
Q=np.empty((2,65536),dtype=np.int32)
Q[:,m]=-F[:,0,a,b,d,(c>>2)&1]-F[:,1,b,c,a,(d>>3)&1]-F[:,2,c,d,b,a&1]-F[:,3,d,a,c,(b>>1)&1]
assert Q.min()>=0
# Independent literal checks that local square charges really have both proven penalties.
def N(v):return {(v[0]+x,v[1]+y) for x,y in ((1,0),(-1,0),(0,1),(0,-1))}
H=np.zeros(65536,dtype=np.int32);P=np.zeros(65536,dtype=np.int32);m=np.arange(65536)
for v in V:
 for e in ((1,0),(0,1)):
  w=(v[0]+e[0],v[1]+e[1]);x,y=N(v),N(w)
  if x|y<=set(V):
   a=sum(1<<V.index(u) for u in x);b=sum(1<<V.index(u) for u in y)
   H+=((m&a)!=0)==((m&b)!=0)
for i,j in combinations(range(16),2):
 if 1<=sum(abs(V[i][k]-V[j][k]) for k in (0,1))<=3:P+=(m>>i)&(m>>j)&1
assert np.min(Q[0]-20*H)>=0 and np.min(Q[1]-16*P)>=0
con=np.zeros((5,16,4),dtype=np.int16)
for j,(x,y) in enumerate(dirs):
 for m in range(16):
  for i,(u,v) in enumerate(xy):
   con[j,m,i]=sum(max(0,min(2,3-abs(x+a-u)-abs(y+b-v))) for k,(a,b) in enumerate(xy) if m>>k&1)
opts={(a,b):np.array([m for m in range(16) if m&a==a and not m&b],dtype=np.int32) for a,b in product(range(16),repeat=2) if not a&b}
@lru_cache(None)
def square(a,b):
 unk=65535&~(a|b);s=unk;best=[10**9,10**9]
 while True:
  w=Q[:,a|s];best=[min(best[i],int(w[i])) for i in (0,1)]
  if best==[0,0] or not s:return tuple(best)
  s=(s-1)&unk
@lru_cache(None)
def star(a,b):
 K=[((a>>(4*j))&15,(b>>(4*j))&15) for j in range(5)]
 di=[1 if a>>(20+j)&1 else 0 if b>>(20+j)&1 else -1 for j in range(4)]
 M=[opts[z] for z in K];best=[10**9,10**9]
 for m in M[0]:
  N,E,S,W=np.ix_(*M[1:]);shape=tuple(len(a) for a in M[1:])
  cost=np.broadcast_to((scales*int(m).bit_count()-scales//2).reshape(2,1,1,1,1),(2,*shape)).copy()
  ok=np.ones(shape,dtype=bool)
  for i,(u,v) in enumerate(((N,E),(E,S),(S,W),(W,N))):
   sig=con[0,m,i]+con[1,N,i]+con[2,E,i]+con[3,S,i]+con[4,W,i]
   f0=F[:,i,m,u,v,0];f1=F[:,i,m,u,v,1]
   if di[i]==0:ok&=sig>=2;cost+=f0
   elif di[i]==1:ok&=sig>=1;cost+=f1
   else:ok&=sig>=1;cost+=np.where(sig==1,f1,np.minimum(f0,f1))
  if np.any(ok):
   z=cost[:,ok].min(axis=1);assert z.min()>=0
   best=[min(best[i],int(z[i])) for i in (0,1)]
   if best==[0,0]:break
 return tuple(best)
u=(0,0);v=(1,0);neg=N(u)|N(v)
def far(p):return {(p[0]+x,p[1]+y) for x,y in product(range(-2,3),repeat=2) if abs(x)+abs(y)==2}-neg
roots={tuple(sorted(a+b)) for a in combinations(sorted(far(u)),2) for b in combinations(sorted(far(v)),2)}
assert len(roots)==100
# All configurations have these literal eight absent bits, at least one pair
# chosen in each endpoint's five remaining distance-two sites.
def bits(L,pos,neg,o):
 x,y=o
 return sum(1<<i for i,(a,b) in enumerate(L) if (x+a,y+b) in pos),sum(1<<i for i,(a,b) in enumerate(L) if (x+a,y+b) in neg)
def origin(L,F):return {(x-a,y-b) for x,y in F for a,b in L}
def excluded(t):
 return next(((i,j,int(t[i,j])) for i,j in product(range(2),range(4)) if t[i,j]>scales[i]),None)
out=[]
for idx,root in enumerate(sorted(roots)):
 pos=set(root);assert not pos&neg
 orig=[sorted(origin(V,pos|neg)),sorted(origin(S,pos|neg))]
 # Actual torus m,n>=22, all translated factor origins inject in each type.
 assert all(max(x[i] for x in o)-min(x[i] for x in o)<22 for o in orig for i in (0,1))
 total=np.zeros((2,4),dtype=np.int64)
 for typ,L in enumerate((V,S)):
  for x,y in orig[typ]:
   a,b=bits(L,pos,neg,(x,y));z=(square if typ==0 else star)(a,b)
   total[:,2*(x%2)+y%2]+=z
 out.append(dict(root=root,totals=total.tolist(),exclusion=excluded(total)))
 if idx%20==0:print('root',idx,'excluded',sum(r['exclusion'] is not None for r in out),'time',time.monotonic()-t0,flush=True)
closed=sum(r['exclusion'] is not None for r in out)
print('COMPLETE ROOT MINIMA',closed,'of',len(out),'minimum maximum phase ratios',min(max(max(x['totals'][i])/scales[i] for i in (0,1)) for x in out),flush=True)
Path('torus-zero-domino-phase.json').write_text(json.dumps(dict(status='PASS',roots=out,excluded=closed,residual=len(out)-closed,scope='Actual zero-domino necessary patterns; Delta<=1. Full closure only if all100 excluded.'),indent=2))
