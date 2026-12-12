"""Independent backward exact conditional T1/T2 physical min mass.
No forward rank tables or solver outputs used in recurrence."""
from pathlib import Path
import numpy as np,struct,json,zlib,hashlib
from collections import defaultdict,Counter
def pin(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h,(str(p),h);return p
K=19683;rev=lambda k:(k%K)*K+k//K
Dpot=dict(struct.iter_unpack('<QB',zlib.decompress(pin('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib','bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677').read_bytes())))
E=lambda k:Dpot.get(rev(k),0)-Dpot.get(k,0)
P=((np.arange(K)[:,None]//3**np.arange(8,-1,-1))%3).astype(np.int16)
W=np.array([0,0,0,1,1,2],dtype=np.int16);R=np.array([0,1,2,0,1,0],dtype=np.int16);D=np.array([0,3,5],dtype=np.int64)
def verify(t,tasks,expected):
 M=8+t;CODES=[np.array([0],dtype=np.int64)]
 for k in range(1,M+1):
  c=(CODES[-1][:,None]*6+np.arange(6)[None,:]).ravel()
  d=(c[:,None]//6**np.arange(k-1,-1,-1))%6
  w=W[d];r=R[d];s=w.copy();s[:,1:]+=w[:,:-1];s[:,:-1]+=w[:,1:]
  CODES.append(c[(r<=np.maximum(0,2-s)).all(axis=1)])
 assert len(CODES[M])==({9:450410,10:1846415}[M])
 ops={}
 for i in range(M):
  k=M-i
  pre=np.repeat(CODES[i],len(CODES[k]));su=np.tile(CODES[k],len(CODES[i]))
  p=pre%6;head=su//6**(k-1);rest=su%6**(k-1)
  ow=W[head];orr=R[head];pw=W[p] if i else np.zeros_like(p)
  rs=np.searchsorted(CODES[k-1],rest);assert np.array_equal(CODES[k-1][rs],rest)
  for ghost in (range(3) if i==M-1 else (0,)):
   arr=[]
   for c in range(3):
    use=np.flatnonzero(c>=orr).astype(np.int32)
    new=pre*6+D[c]+np.maximum(0,2-c-ow-pw-ghost)
    if i:new=(pre-p+D[pw]+np.maximum(0,R[p]-c))*6+D[c]+np.maximum(0,2-c-ow-pw-ghost)
    ix=np.searchsorted(CODES[i+1],new);assert np.array_equal(CODES[i+1][ix],new)
    dst=ix*len(CODES[k-1])+rs
    arr.append((use,dst[use].astype(np.int32)))
   ops[i,ghost]=(len(pre),arr)
 ds=(CODES[M][:,None]//6**np.arange(M-1,-1,-1))%6
 term=np.where((R[ds]==0).all(axis=1),0,10000).astype(np.int16)
 def backward(g,q,l,fixed):
  for i in range(M-1,-1,-1):
   size,arr=ops[i,q if i==M-1 else 0];out=np.full(size,10000,dtype=np.int16)
   for c,(use,dst) in enumerate(arr):
    if i==M-1 and (c<l or fixed is not None and c!=fixed):continue
    out[use]=np.minimum(out[use],g[dst]+c)
   g=out
  return g
 def low(q,e,j):
  if j>=9:return 0
  return max(0,2-int(q[j]+e[j]+(q[j-1] if j else 0)+q[j+1]))
 groups=defaultdict(list)
 for idx,z in enumerate(tasks):
  _,a,b,p,q=z['key'];p0,p1=p[0],p[-1];q0=q[0] if q else None
  groups[b,p1,q0].append((idx,a,p0,z))
 result={}
 for (b,p1,q0),vv in groups.items():
  Q,G=P[list(divmod(b,K))]
  Q=np.r_[Q,p1,0] if t==2 else np.r_[Q,p1]
  G=np.r_[G,0,0] if t==2 else np.r_[G,0]
  g=term.copy()
  # Backward min-plus for reversed physical scan (right to left).
  # Free leftmost col0 is last scan step, so process j increasing.
  for j in range(M):
   g=backward(g,int(Q[j]),low(Q,G,j),q0 if t==2 and j==M-1 else None)
  for idx,a,p0,z in vv:
   A,B=P[list(divmod(a,K))]
   # Independent closed expression for the constant in T_t=10M_free+offset.
   _,_,_,p,q=z['key']
   delta=4*sum(p)-4*sum(q)
   off=8*int(A.sum()+Q[:9].sum())+2*int(B.sum()+G[:9].sum())-2*int(A[-1]+Q[8])+delta-400-80*(t-1)-E(a)-E(b)
   assert off==z['offset'],(z,off)
   A=np.r_[A,p0,0] if t==2 else np.r_[A,p0]
   B=np.r_[B,0,0] if t==2 else np.r_[B,0]
   # Initial right fixed face state: every first9 receiver required;
   # T2's row9 receiver outside the charged triangle omitted.
   cross=A[:M]+B[:M]+A[1:]
   cross[1:]+=A[:M-1]
   need=np.maximum(0,2-cross)
   if t==2:need[9]=0
   digits=D[A[:M]]+need
   key=int(digits@6**np.arange(M-1,-1,-1));rank=int(np.searchsorted(CODES[M],key))
   assert CODES[M][rank]==key
   mass=int(g[rank]) if g[rank]<10000 else 30000
   assert mass==expected[idx],(t,idx,mass,expected[idx])
   result[idx]=dict(key=z['key'],mass=mass,offset=off,price=10*mass+off)
 print('INDEPENDENT CONDITIONAL T',t,'states',len(CODES[M]),'groups',len(groups),'cases',len(result),'prices',Counter(x['price'] for x in result.values()),flush=True)
 return [result[i] for i in range(len(tasks))]
primary=json.loads(pin('rectangle-final-conditional-tasks.json','c1c7b959108a6a22e0356208d42261fa36c904168108fd131f345f7830570073').read_bytes())
rows=[]
for t,h in [(1,'0ed4c934c7b3a8e621a074a0e6fe023145d3c413d56c5d66c8cb83fc7b035ea2'),(2,'144bd02c2f02b60327912d5d3e8f507989186368c0363e5b12e55d9529e1bd6b')]:
 tasks=[z for z in primary['tasks'] if z['key'][0]==t]
 expected=dict(tuple(map(int,l.split())) for l in pin(f'rectangle-final-cond-{t}-out.txt',h).read_text().splitlines())
 rows+=verify(t,tasks,expected)
assert len(rows)==17
def key(k):return (*k[:3],tuple(k[3]),tuple(k[4]))
prices={key(z['key']):z['price'] for z in rows};gaps={}
for name,rr in primary['cases'].items():
 z=[sum(max(l,prices.get(key(k),l)) for k,l in r['tasks'])+r['other']-r['budget'] for r in rr]
 assert min(z)>0
 gaps[name]=dict(minimum=min(z),histogram=dict(Counter(z)),rows=len(z))
assert {k:v['minimum'] for k,v in gaps.items()}=={'20x20':30,'20x23':40,'21x21':20,'21x22':20}
result=dict(status='PASS',scope='Independent exact conditional T1/T2 mass minima for all 17 high corners, all remaining finite strict cases excluded',minima=rows,gaps=gaps)
Path('rectangle-final-nine-independent-minima.json').write_text(json.dumps(result,indent=2))
print('COMPLETE INDEPENDENT FINAL CORNERS',gaps,flush=True)
