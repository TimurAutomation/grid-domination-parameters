"""Independent exhaustive minimal-cover antichain and row-profile square DP."""
import sys,json,hashlib,itertools as I
from pathlib import Path
from collections import Counter
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=='73246cd60cad1654c1084e527a8d6d13edbd5df56bfb2a182b1c6560d8fa4743'
z=json.loads(raw)
def dist(a,b):return max(abs(a[0]-b[0]),abs(a[1]-b[1]))
def points(a):return {(a[0]+i,a[1]+j) for i,j in I.product((0,1),repeat=2)}
def near(Q):return {(x+i,y+j) for x,y in Q for i,j in I.product((-1,0,1),repeat=2)}
def anchors(Q):return {(x-i,y-j) for x,y in Q for i,j in I.product((0,1),repeat=2)}
def mset(seq):return {tuple(t) for t in seq}
def cost(W,T):
 # Row transfer: coverage from squares anchored one row earlier plus
 # current anchors. Exact minimal count, including last boundary row.
 lo=min(y for x,y in W);hi=max(y for x,y in W)
 x0=min(x for x,y in W)
 def mask(X):return sum(1<<(x-x0) for x in set(X))
 dp={0:0}
 for y in range(lo,hi+2):
  V=sorted(x for x,t in W if t==y)
  required=mask(x for x,t in T if t==y)
  opts={}
  for n in range(1<<len(V)):
   k=n.bit_count()
   c=mask(v+i for j,v in enumerate(V) if n>>j&1 for i in (0,1))
   opts[c]=min(k,opts.get(c,100))
  new={}
  for p,t in dp.items():
   for c,k in opts.items():
    if required&~(p|c):continue
    new[c]=min(new.get(c,100),t+k)
  dp=new
 return min(dp.values())
out=[]
for row in z['rows']:
 C=mset(row['shape']);R=near(C);U=C|{p for p in R if sum(dist(p,q)==1 for q in C)>=2}
 B=anchors({(-1,0),(1,0),(-1,2),(1,2)});H={b for b in B if not points(b)&C}
 assert B==mset(row['forbidden_centers']) and H==mset(row['required_P_receivers']) and R-U==mset(row['required_S_receivers'])
 W=anchors(R)|near(H);A=W-B
 assert W==mset(row['patch']) and A==mset(row['allowed_sites'])
 assert max(x for x,y in W)-min(x for x,y in W)<7 and max(y for x,y in W)-min(y for x,y in W)<7
 # Each requirement is a choice of one or two actual sites. Distributive
 # product of antichains, remove all proper supersets after every row.
 # Unlike discovery DFS, no unsatisfied constraint branch.
 opts=[]
 for p in R-U:opts.append({frozenset({a}) for a in A if p in points(a)})
 for p in H:opts.append({frozenset(q) for q in I.combinations(sorted(a for a in A if dist(a,p)==1),2)})
 K={frozenset()};states=0
 for opts0 in sorted(opts,key=len):
  N={s|o for s in K for o in opts0};states+=len(N);K=set()
  for s in sorted(N,key=len):
   if not any(t<=s for t in K):K.add(s)
 data={frozenset(mset(p['sites'])):p for p in row['minimum_patterns']}
 assert K==set(data)
 hist=Counter();minimum=1000;sz=100
 for S in K:
  L={next(iter(S))}
  while True:
   M=L|{p for p in S if any(dist(p,q)<=2 for q in L)}
   if M==L:break
   L=M
  assert L==S
  sz=min(sz,len(S))
  T={(u+v,u-v) for u,v in C}|{(u+v+1,u-v) for u,v in S}
  # Explicitly enumerate every 4x4 origin containing a pair, not formula.
  pair=0
  for p,q in I.combinations(T,2):
   if 1<=sum(abs(a-b) for a,b in zip(p,q))<=3:
    pair+=sum(q[0] in range(x,x+4) and q[1] in range(y,y+4) for x,y in I.product(range(p[0]-3,p[0]+1),range(p[1]-3,p[1]+1)))
  assert pair==data[S]['pair_window_charge'];minimum=min(minimum,pair)
  target=R|set().union(*(points(a) for a in S))
  inc=cost(W,target)-len(S)
  assert inc==data[S]['conversion_increment'];hist[inc]+=1
 assert sz==row['min_ring_size']==8 and minimum==row['min_pair_window_charge']
 assert sorted(hist.items())==list(map(tuple,row['conversion_histogram']))
 out.append({'shape':row['shape'],'minimal_patterns':len(K),'antichain_states':states,'min_ring_size':sz,'pair_charge':minimum,'histogram':sorted(hist.items())})
result={'result':'PASS','rows':out,'scope':'Independent exact antichain generation of all minimal actual necessary ring patterns and row transfer covering of entire former P footprint plus R. Both bad triple types force >=8 connected opposite-color sites. No-cost patch sufficient for 48 type B minimal patterns. No general unrestricted optimality.'}
Path('bad-triple-forced-ring-verified.json').write_text(json.dumps(result,separators=(',',':')),encoding='utf-8')
print(json.dumps(result))
