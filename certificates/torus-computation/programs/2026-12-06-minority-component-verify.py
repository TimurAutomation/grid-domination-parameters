"""Independent connected-shape generation and bounded square-cover enumeration.
Literal original toroidal clipped reception; no optimizer or imported model."""
import sys,json,hashlib,itertools as I
from pathlib import Path
from collections import defaultdict,Counter
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=='ba4b9ab21df3757d948bd09cd98d4fb1ae5a12dd447d34b2fc0372b27ed3435b'
a=json.loads(raw)
def transform(S):
 P=[]
 for v in range(8):
  A=[(((-1)**(v&1))*(y if v&4 else x),((-1)**((v>>1)&1))*(x if v&4 else y)) for x,y in S]
  l=min(x for x,y in A);b=min(y for x,y in A)
  P.append(tuple(sorted((x-l,y-b) for x,y in A)))
 return min(P)
def ds(p,q):return max(abs(p[0]-q[0]),abs(p[1]-q[1]))
C={((0,0),)};shapes=set(C)
for k in (2,3):
 C={transform(set(S)|{(p[0]+x,p[1]+y)}) for S in C for p in S for x,y in I.product(range(-2,3),repeat=2) if (p[0]+x,p[1]+y) not in S}
 shapes|=C
assert shapes=={tuple(map(tuple,r['shape'])) for r in a['shapes']} and len(shapes)==37
tested=0;bad=0;actual=0;subs=0
for r in a['shapes']:
 S=set(map(tuple,r['shape']));k=len(S)
 U=sorted(S|{p for x,y in S for p in I.product(range(x-1,x+2),range(y-1,y+2)) if sum(ds(p,q)==1 for q in S)>=2})
 assert U==list(map(tuple,r['closure']))
 ix={v:i for i,v in enumerate(U)}
 # Candidate squares from centers of opposite color, represented by
 # lower left integer coordinates of their four minority neighbors.
 Q=sorted({sum(1<<ix[v] for v in U if v[0] in (x,x+1) and v[1] in (y,y+1)) for u,w in U for x in (u-1,u) for y in (w-1,w)})
 # Independent enumeration of all k-square unions, not residual recurrence.
 full=(1<<len(U))-1;C={0};best=None;good=set()
 for j in range(1,5):
  C={p|q for p in C for q in Q};tested+=len(C)
  if j==k:good=set(C)
  if full in C and best is None:best=j
 assert best==r['closure_minimum']
 assert good
 ok=[any(mask&~p==0 for p in good) for mask in range(full+1)]
 badsets=[[U[i] for i in range(len(U)) if mask>>i&1] for mask in range(1,full+1) if not ok[mask] and all(ok[mask^(1<<i)] for i in range(len(U)) if mask>>i&1)]
 assert [[list(v) for v in W] for W in badsets]==r['minimal_obstructions'];subs+=len(ok)
 if badsets:
  bad+=1
  assert len(badsets)==1 and len(badsets[0])==4
  assert all(ds(p,q)>1 for p,q in I.combinations(badsets[0],2))
assert bad==3 and subs==a['subset_checks']
# Independent original torus distances, check full actual cover and
# exact local obstruction for the fixed-majority witness.
for r in a['controls']:
 m,n=r['m'],r['n'];V=list(I.product(range(m),range(n)));S=set(map(tuple,r['minority']))
 def d(p,q):x=abs(p[0]-q[0]);y=abs(p[1]-q[1]);return min(x,m-x)+min(y,n-y)
 def orig(p):return ((p[0]+p[1]+8)%m,(p[0]-p[1]+8)%n)
 W=set(map(orig,r['obstruction']))
 F={q for q in V if any(d(p,q)==1 for p in W)}
 assert F==set(map(tuple,r['majority_excluded']))
 M={p for p in V if sum(p)%2}-F;T=M|S
 fail=[p for p in V if sum(max(0,min(2,3-d(p,q))) for q in T)<2]
 assert fail==list(map(tuple,r['failed_receivers']))
 if not fail:
  actual+=1
  assert all(not any(d(p,q)==1 for q in M) for p in W)
  assert all(sum(d(p,q)==1 for p in W)<=1 for q in V)
 else:
  assert len(fail)==2
  for p in fail:
   assert p not in S and sum(p)%2==0 and all(q in F for q in V if d(p,q)==1)
   assert sum(d(p,q)==2 for q in S)==1
   assert all(any(d(q,s)<=4 for s in S) for q in V if d(p,q)==2)
assert actual==2
out={'result':'PASS','shapes':len(shapes),'all_subsets_verified':subs,'square_union_states':tested,'geometric_obstruction_shapes':bad,'actual_obstruction_shapes':actual,'impossible_spaced_shape':1,
 'scope':'Independent exact generation and square-union covering check; actual original clipped signals on20x20 witnesses; spaced obstruction impossible even with other disconnected minority components. For m,n even>=14 and all chosen-color interaction comps<=3, M<=|T|+number of bad triples; absent bad triples, no-cost monochromatic conversion. Not unrestricted mixed equality.'}
Path('minority-component-verified.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
print(json.dumps(out))
