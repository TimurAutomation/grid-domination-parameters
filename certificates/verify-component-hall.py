"""Solver-free independent verification of the full strength-four demand-one component-Hall proof.
Original retained-point Chebyshev graph; exact four RUP certificates; all
component and matching bridge invariants are analytic, controls are finite."""
from itertools import product,combinations
from collections import defaultdict,deque,Counter
from pathlib import Path
from random import Random
import hashlib,json
p=Path(__file__).with_name('component-hall.json')
raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()=='95886393a36ed2ebd8214324e6d517aad4793c38c1c67539d7893dee2825b934'
d=json.loads(raw)
# Literal original graph: retained points on a square grid, Chebyshev1.
D=((0,1),(1,0),(0,-1),(-1,0))
V0=list(product(range(-8,9),range(-8,9),range(4)))
pt={(3*x+D[i][0],3*y+D[i][1]):(x,y,i) for x,y,i in V0}
G={v:set() for v in V0}
for (x,y),v in pt.items():
 for a,b in product((-1,0,1),repeat=2):
  if (a or b) and (x+a,y+b) in pt:G[v].add(pt[x+a,y+b])
def ball(v):
 s={v};front=s
 for _ in range(3):front=set().union(*(G[w] for w in front))-s;s=s|front
 return s
V=list(product(range(-5,6),range(-5,6),range(4)))
B={v:sorted(ball(v)) for v in V}
C=sorted(set().union(*map(set,B.values())));assert C==list(map(tuple,d['variables'])) and len(C)==668
assert all(len(b)==17 for b in B.values())
ix={v:i+1 for i,v in enumerate(C)}
base=[[ix[w] for w in B[v]] for v in V]
S=[(-1,-2),(-1,0),(0,-1),(1,-2),(1,0)]
cross={(0,0),(-1,0),(1,0),(0,-1),(0,1)}
assert {(x,y) for x,y,i in B[(0,0,0)] if i==0}==cross
for j in range(4):
 assert [sum(v[2]==i for v in ball((0,0,j))) for i in range(4)]==[4+(i==j) for i in range(4)]
# g = c_O if c_N>0, else c_O-1. All receivers are covered.
# g=0 iff at most one O and not simultaneously an N and an O.
for a,b in product(range(6),range(13)):
 if a+b==0:continue
 g=a+b-max(1,a);assert g>=0
 assert (g==0)==(b<=1 and (a==0 or b==0))
 if a>0:assert g==b
def guard(t):
 x,y,i=t
 forbidden=[(-2,0),(-1,-1),(-1,0),(-1,1),(0,-2),(0,-1),(0,1),(1,-1),(1,0),(1,1),(2,0)]
 forbidden.remove((-2,0))
 return [[ix[t]]]+[[-ix[(x+a,y+b,0)]] for a,b in sorted(forbidden)]
def gzero(v):
 a=[ix[w] for w in B[v] if w[2]==0];b=[ix[w] for w in B[v] if w[2]!=0]
 assert len(a)==5 and len(b)==12
 return [[-i,-j] for i,j in combinations(b,2)]+[[-i,-j] for i in a for j in b]
def case(m):
 clauses=base+guard((0,0,0))
 for j,(x,y) in enumerate(S):
  v=(x,y,0)
  if (j==0 and m&1) or (j==3 and m&2):
   t=(2*x,-2,0);assert t in B[v]
   clauses+=guard(t)
   O=[ix[w] for w in B[v] if w[2]!=0]
   clauses += [O]+[[-a,-b] for a,b in combinations(O,2)]
  else:clauses+=gzero(v)
 return clauses
# Independent RUP checker: maintain whole clause database (ignore deletions).
# No SAT solver, no external proof-checking library.
def verify_rup(clauses,proof):
 db=[];occ=defaultdict(list);units=[]
 def add(clause):
  c=tuple(dict.fromkeys(clause));assert all(0<abs(a)<=len(C) for a in c)
  idx=len(db);db.append(c)
  for a in c:occ[a].append(idx)
  if len(c)<=1:units.append(c)
 for c in clauses:add(c)
 def rup(c):
  if any(-a in c for a in c):return True
  remaining=list(map(len,db));assigned=set();q=deque(-a for a in c)
  for u in units:
   if not u:return True
   q.append(u[0])
  while q:
   a=q.popleft()
   if -a in assigned:return True
   if a in assigned:continue
   assigned.add(a)
   for j in occ[-a]:
    remaining[j]-=1
    if remaining[j]>1:continue
    v=db[j]
    if any(b in assigned for b in v):continue
    free=[b for b in v if -b not in assigned]
    if not free:return True
    if len(free)==1:q.append(free[0])
  return False
 n=deletes=0;empty=False
 for line in proof:
  x=line.split()
  if x[0]=='d':deletes+=1;continue
  assert x[-1]=='0';c=tuple(map(int,x[:-1]))
  assert rup(c),('not RUP',n,c)
  add(c);n+=1
  if not c:empty=True;break
 return empty,n,deletes,rup
assert [r['mask'] for r in d['rows']]==list(range(4))
proof_counts=[]
for rec in d['rows']:
 m=rec['mask'];clauses=case(m);assert clauses==rec['clauses']
 assert len(clauses)==1125-48*m.bit_count()
 empty,n,deletes,_=verify_rup(clauses,rec['proof']);assert empty
 T={C[i-1] for i in rec['negative_control']}
 assert all(T.intersection(b) for b in B.values())
 guards=guard((0,0,0))
 for i,t in enumerate(((-2,-2,0),(2,-2,0))):
  if m>>i&1:guards+=guard(t)
 assert all(any((C[abs(a)-1] in T)==(a>0) for a in row) for row in guards)
 # Deliberately corrupted empty-clause certificate on a known feasible guard formula.
 _,_,_,rup=verify_rup(base+guards,[]);assert not rup(())
 proof_counts.append([m,n,deletes])
 print('PASS exact top mask',m,'RUP',n,'deletions ignored',deletes,flush=True)
# All possible inverse stencils at a common receiver. Distinct component reps
# have L1 distance>2; a triple is impossible, pairs exactly the two diagonals.
T=[(-x,-y) for x,y in S]
dist=lambda a,b:abs(a[0]-b[0])+abs(a[1]-b[1])
pairs=[(a,b) for a,b in combinations(T,2) if dist(a,b)>2]
assert {frozenset((a,b)) for a,b in pairs}=={frozenset(((-1,2),(1,0))),frozenset(((-1,0),(1,2)))}
assert not any(all(dist(a,b)>2 for a,b in combinations(Q,2)) for Q in combinations(T,3))
for s in S:
 other={(s[0]-t[0],s[1]-t[1]) for t in S if dist(s,t)>2}
 expected={(-1,-2):{(-2,-2)},(-1,0):{(-2,2)},(0,-1):set(),(1,-2):{(2,-2)},(1,0):{(2,2)}}[s]
 assert other==expected
# Exact overlap of N crosses, and axial midpoint multiplicity.
for a,b in product(range(-4,5),repeat=2):
 if not(a or b):continue
 inter=cross&{(a+x,b+y) for x,y in cross}
 assert len(inter)==(2 if abs(a)+abs(b)==1 or abs(a)==abs(b)==1 else 1 if abs(a)+abs(b)==2 else 0)
# Actual periodic controls on even large tori. Use direct original graph
# masks from literal geometry; actual coverage by independently checked
# reference pattern and additions, plus arbitrary dense randomized covers.
rng=Random(17041)
controls=0;treecount=0
for m,n in ((12,16),(16,20),(20,24)):
 P=list(product(range(m),range(n),range(4)));A=set(P)
 def mod(v):return (v[0]%m,v[1]%n,v[2])
 local={v:{mod((v[0]+x,v[1]+y,i)) for x,y,i in ball((0,0,v[2]))} for v in P}
 # Reference pattern exactly two tower types, period2x4.
 ref={v for v in P if (v[0]%2,v[1]%4,v[2]) in ((0,0,1),(1,2,3))}
 assert 16*len(ref)==len(P) and all(ref&b for b in local.values())
 for caseid in range(60):
  if caseid%2==0:
   selected=ref|{v for v in P if rng.random()<rng.choice((.01,.04,.12))}
  else:
   selected={v for v in P if rng.random()<rng.choice((.03,.12,.3))}
   for v in P:
    if not selected&local[v]:selected.add(v)
  assert all(selected&b for b in local.values())
  X={v for v in selected if v[2]==0}
  R=[v for v in P if v[2]==0]
  c={v:len(local[v]&X) for v in R}
  g={v:len(local[v]&selected)-max(1,c[v]) for v in R}
  assert all(x>=0 for x in g.values())
  E=sum(len(local[v]&selected)-1 for v in R)
  assert E==4*len(selected)+len(X)-m*n
  U={v for v in R if c[v]}
  assert E==5*len(X)-len(U)+sum(g.values())
  # Build actual components by cross incidence, not assumed lattice adjacency.
  inc=defaultdict(list)
  for v in X:
   for w in local[v]&set(R):inc[w].append(v)
  adj={v:set() for v in X}
  for Q in inc.values():
   for a,b in combinations(Q,2):adj[a].add(b);adj[b].add(a)
  seen=set();reps=[];deficit=0
  for root in sorted(X):
   if root in seen:continue
   Q={root};q=[root];seen.add(root)
   for a in q:
    for b in adj[a]-seen:Q.add(b);q.append(b);seen.add(b)
   W=set().union(*(local[v]&set(R) for v in Q))
   diff=len(W)-4*len(Q);deficit+=diff
   if diff<=0:continue
   assert diff==1 and sum(len(adj[v]) for v in Q)==2*(len(Q)-1)
   # Lift actual axial tree to plane. Each edge displacement is unique.
   pos={root:(0,0)}
   for a in q:
    for b in adj[a]:
     e=[(x,y) for x,y in ((-2,0),(2,0),(0,-2),(0,2)) if mod((a[0]+x,a[1]+y,0))==b]
     assert len(e)==1
     z=(pos[a][0]+e[0][0],pos[a][1]+e[0][1])
     if b in pos:assert pos[b]==z
     else:pos[b]=z
   a=min(Q,key=lambda v:(pos[v][1],-pos[v][0]))
   assert all((mod((a[0]+x,a[1]+y,0)) not in X) for x,y in product(range(-2,3),repeat=2) if 0<abs(x)+abs(y)<=2 and (x%2 or y%2 or (x,y) in ((0,-2),(2,0))))
   reps.append(a)
  assert deficit==len(U)-4*len(X)<=len(reps)
  # Exact bipartite augmenting matching with g integer copies.
  N={a:[(v,i) for x,y in S for v in [mod((a[0]+x,a[1]+y,0))] for i in range(g[v])] for a in reps}
  match={}
  def aug(a,used):
   for t in N[a]:
    if t in used:continue
    used.add(t)
    if t not in match or aug(match[t],used):match[t]=a;return True
   return False
  assert all(aug(a,set()) for a in reps)
  assert E>=len(X) and 16*len(selected)>=len(P)
  controls+=1;treecount+=len(reps)
print('PASS independent all four RUP certificates, exact shared-stencil geometry,',controls,'actual torus covers,',treecount,'tree-component assignments; density1/16 reference exact',flush=True)
Path('q641-component-hall-verified.json').write_text(json.dumps(dict(proofs=proof_counts,controls=controls,tree_assignments=treecount,exact='1/16'),separators=(',',':')),encoding='utf-8')
