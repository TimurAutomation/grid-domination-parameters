"""Independent translation-only four-minority proof.
Use literal original Manhattan geometry and exact overlap cost.
Checks physical halo injectivity for every candidate on both near-area families."""
from itertools import product,combinations
from collections import Counter
from pathlib import Path
import json
def norm(C):
 a=min(x for x,y in C);b=min(y for x,y in C)
 return tuple(sorted((x-a,y-b) for x,y in C))
def phys(p):return (p[0]+p[1],p[0]-p[1])
def dist(a,b):return abs(a[0]-b[0])+abs(a[1]-b[1])
def N(p):
 x,y=p;return {(x+1,y),(x-1,y),(x,y+1),(x,y-1)}
def D2(p):
 x,y=p;return {(x+a,y+b) for a,b in product(range(-2,3),repeat=2) if abs(a)+abs(b)==2}
S={((0,0),)}
M=[(a,b) for a,b in product(range(-2,3),repeat=2) if a or b]
for n in range(1,4):S={norm(set(C)|{(x+a,y+b)}) for C in S for x,y in C for a,b in M if (x+a,y+b) not in C}
assert len(S)==2974
out=[]
for d in (2,4):
 ct=Counter();span=0
 for C0 in sorted(S):
  C={phys(x) for x in C0}
  v=Counter(w for p in C for w in D2(p));U=C|{p for p,z in v.items() if z>=2}
  for h in range(16-d,len(U)+1):
   for Q in combinations(sorted(U),h):
    H=set(Q);ct['hole_sets']+=1
    F=set().union(*(N(p) for p in H))
    R=set().union(*(N(p) for p in F))-H
    R2={p for p in F if not N(p)&C}
    constraints=[(1,N(p)-F) for p in R]+[(2,D2(p)-F) for p in R2]
    V=set().union(*(A for b,A in constraints))
    # Every physical majority candidate and all its affected minority receivers,
    # including the original minority centers and holes, are injective modulo m,n.
    W=C|H|F|V|set().union(*(N(p) for p in V))
    w=max(max(x[i] for x in W)-min(x[i] for x in W) for i in (0,1))
    span=max(span,w);assert w<22,(C,H,w)
    if any(len(A)<b for b,A in constraints):ct['missing']+=1;continue
    budget=h-16+d;seen=set()
    def dfs(T):
     ct['nodes']+=1
     if T in seen:return False
     seen.add(T)
     U0=set().union(*(N(p) for p in T)) if T else set()
     excess=4*len(T)-len(U0)
     if excess>budget:return False
     for b,A in constraints:
      if len(A&T)<b:
       # Branch on every candidate of this unmet physical demand.
       return any(dfs(T|{p}) for p in A-T)
     return True
    assert not dfs(frozenset()),('relaxed survivor',C,H)
    ct['excluded']+=1
 print('PASS 4Delta',d,'all fixed shapes',len(S),dict(ct),'max physical span',span,flush=True)
 out.append(dict(four_delta=d,counts=dict(ct),span=span))
Path('four-minority-near-area-verified.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
