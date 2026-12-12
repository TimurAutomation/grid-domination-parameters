"""Necessary physical local completion for exactly four towers of one color.
On even m,n>=22 the four-site component and finite halo lift injectively where needed;
for exclusion the plane variables may be relaxed independently of periodic aliases."""
from itertools import product,combinations
from collections import Counter
from pathlib import Path
import json
K=set(product((-1,0,1),repeat=2))-{(0,0)}
M=set(product(range(-2,3),repeat=2))-{(0,0)}
def norm(C):
 a=min(x for x,y in C);b=min(y for x,y in C)
 return tuple(sorted((x-a,y-b) for x,y in C))
def canon(C):return min(norm({(s*(y if t else x),r*(x if t else y)) for x,y in C}) for s,r,t in product((-1,1),(-1,1),(0,1)))
S={((0,0),)}
for n in range(1,4):S={canon(set(C)|{(x+a,y+b)}) for C in S for x,y in C for a,b in M if (x+a,y+b) not in C}
assert len(S)==430
def squares(p):
 x,y=p;return {(x+a,y+b) for a,b in product((-1,0),repeat=2)}
def corners(p):
 x,y=p;return {(x+a,y+b) for a,b in product((0,1),repeat=2)}
def neigh(p):
 x,y=p;return {(x+a,y+b) for a,b in K}
out=[]
for budget4 in (2,4): # four times Delta
 stats=Counter();survivors=[]
 for C in sorted(S):
  c=set(C);v=Counter((x+a,y+b) for x,y in C for a,b in K)
  U=c|{p for p,n in v.items() if n>=2}
  for h in range(16-budget4,len(U)+1):
   for HH in combinations(sorted(U),h):
    H=set(HH);stats['hole_sets']+=1
    F=set().union(*(squares(p) for p in H));req=set().union(*(corners(p) for p in F))-H
    req2={p for p in F if not corners(p)&c}
    opts=[(1,tuple(sorted(squares(p)-F))) for p in sorted(req)]
    opts += [(2,tuple(sorted(neigh(p)-F))) for p in sorted(req2)]
    if any(len(A)<d for d,A in opts):stats['missing_witness']+=1;continue
    V=sorted(set().union(*(set(A) for d,A in opts)));ix={p:i for i,p in enumerate(V)}
    R=sorted(set().union(*(corners(p) for p in V)));ir={p:i for i,p in enumerate(R)}
    footprint=[sum(1<<ir[q] for q in corners(p)) for p in V]
    clauses=[(d,sum(1<<ix[p] for p in A)) for d,A in opts]
    seen=set();bound=h-16+budget4
    def dfs(sel,covered,cost):
     stats['nodes']+=1
     if sel in seen:return None
     seen.add(sel)
     if cost>bound:return None
     pending=[]
     for d,A in clauses:
      r=d-(sel&A).bit_count()
      if r<=0:continue
      B=[i for i in range(len(V)) if (A&~sel)>>i&1 and cost+(covered&footprint[i]).bit_count()<=bound]
      if len(B)<r:return None
      pending.append((len(B)-r,len(B),B))
     if not pending:return sel
     for i in min(pending)[2]:
      z=dfs(sel|1<<i,covered|footprint[i],cost+(covered&footprint[i]).bit_count())
      if z is not None:return z
     return None
    ans=dfs(0,0,0)
    if ans is None:stats['excluded']+=1
    else:
     P=[V[i] for i in range(len(V)) if ans>>i&1]
     assert all(len(set(A)&set(P))>=d for d,A in opts)
     stats['surviving']+=1;survivors.append(dict(C=C,H=HH,P=P,budget=bound))
 out.append(dict(delta=str(budget4/4),stats=dict(stats),survivors=survivors))
 print('4Delta',budget4,dict(stats),'examples',survivors[:1],flush=True)
Path('four-minority-near-area.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
