"""First unresolved connected five-center mixed component.
Complete signed moment exclusion at E1=0 and exact physical local
overlap completion for positive E1, with no arbitrary q cutoff.
Independent mode uses fixed shapes and literal Manhattan geometry."""
from itertools import product,combinations
from collections import Counter
from pathlib import Path
import json,sys
ind='--independent' in sys.argv
K=set(product((-1,0,1),repeat=2))-{(0,0)}
M=set(product(range(-2,3),repeat=2))-{(0,0)}
def norm(C):
 a=min(x for x,y in C);b=min(y for x,y in C)
 return tuple(sorted((x-a,y-b) for x,y in C))
def canon(C):
 if ind:return norm(C)
 return min(norm({(s*(y if t else x),r*(x if t else y)) for x,y in C}) for s,r,t in product((-1,1),(-1,1),(0,1)))
S={((0,0),)}
for n in range(1,5):S={canon(set(C)|{(x+a,y+b)}) for C in S for x,y in C for a,b in M if (x+a,y+b) not in C}
if ind:assert len(S)==51870
def phys(p):return (p[0]+p[1]+1,p[0]-p[1])
def N(p):
 x,y=p;return {(x+1,y),(x-1,y),(x,y+1),(x,y-1)}
def D2(p):
 x,y=p;return {(x+a,y+b) for a,b in product(range(-2,3),repeat=2) if abs(a)+abs(b)==2}
def sq(p):
 x,y=p;return {(x+a,y+b) for a,b in product((-1,0),repeat=2)}
def co(p):
 x,y=p;return {(x+a,y+b) for a,b in product((0,1),repeat=2)}
def neigh(p):
 x,y=p;return {(x+a,y+b) for a,b in K}
out=[]
for d in (2,4):
 ct=Counter();span=0;maxmoment=0;survivors=[]
 for C0 in sorted(S):
  if ind:
   C={phys(p) for p in C0}
   W=Counter(v for p in C for v in D2(p))
  else:
   C=set(C0)
   W=Counter(v for p in C for v in neigh(p))
  U=C|{p for p,v in W.items() if v>=2}
  ct['potential'+str(len(U))]+=1
  for h in range(20-d,len(U)+1):
   for Q in combinations(sorted(U),h):
    H=set(Q);ct['hole_sets']+=1;budget=h-20+d
    if budget==0:
     HP=H if ind else {phys(p) for p in H}
     signs={p:1-2*(p[0]&1) for p in HP}
     if sum(signs.values()):ct['unbalanced']+=1;continue
     mm=max(abs(sum(s*p[i] for p,s in signs.items())) for i in (0,1))
     maxmoment=max(maxmoment,mm);ct['balanced']+=1
     assert mm<(15 if d==2 else 28)
     continue
    if ind:
     F=set().union(*(N(p) for p in H))
     R=set().union(*(N(p) for p in F))-H
     R2={p for p in F if not N(p)&C}
     opts=[(1,N(p)-F) for p in R]+[(2,D2(p)-F) for p in R2]
     foot=N
     W0=C|H|F|set().union(*(A for b,A in opts));W0|=set().union(*(N(p) for p in W0 if p not in C and p not in H))
    else:
     F=set().union(*(sq(p) for p in H))
     R=set().union(*(co(p) for p in F))-H
     R2={p for p in F if not co(p)&C}
     opts=[(1,sq(p)-F) for p in R]+[(2,neigh(p)-F) for p in R2]
     foot=co
     W0={phys(p) for p in C|H|R}|{(x+y+2,x-y) for x,y in F|set().union(*(A for b,A in opts))}
     W0|=set().union(*(N(p) for p in W0))
    w=max(max(x[i] for x in W0)-min(x[i] for x in W0) for i in (0,1));span=max(span,w)
    if w>=22:
     # Conservative: no local overcount inference when physical halo may wrap.
     ct['span_open']+=1;survivors.append(dict(C=sorted(C),H=sorted(H),budget=budget,reason='span'));continue
    if any(len(A)<b for b,A in opts):ct['missing']+=1;continue
    V=sorted(set().union(*(A for b,A in opts)));ix={p:i for i,p in enumerate(V)}
    R=sorted(set().union(*(foot(p) for p in V)));ir={p:i for i,p in enumerate(R)}
    fp=[sum(1<<ir[q] for q in foot(p)) for p in V]
    clauses=[(b,sum(1<<ix[p] for p in A)) for b,A in opts]
    seen=set()
    def dfs(sel,covered,cost):
     ct['nodes']+=1
     if sel in seen:return None
     seen.add(sel)
     if cost>budget:return None
     pending=[]
     for d,A in clauses:
      r=d-(sel&A).bit_count()
      if r<=0:continue
      B=[i for i in range(len(V)) if (A&~sel)>>i&1 and cost+(covered&fp[i]).bit_count()<=budget]
      if len(B)<r:return None
      pending.append((len(B)-r,len(B),B))
     if not pending:return sel
     for i in (pending[0] if ind else min(pending))[2]:
      z=dfs(sel|1<<i,covered|fp[i],cost+(covered&fp[i]).bit_count())
      if z is not None:return z
     return None
    ans=dfs(0,0,0)
    if ans is None:ct['excluded']+=1
    else:
     P=[V[i] for i in range(len(V)) if ans>>i&1]
     assert all(len(set(A)&set(P))>=b for b,A in opts)
     ct['surviving']+=1;survivors.append(dict(C=sorted(C),H=sorted(H),budget=budget,P=P,reason='relaxed'))
 print('4Delta',d,'shapes',len(S),'counts',dict(ct),'moment max',maxmoment,'halo span',span,'survivors',len(survivors),flush=True)
 out.append(dict(delta4=d,shapes=len(S),counts=dict(ct),moment_max=maxmoment,span=span,survivors=survivors))
Path('five-minority-moment-completion.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
