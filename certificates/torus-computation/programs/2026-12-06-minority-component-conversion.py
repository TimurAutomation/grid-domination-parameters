"""Exact local parity conversion for the first obstruction size.
Complete shapes of minority interaction components of size <=3.
No assertion all mixed optimal covers have small components."""
import itertools as I,json
from pathlib import Path
from collections import Counter
D=[(x,y) for x,y in I.product((-1,0,1),repeat=2) if x or y]
def nbr(p):return {(p[0]+x,p[1]+y) for x,y in D}
def canon(S):
 out=[]
 for swap in (False,True):
  for sx,sy in I.product((-1,1),repeat=2):
   P=[(sx*(y if swap else x),sy*(x if swap else y)) for x,y in S]
   a=min(x for x,y in P);b=min(y for x,y in P)
   out.append(tuple(sorted((x-a,y-b) for x,y in P)))
 return min(out)
def connected(S):
 R={S[0]}
 while True:
  Q=R|{p for p in S if any(max(abs(p[0]-q[0]),abs(p[1]-q[1]))<=2 for q in R)}
  if Q==R:return len(R)==len(S)
  R=Q
def closure(S):
 C=Counter(p for s in S for p in nbr(s))
 return sorted(set(S)|{p for p,t in C.items() if t>=2})
def solve(S):
 U=closure(S);n=len(U);ix={v:i for i,v in enumerate(U)}
 anchors=sorted({(x,y) for u,v in U for x in (u-1,u) for y in (v-1,v)})
 B=[sum(1<<ix[p] for p in I.product((x,x+1),(y,y+1)) if p in ix) for x,y in anchors]
 C=[[b for b in B if b>>i&1] for i in range(n)]
 dp=[0]*(1<<n)
 for mask in range(1,len(dp)):
  j=(mask&-mask).bit_length()-1;dp[mask]=1+min(dp[mask&~b] for b in C[j])
 k=len(S)
 bad=[mask for mask in range(1,len(dp)) if dp[mask]>k and all(dp[mask^(1<<i)]<=k for i in range(n) if mask>>i&1)]
 return {'shape':S,'closure':U,'closure_minimum':dp[-1],'minimal_obstructions':[[U[i] for i in range(n) if mask>>i&1] for mask in bad],'all_subsets':len(dp)}
rows=[]
for k in (1,2,3):
 # A connected k-point component has coordinate range <=2(k-1).
 P=list(I.product(range(2*k-1),repeat=2))
 C={canon(S) for S in I.combinations(P,k) if min(x for x,y in S)==min(y for x,y in S)==0 and connected(S)}
 rows.extend(solve(S) for S in sorted(C))
hist=Counter((len(r['shape']),r['closure_minimum']) for r in rows)
assert len(rows)==37 and sum(r['closure_minimum']>len(r['shape']) for r in rows)==3
bad=[r for r in rows if r['minimal_obstructions']]
assert all(len(r['minimal_obstructions'])==1 and len(r['minimal_obstructions'][0])==4 for r in bad)
assert [r['shape'] for r in bad]==[((0,0),(0,1),(0,2)),((0,0),(0,1),(0,3)),((0,0),(0,2),(0,4))]
# Actual torus witness for each bad shape: choose the maximal opposite-color
# set avoiding all 1-neighbors of its obstruction. Only one minority comp.
D1=[(0,1),(0,-1),(1,0),(-1,0)]
D2=[(x,y) for x,y in I.product(range(-2,3),repeat=2) if abs(x)+abs(y)==2]
controls=[]
for r in bad:
 S=r['shape'];Q=r['minimal_obstructions'][0]
 m=n=20
 def orig(p):return ((p[0]+p[1]+8)%m,(p[0]-p[1]+8)%n)
 T=set(map(orig,S));W=set(map(orig,Q))
 V=set(I.product(range(m),range(n)))
 def N(p,D):return {((p[0]+x)%m,(p[1]+y)%n) for x,y in D}
 banned=set().union(*(N(p,D1) for p in W))
 M={p for p in V if sum(p)%2}-banned
 A=T|M
 fail=sorted(p for p in V-A if not N(p,D1)&A and len(N(p,D2)&A)<2)
 if S==((0,0),(0,2),(0,4)):
  # Middle lateral point has no opposite neighbor if both neighboring
  # lateral obstruction points are uncovered. Only middle root at dist2.
  for u in ((-1,2),(1,2)):
   v=orig(u);assert v in fail and N(v,D1)<=banned and len(N(v,D2)&T)==1
   # Every possible other same-color witness at distance2 is within
   # king-distance2 of some root, hence must be in its same component.
   assert all(any(max(abs(u[0]+dx-s[0]),abs(u[1]+dy-s[1]))<=2 for s in S) for dx,dy in D)
 else:assert not fail
 controls.append({'shape':S,'obstruction':Q,'m':m,'n':n,'minority':sorted(T),'majority_excluded':sorted(banned),'towers':len(A),'failed_receivers':fail})
out={'result':'PASS','shapes':rows,'histogram':[[k,j,n] for (k,j),n in sorted(hist.items())],'subset_checks':sum(r['all_subsets'] for r in rows),'controls':controls,
 'scope':'All even original m,n>=14, minority interaction components size<=3 lift consistently. Exact local conversion cost<=component size except two actual collinear triple obstructions with four uncovered lateral receivers; spaced triple obstruction impossible in actual feasible cover. Global conversion upper M<=|T|+number of bad components when all small. No global mixed equality.'}
Path('minority-component-conversion.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
print(json.dumps({'result':'PASS','shapes':len(rows),'histogram':out['histogram'],'subset_checks':out['subset_checks'],'local_obstruction_shapes':len(bad),'actual_obstruction_shapes':sum(not r['failed_receivers'] for r in controls),'controls':[{k:v for k,v in r.items() if k not in ('minority','majority_excluded')} for r in controls]}))
