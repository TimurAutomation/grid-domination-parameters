"""Necessary physical opposite-color ring around bad triples.
Complete inclusion-minimal monotone boundary patterns; exact local swap
with all formerly covered opposite-color tile footprints retained."""
import itertools as I,json,math
from pathlib import Path
from functools import lru_cache
from collections import Counter
def ds(p,q):return max(abs(p[0]-q[0]),abs(p[1]-q[1]))
def cov(a):return set(I.product((a[0],a[0]+1),(a[1],a[1]+1)))
def centers(Q):return {(x,y) for u,v in Q for x in (u-1,u) for y in (v-1,v)}
def nbr(Q):return {p for x,y in Q for p in I.product(range(x-1,x+2),range(y-1,y+2))}
def connected(S):
 R={next(iter(S))}
 while True:
  Q=R|{p for p in S if any(ds(p,q)<=2 for q in R)}
  if Q==R:return len(Q)==len(S)
  R=Q
rows=[]
for C in [{(0,0),(0,1),(0,2)},{(0,0),(0,1),(0,3)}]:
 R=nbr(C);U=C|{p for p in R if sum(ds(p,q)==1 for q in C)>=2}
 Q={(-1,0),(1,0),(-1,2),(1,2)}
 B=centers(Q);H={b for b in B if not cov(b)&C}
 V2=nbr(R)
 # No other selected S can lie within sup distance2 of C.
 assert all(cov(h)<=V2 for h in H)
 assert all(nbr({p})<=V2 for p in R)
 W=centers(R)|nbr(H);A=sorted(W-B);ix={p:i for i,p in enumerate(A)}
 # All required same-color receiver p in R-U needs one P neighbor.
 # All forbidden P receiver h with no C neighbor needs 2 same-color P witnesses.
 req=sorted(set([(sum(1<<ix[a] for a in A if p in cov(a)),1) for p in R-U]+[(sum(1<<ix[a] for a in A if ds(a,h)==1),2) for h in H]))
 assert all(m.bit_count()>=k for m,k in req)
 visited=set();minimal=set()
 def dfs(s):
  if s in visited:return
  visited.add(s)
  bad=[(m&~s,k-(m&s).bit_count()) for m,k in req if (m&s).bit_count()<k]
  if not bad:
   if all(any((m&s).bit_count()==k and m>>i&1 for m,k in req) for i in range(len(A)) if s>>i&1):minimal.add(s)
   return
  m,k=min(bad,key=lambda p:math.comb(p[0].bit_count(),p[1]))
  bits=[1<<i for i in range(len(A)) if m>>i&1]
  for v in I.combinations(bits,k):dfs(s|sum(v))
 dfs(0)
 # All supersets of minimal ring patterns satisfy necessary constraints.
 # Can remove a minimal P pattern and replace it by new P squares that
 # cover its ENTIRE footprint plus R; preserve every previously P-covered
 # point even when other components are later converted.
 V=sorted(set().union(*(cov(w) for w in W)));idx={p:i for i,p in enumerate(V)}
 def mask(S):return sum(1<<idx[p] for p in S)
 M={a:mask(cov(a)) for a in W}
 opts=[[m for m in M.values() if m>>i&1] for i in range(len(V))]
 @lru_cache(None)
 def f(s):
  if not s:return 0
  i=(s&-s).bit_length()-1
  return 1+min(f(s&~m) for m in opts[i])
 patterns=[];hist=Counter()
 for s in sorted(minimal):
  P={a for i,a in enumerate(A) if s>>i&1}
  assert len(P)>=8 and connected(P)
  # Count exact original 4x4 window multiplicities of pairs present in
  # the selected C and mandatory P subpattern; monotone lower for actual.
  T={(u+v,u-v) for u,v in C}|{(u+v+1,u-v) for u,v in P}
  pair=sum((4-abs(x-a))*(4-abs(y-b)) for (x,y),(a,b) in I.combinations(T,2) if 1<=abs(x-a)+abs(y-b)<=3)
  t=mask(R|set().union(*(cov(a) for a in P)))
  cost=f(t);delta=cost-len(P)
  hist[delta]+=1
  patterns.append({'sites':sorted(P),'conversion_increment':delta,'pair_window_charge':pair})
 rows.append({'shape':sorted(C),'forbidden_centers':sorted(B),'required_P_receivers':sorted(H),'required_S_receivers':sorted(R-U),'patch':sorted(W),'allowed_sites':A,'constraints':len(req),'search_states':len(visited),'minimum_patterns':patterns,'min_ring_size':min(len(p['sites']) for p in patterns),'min_pair_window_charge':min(p['pair_window_charge'] for p in patterns),'conversion_histogram':sorted(hist.items()),'cover_dp_states':f.cache_info().currsize})
assert [len(r['minimum_patterns']) for r in rows]==[81,135]
assert [r['min_ring_size'] for r in rows]==[8,8]
assert [r['min_pair_window_charge'] for r in rows]==[56,55]
assert [r['conversion_histogram'] for r in rows]==[[(4,81)],[(3,48),(4,87)]]
out={'result':'PASS','rows':rows,'scope':'For an actual bad triple component on even m,n>=14, every opposite-color pattern contains a connected >=8-site forced ring. All216 inclusion-minimal necessary patterns classified; typeB 48 sufficient no-extra-cost patch patterns preserving every prior opposite-color neighbor coverage, typeA minimal patterns cost4 in this conservative patch model. Not a complete unrestricted conversion obstruction or actual optimum.'}
Path('bad-triple-forced-ring.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
print(json.dumps({'result':'PASS','rows':[{k:v for k,v in r.items() if k not in ('minimum_patterns','patch','allowed_sites','forbidden_centers','required_P_receivers','required_S_receivers')}|{'minimum_patterns':len(r['minimum_patterns'])} for r in rows]}))
