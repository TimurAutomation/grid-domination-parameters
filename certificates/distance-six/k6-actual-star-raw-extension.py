"""Exact maximal exterior extension of residual short blocks. No arbitrary deadline."""
from pathlib import Path
from fractions import Fraction as R
from collections import Counter,defaultdict
from itertools import product
from math import lcm
import hashlib,json
def load(n,h):
 b=Path(n).read_bytes();assert hashlib.sha256(b).hexdigest()==h,n;return json.loads(b)
S=load('k6-short-star-triangle.json','5faa715c0e02bc87e5dddcad391f484240e8ebb0ba541769b1d74439f30e628a')
P0=load('weak-pair-data.json','2d4b42491a4b1895538684413d16fe0c7fa94ef61b1f2911aed763be0ce5f48a')
F=frozenset((x,y) for x,y in product(range(-3,4),repeat=2) if max(abs(x),abs(y)) in (0,3))
def add(A,B):return frozenset((x+u,y+v) for x,y in A for u,v in B)
def box(r):return frozenset(product(range(-r,r+1),repeat=2))
def fp(z):return add({z},F)
def d(z,w):return max(abs(z[0]-w[0]),abs(z[1]-w[1]))
Q=lcm(*range(1,26));alpha=R(101,5)
def ids(x):
 while x:
  t=x&-x;x-=t;yield t.bit_length()-1
groups=defaultdict(set)
for row in P0['rows']:
 if not row['paid']:groups[frozenset(map(tuple,row['P']))].add(tuple(row['z']))
assert len(groups)==8 and sum(map(len,groups.values()))==44 and len(S['residuals'])==11
def check(P,z,contacts):
 known=P|({z} if z is not None else set())
 B=add(P,box(1))-P
 if z is not None:B|=add(P,box(2))-add(P,box(1))-contacts
 assert not B&known
 region=add(P,box(6))|B;U=sorted(add(P,F));n=len(P)
 a=[sum(u in fp(v) for v in P) for u in U]
 cnt=[sum(u in fp(v) for v in known-P) for u in U]
 sig=alpha*n-len(U);base=int(Q*sig)+sum(Q*b//(aa+b) for aa,b in zip(a,cnt))
 if base>=0:return dict(P=sorted(P),z=z,result='nonnegative_from_known',nodes=0)
 Z=sorted(region-B-known);zi={p:i for i,p in enumerate(Z)}
 H=sorted(u for u in add(region,F) if fp(u)<=region and not fp(u)&known)
 clauses={sum(1<<zi[v] for v in fp(u) if v in zi) for u in H}
 if 0 in clauses:return dict(P=sorted(P),z=z,result='no_completion',nodes=0)
 if not known-P:clauses.add(sum(1<<i for i,v in enumerate(Z) if min(d(v,p) for p in P)<=5))
 kept=[]
 for c in sorted(clauses,key=lambda x:(x.bit_count(),x)):
  if not any(t&c==t for t in kept):kept.append(c)
 om=[tuple(i for i,u in enumerate(U) if u in fp(v)) for v in Z]
 def inc(i):return sum(Q*a[k]//((a[k]+cnt[k])*(a[k]+cnt[k]+1)) for k in om[i])
 nodes=0;seen=set()
 def dfs(rem,cost,J):
  nonlocal nodes
  nodes+=1
  if cost>=0 or J in seen:return None
  seen.add(J)
  if not rem:return J,cost
  def opts(c):return [(inc(i),i) for i in ids(c) if cost+inc(i)<0]
  for e,i in sorted(min((opts(c) for c in rem),key=len)):
   b=1<<i
   for k in om[i]:cnt[k]+=1
   t=dfs(tuple(c for c in rem if not c&b),cost+e,J|b)
   for k in om[i]:cnt[k]-=1
   if t is not None:return t
  return None
 ans=dfs(tuple(kept),base,0)
 row=dict(P=sorted(P),z=z,nodes=nodes,clauses=len(kept),result='no_negative_all_overlap_completion' if ans is None else 'actual_negative')
 if ans is not None:
  J,cost=ans;X=frozenset(Z[i] for i in ids(J));D=region-known-X
  assert not any(fp(u)<=D for u in add(D,F))
  assert not B& (known|X)
  b=Counter(u for v in (known|X)-P for u in fp(v))
  raw=sig+sum(R(b[u],a[i]+b[u]) for i,u in enumerate(U))
  assert raw==R(cost,Q)<0
  lo=min(min(v) for v in region)-6;hi=max(max(v) for v in region)+6
  allowed={(x,y) for x,y in product(range(lo,hi+1),repeat=2) if (x,y) not in D}
  reached=set(P);stack=list(P)
  while stack:
   v=stack.pop()
   for w in add({v},box(5))&allowed-reached:reached.add(w);stack.append(w)
  # A finite component of <=5 cannot serve as big C. This search only seeks
  # actual negative examples; if such a completion occurs retain it separately.
  actual_b=Counter(u for v in ((known|X)&reached)-P for u in fp(v))
  actual=sig+sum(R(actual_b[u],a[i]+actual_b[u]) for i,u in enumerate(U))
  assert actual<=raw<0
  if len(reached)<=5:row['result']='negative_small_component_only'
  row.update(added=sorted(X),forbidden=sorted(D),raw_upper=str(raw),actual_raw=str(actual),selected_component_sample=len(reached),literal_receivers=len(add(D,F)))
 return row
out=[]
for r in S['residuals']:
 p=frozenset(map(tuple,r['P']));v=check(p,None,set());out.append(v);print('star',p,v['result'],v.get('actual_raw'),v['nodes'],flush=True)
for p,cc in sorted(groups.items(),key=lambda x:sorted(x[0])):
 for z in sorted(cc):
  v=check(p,z,cc);out.append(v);print('pair',p,z,v['result'],v.get('actual_raw'),v['nodes'],flush=True)
res=dict(status='PASS',scope='actual cofinite original covers for negative independent raw block; not global density counterexample, nonnegative search results only all-overlap maximal-completion model',cases=len(out),summary=dict(Counter(r['result'] for r in out)),rows=out)
Path('k6-actual-star-raw-extension-recomputed.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
print(res['summary'],flush=True)
