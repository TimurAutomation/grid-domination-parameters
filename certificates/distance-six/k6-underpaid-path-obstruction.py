"""K6: remove unbounded G2 from the actual sharp residual when possible.
An underpaid short block P has raw s(P)<2|P|/3, hence exact monotone
resource bound for every selected path. Shortest path to distance>=5 is
induced; no arbitrary component-size bound. On every path impose all
mandatory same-G5 receiver clauses whose witnesses cannot escape P+box6.
"""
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
def check(P,contacts):
 B=add(P,box(1))-P
 if contacts is not None:B|=add(P,box(2))-add(P,box(1))-contacts
 region=add(P,box(6));Z=sorted(region-B-P);ix={z:i for i,z in enumerate(Z)}
 U=sorted(add(P,F));n=len(P);a=[sum(u in fp(v) for v in P) for u in U];cnt=[0]*len(U)
 raw=int(Q*(alpha*n-len(U)));limit=int(Q*R(2*n,3))
 om=[tuple(j for j,u in enumerate(U) if u in fp(z)) for z in Z]
 dist=[min(d(z,v) for v in P) for z in Z]
 nb=[sum(1<<j for j,y in enumerate(Z) if i!=j and d(z,y)<=2) for i,z in enumerate(Z)]
 first=sum(1<<i for i,x in enumerate(dist) if x==2)
 far=sum(1<<i for i,x in enumerate(dist) if x>=5)
 # Shortest-path internal nodes at distance3 or4, path stops on first far.
 later=sum(1<<i for i,x in enumerate(dist) if x>=3)
 def inc(i):return sum(Q*a[k]//((a[k]+cnt[k])*(a[k]+cnt[k]+1)) for k in om[i])
 def setcnt(i,sign):
  for k in om[i]:cnt[k]+=sign
 stat=Counter();seen=set();term=set()
 def holes(J,cost,path):
  stat['endpaths']+=1
  if J in term:return None
  term.add(J)
  K=P|frozenset(Z[i] for i in ids(J))
  H=add(K,box(2))-add(K,F)
  clauses=set()
  for p in H:
   options=fp(p)-B
   # Any actual witness belongs to same C (distance<=5 from K).
   # Outside region can be left free; it cannot change the cost on P.
   if options-region:continue
   c=sum(1<<ix[v] for v in options if v in ix)
   assert not c&J
   if not c:stat['no_clause']+=1;return None
   clauses.add(c)
  kept=[]
  for c in sorted(clauses,key=lambda x:(x.bit_count(),x)):
   if not any(t&c==t for t in kept):kept.append(c)
  local=set()
  def dfs(rem,cost,J0):
   stat['hole_nodes']+=1
   if cost>=limit or J0 in local:return None
   local.add(J0)
   if not rem:return J0,cost
   def opts(c):return [(inc(i),i) for i in ids(c) if cost+inc(i)<limit]
   for e,i in sorted(min((opts(c) for c in rem),key=len)):
    b=1<<i;setcnt(i,1)
    t=dfs(tuple(c for c in rem if not c&b),cost+e,J0|b)
    setcnt(i,-1)
    if t is not None:return t
   return None
  x=dfs(tuple(kept),cost,J)
  if x:
   M,c=x;X=frozenset(Z[i] for i in ids(M))
   b=Counter(u for v in X for u in fp(v));s=alpha*n-len(U)+sum(R(b[u],a[i]+b[u]) for i,u in enumerate(U))
   assert s==R(c,Q)<R(2*n,3)
   return dict(path=[Z[i] for i in path],selected=sorted(X),raw=str(s))
  return None
 def walk(path,J,forbidden,cost):
  stat['path_nodes']+=1
  if cost>=limit:return None
  last=path[-1];key=(J,last)
  if key in seen:return None
  seen.add(key)
  if far>>last&1:return holes(J,cost,path)
  # Exclude contacts to earlier nonconsecutive vertices, and second contact to P.
  cand=nb[last]&later&~(J|forbidden)
  for e,i in sorted((inc(i),i) for i in ids(cand)):
   if cost+e>=limit:continue
   setcnt(i,1);ans=walk(path+(i,),J|1<<i,forbidden|nb[last],cost+e);setcnt(i,-1)
   if ans is not None:return ans
  return None
 ans=None
 for e,i in sorted((inc(i),i) for i in ids(first)):
  if raw+e>=limit:continue
  setcnt(i,1);ans=walk((i,),1<<i,0,raw+e);setcnt(i,-1)
  if ans:break
 return dict(P=sorted(P),kind='star' if contacts is None else 'pair',contacts=None if contacts is None else sorted(contacts),result='bounded_G2_if_underpaid' if ans is None else 'relaxed_far_path',stats=dict(stat),witness=ans)
out=[]
for p,cc in [(frozenset(map(tuple,r['P'])),None) for r in S['residuals']]+sorted(groups.items(),key=lambda x:sorted(x[0])):
 r=check(p,cc);out.append(r);print(r,flush=True)
d=dict(status='PASS',scope='complete induced shortest paths to original distance>=5; if no path, every actual underpaid block belongs to whole G2 within P+box4; relaxed far path not actual cover',rows=out,summary=dict(Counter(r['result'] for r in out)))
Path('k6-underpaid-path-obstruction-recomputed.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
print(d['summary'],flush=True)
