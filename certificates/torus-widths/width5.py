"""Exact all-length C5 x Cn disjunctive domination certificate.
Pure integer arithmetic; no solver, floating-point, or n-dependent search.
Run direct (geometric weights) or formula (independent closed-form weights).
"""
import itertools,collections,heapq,json,sys
from collections import deque
mode=sys.argv[1] if len(sys.argv)>1 else 'direct'
assert mode in ('direct','formula')
Q=list(itertools.product(range(6),repeat=4));ix={s:i for i,s in enumerate(Q)};n=len(Q)
E=[(ix[s[:4]],ix[s[1:]],3*s[2]-2) for s in itertools.product(range(6),repeat=5) if s[0]+4*s[1]+8*s[2]+4*s[3]+s[4]>=10]
A=[[] for _ in Q]
for u,v,c in E:A[u].append((v,c))
# Feasible integer potential. The check, not the relaxation algorithm, proves it.
P=[0]*n
if mode=='direct':
 q=deque(range(n));inq=[True]*n;updates=0
 while q:
  u=q.popleft();inq[u]=False
  for v,c in A[u]:
   if P[v]>P[u]+c:
    P[v]=P[u]+c;updates+=1;assert updates<1000000
    if not inq[v]:q.append(v);inq[v]=True
else:
 for _ in range(n):
  old=P.copy()
  for u,v,c in reversed(E):P[v]=min(P[v],P[u]+c)
  if P==old:break
F=[(u,v,c+P[u]-P[v]) for u,v,c in E]
assert all(c>=0 for u,v,c in F)
F=[(u,v,c) for u,v,c in F if c<=3];A=[[] for _ in Q]
for u,v,c in F:A[u].append((v,c))
def reach(u):
 d={u:0};q=[(0,u)]
 while q:
  x,v=heapq.heappop(q)
  if d[v]!=x:continue
  for z,c in A[v]:
   t=x+c
   if t<=3 and t<d.get(z,4):d[z]=t;heapq.heappush(q,(t,z))
 return d
D=[reach(v) for v in range(n)]
# Every closed walk of cost<=3 must have a return path for each edge.
F=[(*Q[u],Q[v][-1],c) for u,v,c in F if c+D[v].get(u,4)<=3]
assert len(F)==65
bit=lambda a,j:(a>>(j%5))&1
G=[];vertices={};rev=[]
def idx(s):
 if s not in vertices:vertices[s]=len(G);rev.append(s);G.append([])
 return vertices[s]
groups=[[a for a in range(32) if a.bit_count()==k] for k in range(6)]
# For n>=5 all five nearby columns are distinct, including n=5.
W=[[[sum(min(2,3-dist)*bit(M,k) for k in range(5) if (dist:=min((k-j)%5,(j-k)%5)+abs(z))<=2) for j in range(5)] for M in range(32)] for z in range(-2,3)]
if mode=='formula':
 inner=[[2*(bit(a,j)+bit(a,j+1)+bit(a,j-1))+bit(a,j+2)+bit(a,j-2) for j in range(5)] for a in range(32)]
 side=[[2*bit(a,j)+bit(a,j+1)+bit(a,j-1) for j in range(5)] for a in range(32)]
 simple=[[bit(a,j) for j in range(5)] for a in range(32)]
 W2=[simple,side,inner,side,simple]
 assert W==W2
 W=W2
for a,b,c,d,e,w in F:
 for aa,bb,cc,dd in itertools.product(groups[a],groups[b],groups[c],groups[d]):
  rec=[W[0][aa][j]+W[1][bb][j]+W[2][cc][j]+W[3][dd][j] for j in range(5)]
  for ee in groups[e]:
   if all(rec[j]+W[4][ee][j]>=2 for j in range(5)):
    G[idx((aa,bb,cc,dd))].append((idx((bb,cc,dd,ee)),w))
N=len(G)
assert N==4960 and sum(map(len,G))==18380
Z=[[v for v,c in a if c==0] for a in G];R=[[] for _ in G]
for u,a in enumerate(Z):
 for v in a:R[v].append(u)
# Exact SCCs of zero-cost transitions (iterative Kosaraju).
seen=set();order=[]
for root in range(N):
 if root in seen:continue
 seen.add(root);s=[(root,0)]
 while s:
  u,i=s[-1]
  if i==len(Z[u]):order.append(u);s.pop();continue
  v=Z[u][i];s[-1]=(u,i+1)
  if v not in seen:seen.add(v);s.append((v,0))
comps=[];labels={}
for root in reversed(order):
 if root in labels:continue
 l=len(comps);a=[];s=[root];labels[root]=l
 while s:
  u=s.pop();a.append(u)
  for v in R[u]:
   if v not in labels:labels[v]=l;s.append(v)
 comps.append(a)
cyclic=[a for a in comps if len(a)>1 or a[0] in Z[a[0]]];assert sorted(map(len,cyclic))==[15]*4
crit={v for a in cyclic for v in a};assert all(sum(labels[u]==labels[v] for v in Z[u])==1 for u in crit)
# Longest tight path outside zero cycles.
ind=[sum(u not in crit for u in R[v]) for v in range(N)];L=[0]*N;q=deque(u for u in range(N) if u not in crit and ind[u]==0);count=0
while q:
 u=q.popleft();count+=1
 for v in Z[u]:
  if v in crit:continue
  ind[v]-=1;L[v]=max(L[v],L[u]+1)
  if ind[v]==0:q.append(v)
assert count==N-len(crit);maxL=max(L);assert maxL==5
rot=lambda a,k:((a<<k)|(a>>(5-k)))&31
flip=lambda a:sum(bit(a,j)<<((-j)%5) for j in range(5))
def canon(s):return min(tuple(rot(a,k) for a in v) for v in (s,tuple(flip(a) for a in s)) for k in range(5))
# Exact symmetry closure check: each actual edge transforms to another equal-cost edge.
edge_sets=[set(a) for a in G]
for u,a in enumerate(G):
 for f in (lambda x:rot(x,1),flip):
  uu=vertices[tuple(map(f,rev[u]))]
  assert all((vertices[tuple(map(f,rev[v]))],c) in edge_sets[uu] for v,c in a)
C={canon(rev[u]) for u in crit};assert len(C)==6
best=[0]+[4]*14;reachable=[]
for s in sorted(C):
 u=vertices[s];q=deque([(u,0,0)]);seen={(u,0,0)};rows=[]
 while q:
  v,r,b=q.popleft()
  if v==u:best[r]=min(best[r],b);rows.append((r,b))
  for w,c in G[v]:
   t=(w,(r+1)%15,b+c)
   if b+c<=3 and t not in seen:seen.add(t);q.append(t)
 reachable.append((s,len(seen),sorted(rows)))
# Noncritical positive-cost cycles: at most 3 positive edges, each followed
# by at most 5 zero edges. Rotate to start with a positive edge.
S={canon(rev[u]) for u in range(N) if u not in crit and any(c>0 and v not in crit for v,c in G[u])}
small=set();states_count=0
for s in sorted(S):
 u=vertices[s];A={(v,c) for v,c in G[u] if c>0 and v not in crit}
 for ell in range(1,3*(maxL+1)+1):
  states_count+=len(A)
  for v,b in A:
   if v==u and ell>=5:small.add((ell,b))
  if not A:break
  A={(v,b+c) for w,b in A for v,c in G[w] if v not in crit and b+c<=3}
expected=[0,4,2,3,4,2,3,1,2,3,1,2,3,4,2]
assert best==expected and all(b>=expected[ell%15] for ell,b in small)
# Explicit witnesses for first n>=5 in each residue class.
W=[[0,1,2,0,8,16,0,2,4,0,16,1,0,4,8],[2,0,8,16,0,2,4,0,16,1,0,20,0,10,0,1],[2,0,8,16,0,2,4,16,0,2,8,0,1,4,8,0,1],[2,0,8,16,0,2,4,0,16,1,0,12,0,1,0,10,0,1],[2,0,8,16,0,2,4,0,16,1,0,4,8,0,3,0,10,0,1],[4,0,9,0,1],[4,0,16,10,0,1],[4,0,16,2,8,0,1],[2,0,8,16,0,10,0,1],[2,0,8,16,2,0,10,0,1],[2,0,8,16,0,2,4,8,0,1],[4,0,16,2,0,8,1,0,10,0,1],[2,0,8,16,0,2,4,1,0,10,0,1],[2,0,8,16,0,2,4,0,17,0,10,0,1],[2,0,8,16,0,2,4,0,16,1,0,12,0,1]]
def states(word):return [tuple(word[(j+i)%len(word)] for i in range(4)) for j in range(len(word))]
def check(word):
 n=len(word)
 return all(sum(min(2,3-d)*bit(word[v],u) for u,v in itertools.product(range(5),range(n)) if (d:=min((u-x)%5,(x-u)%5)+min((v-y)%n,(y-v)%n))<=2)>=2 for x,y in itertools.product(range(5),range(n)))
critical={}
for u in crit:
 cycle=[];v=u
 for _ in range(15):
  cycle.append(rev[v][0]);v=next(z for z in Z[v] if labels[z]==labels[v])
 assert v==u and tuple(cycle[:4])==rev[u] and sum(x.bit_count() for x in cycle)==10
 critical[rev[u]]=cycle
upper=[]
for r,w in enumerate(W):
 n=len(w);assert n%15==r and n==((r-5)%15)+5;assert 3*sum(v.bit_count() for v in w)-2*n==expected[r];assert check(w)
 i=next(i for i,s in enumerate(states(w)) if s in critical)
 w2=w[i:]+w[:i];c=critical[tuple(w2[:4])]
 assert check(c+w2) and 3*sum(v.bit_count() for v in c+w2)-2*(len(c)+len(w2))==expected[r]
 upper.append({'residue':r,'base':w2,'pump':c,'base_cost':sum(v.bit_count() for v in w2)})
# Falsify plausible but incorrect ceil(2n/3) formula at n=13 and
# the stronger 7n/10 lower bound at n=15. Also corrupt a real witness.
assert expected[13]==4 and 3*((2*13+2)//3)-2*13==1
assert 10*10<7*15
assert not check([0]*15)
print(json.dumps({'result':'PASS','mode':mode,'count_states':len(Q),'count_edges':len(E),'count_pruned_edges':len(F),'states':N,'edges':sum(map(len,G)),'critical_cycles':list(map(len,cyclic)),'critical_roots':len(C),'reachable_critical_states':sum(x[1] for x in reachable),'noncritical_zero_path_max':maxL,'noncritical_roots':len(S),'noncritical_steps':states_count,'noncritical_small_closed_walks':sorted(small),'min_slack_by_mod15':best,'all15_base_constructions':upper,'negative_controls':['naive-ceiling-rejected-n13','7/10-rejected-n15','empty-mask-rejected']}))
