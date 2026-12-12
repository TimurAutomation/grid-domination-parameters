"""Exact all-length width-six toroidal disjunctive domination.
Frozen integer count potential; independently check every forbidden count
window and all cheap mask walks. No optimization solver is used.
"""
from itertools import product
from collections import deque
from functools import lru_cache
import base64,zlib,heapq,json,sys
m=6; B=7; N=B**5; full=(1<<12)-1
P=[x-12 for x in zlib.decompress(base64.b64decode("eJztmsEKgzAQBUuNzVrz/99ba09Cmt2VRBaZd/KQhzCsyYAp5UREJMv6fXqv6uKUXtt6mccVnsMLj8lZOMZSkP0NA7FON8G6FRY7pQxWy/DtcWCdwWr+ph1YE1jNWAWsrbixnt0qwdo9g7EiWEzr/ziPLATLNHwZwVILCFYorAhWMwhWDKwnIgiWWvhFSnHuGkyrEkGw1AKCFQUrgoVgVRMQK4J1hWBZxhvBMmIVKQuC1cgF/7IQLASrUwHBCoUVwWoGwYqB9Rj7GYdgqXHtrQgWgtWrgGBFwYpgIVjVBMSKYEURrIxgqYXivSyEYCFYvQoIVhSsCBaCVU1ArAjWQMEKdVnoHoLlNAEEC8HqVUCwomBFsBCsagJiRbCGYP0ATa3QyQ=="))]
assert len(P)==N and min(P)==-12 and max(P)==0
M=[[a for a in range(64) if a.bit_count()==k] for k in range(B)]
def bit(a,j):return (a>>(j%6))&1
def direct(j,a,i,h):
 return sum(min(2,3-d) for k in range(6) if bit(a,k) and (d:=min((k-h)%6,(h-k)%6)+abs(i-j))<=2)
def formula(j,a,i,h):
 d=abs(i-j)
 if d>2:return 0
 if d==2:return bit(a,h)
 if d==1:return 2*bit(a,h)+bit(a,h-1)+bit(a,h+1)
 return 2*(bit(a,h)+bit(a,h-1)+bit(a,h+1))+bit(a,h-2)+bit(a,h+2)
W=[];V=[]
for j in range(6):
 A=[];C=[]
 for a in range(64):
  values=tuple(direct(j,a,i,h) for i in (2,3) for h in range(6))
  assert values==tuple(formula(j,a,i,h) for i in (2,3) for h in range(6))
  A.append((sum((v>=1)<<k for k,v in enumerate(values)),sum((v>=2)<<k for k,v in enumerate(values))))
  C.append(values)
 W.append(A);V.append(C)
def feasible(a):
 x=y=0
 for j,k in enumerate(a):
  X,Y=W[j][k];y|=Y|x&X;x|=X
 return y==full
def scalar(a):
 return all(sum(V[j][a[j]][i] for j in range(6))>=2 for i in range(12))
def idx(s):return sum(x*B**i for i,x in enumerate(s))
def dec(u):return tuple((u//B**i)%B for i in range(5))
E=[];bad=[];nchecks=0;countedges=0
for s in product(range(B),repeat=6):
 if any(sum(a*b for a,b in zip(s[j:j+5],(1,4,8,4,1)))<12 for j in (0,1)):continue
 u=idx(s[:-1]);v=idx(s[1:]);c=5*s[2]-4+P[u]-P[v]
 if c<0:
  bad.append(s)
  for a in product(*(M[k] for k in s)):
   assert not feasible(a) and not scalar(a),(s,a)
   nchecks+=1
  continue
 countedges+=1
 if c<=1:E.append((u,v,c))
assert len(bad)==9 and nchecks==38160
A=[[] for _ in P]
for u,v,c in E:A[u].append((v,c))
@lru_cache(None)
def reach(u):
 D={u:0};Q=[(0,u)]
 while Q:
  x,v=heapq.heappop(Q)
  if x!=D[v]:continue
  for z,c in A[v]:
   t=x+c
   if t<=1 and t<D.get(z,2):D[z]=t;heapq.heappush(Q,(t,z))
 return D
E=[(u,v,c) for u,v,c in E if c+reach(v).get(u,2)<=1]
assert len(E)==10
G={};lifts=0
for u,v,c in E:
 s=dec(u)+(dec(v)[-1],)
 for a in product(*(M[k] for k in s)):
  lifts+=1
  f=feasible(a);assert f==scalar(a)
  if f:G.setdefault(a[:-1],[]).append((a[1:],c));G.setdefault(a[1:],[])
assert lifts==75276
states=len(G);edges=sum(map(len,G.values()))
# Complete SCC search, not a heuristic cycle enumeration.
def scc(G,zero=False):
 A={u:[v for v,c in ed if not zero or c==0] for u,ed in G.items()};R={u:[] for u in G}
 for u,ed in A.items():
  for v in ed:R[v].append(u)
 seen=set();order=[]
 for root in A:
  if root in seen:continue
  seen.add(root);s=[(root,0)]
  while s:
   u,i=s[-1]
   if i==len(A[u]):order.append(u);s.pop();continue
   v=A[u][i];s[-1]=(u,i+1)
   if v not in seen:seen.add(v);s.append((v,0))
 labels={};comps=[]
 for root in reversed(order):
  if root in labels:continue
  l=len(comps);C=[];s=[root];labels[root]=l
  while s:
   u=s.pop();C.append(u)
   for v in R[u]:
    if v not in labels:labels[v]=l;s.append(v)
  comps.append(C)
 return comps,labels,A
comps,labels,A=scc(G)
keep={u for C in comps if len(C)>1 or C[0] in A[C[0]] for u in C}
G={u:[(v,c) for v,c in ed if labels[u]==labels[v]] for u,ed in G.items() if u in keep}
assert len(G)==2328 and sum(map(len,G.values()))==8100
comps,labels,Z=scc(G,True)
cyc=[C for C in comps if len(C)>1 or C[0] in Z[C[0]]]
assert sorted(map(len,cyc))==[10,10,10]
crit=set().union(*map(set,cyc))
assert all(sum(labels[u]==labels[v] for v in Z[u])==1 for u in crit)
# A closed walk of cost one has exactly one positive edge. Rotate it
# to start with that edge. Zero return reachability modulo 10 is exact.
numedges=0;visited=0
for u,ed in G.items():
 for v,c in ed:
  if c!=1:continue
  numedges+=1
  Q=deque([(v,1)]);seen={(v,1)}
  while Q:
   x,r=Q.popleft()
   assert (x,r)!=(u,1),'slack-one closed walk with length 1 mod10'
   for y in Z[x]:
    z=y,(r+1)%10
    if z not in seen:seen.add(z);Q.append(z)
  visited+=len(seen)
def check(word):
 n=len(word)
 return all(sum(min(2,3-d)*bit(word[v],u) for u,v in product(range(6),range(n)) if (d:=min((u-x)%6,(x-u)%6)+min((v-y)%n,(y-v)%n))<=2)>=2 for x,y in product(range(6),range(n)))
def target(n):return (4*n+4)//5+(n%10 in (1,5))
def states5(w):return [tuple(w[(i+k)%len(w)] for k in range(5)) for i in range(len(w))]
words={5:[1,8,32,4,16],6:[1,8,0,34,0,8],7:[1,0,20,0,34,0,8],8:[1,8,0,34,0,8,1,8],9:[1,8,16,2,0,40,0,2,16],10:[1,0,20,0,1,8,0,34,0,8],11:[1,8,0,34,0,20,8,1,0,20,0],12:[17,0,4,32,4,0,17,0,4,32,4,0],13:[1,8,0,34,0,20,0,1,8,0,34,0,8],14:[1,0,20,0,1,8,0,34,0,40,0,2,8,16],15:[1,0,20,0,1,8,1,8,8,1,8,0,34,0,8]}
# 5 is a small base not necessarily intersecting a critical phase.
upper=[]
for n,w in words.items():
 assert len(w)==n and sum(a.bit_count() for a in w)==target(n) and check(w)
 if n==5:continue
 i=next(i for i,s in enumerate(states5(w)) if s in crit);w=w[i:]+w[:i];u=tuple(w[:5]);v=u;cycle=[]
 for _ in range(10):
  cycle.append(v[0]);v=next(z for z in Z[v] if labels[z]==labels[v])
 assert v==u and tuple(cycle[:5])==u and sum(a.bit_count() for a in cycle)==8
 assert check(cycle+w) and sum(a.bit_count() for a in cycle+w)==target(n+10)
 upper.append({'base_n':n,'base':w,'pump':cycle})
assert len(upper)==10 and {u['base_n']%10 for u in upper}==set(range(10))
assert not check([0]*10)
# Every n>=5 has a base plus some nonnegative number of pumps,
# except n=5 itself. Count residue s=5*T-4*n; s>=0. When n=5
# mod10, s=0 is excluded by zero cycle length. When n=1 mod10,
# s=1 is excluded by the checked exact one-positive-edge walk.
print(json.dumps({'result':'PASS','potential_states':N,'potential_range':[min(P),max(P)],'nonnegative_count_edges':countedges,'negative_count_tuples':bad,'negative_tuple_mask_checks':nchecks,'retained_cheap_count_edges':len(E),'mask_candidates':lifts,'mask_graph_states':states,'mask_graph_edges':edges,'cyclic_mask_states':len(G),'cyclic_mask_edges':sum(map(len,G.values())),'zero_cycles':sorted(map(len,cyc)),'one_cost_edges':numedges,'one_cost_return_states':visited,'formula':'ceil(4n/5)+1 if n%10 in {1,5}; ceil(4n/5) otherwise','small_base5':words[5],'upper_words':upper,'negative_empty_mask_rejected':True,'scope':'Every n>=5; genuine toroidal distances; exact integer certificate with two independent signal implementations; no unrestricted width claim'}))
