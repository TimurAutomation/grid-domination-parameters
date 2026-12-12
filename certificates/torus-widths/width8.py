"""Exact count-first proof of C8 x Cn disjunctive domination.
All arithmetic integral. No numerical optimizer. No solver infeasibility claims.
"""
import itertools as I,collections as C,math,json,time
from pathlib import Path
start_time=time.monotonic()
m=8
S=list(I.product(range(9),repeat=4));ix={s:i for i,s in enumerate(S)}
A=[[] for s in S]
for u,(a,b,c,d) in enumerate(S):
 for e in range(9):
  if a+4*b+8*c+4*d+e>=16:A[u].append((ix[b,c,d,e],c-1))
# Find an integer feasible potential. Verification below is the proof.
P=[0]*len(S);Q=C.deque(range(len(S)));inq=set(Q)
while Q:
 u=Q.popleft();inq.remove(u)
 for v,c in A[u]:
  if P[v]>P[u]+c:
   P[v]=P[u]+c
   if v not in inq:Q.append(v);inq.add(v)
assert all(c+P[u]-P[v]>=0 for u,L in enumerate(A) for v,c in L)
Z=[[] for s in S];rev=[[] for s in S];one=[]
for u,L in enumerate(A):
 for v,c in L:
  r=c+P[u]-P[v]
  if r==0:Z[u].append(v);rev[v].append(u)
  if r==1:one.append((u,v))
def reach(u,A):
 seen={u};Q=[u]
 for x in Q:
  for v in A[x]:
   if v not in seen:seen.add(v);Q.append(v)
 return seen
def scc(V,A):
 # independent of external graph libraries; explicit finishing order and reverse walk
 V=set(V);seen=set();order=[];rev={u:[] for u in V}
 for u in V:
  for v in A.get(u,()):
   assert v in V
   rev[v].append(u)
 for root in sorted(V):
  if root in seen:continue
  seen.add(root);stack=[(root,iter(A.get(root,())))]
  while stack:
   u,it=stack[-1]
   try:v=next(it)
   except StopIteration:stack.pop();order.append(u);continue
   if v not in seen:seen.add(v);stack.append((v,iter(A.get(v,()))))
 seen=set();comp=[]
 for root in reversed(order):
  if root in seen:continue
  Q=[root];seen.add(root)
  for u in Q:
   for v in rev[u]:
    if v not in seen:seen.add(v);Q.append(v)
  comp.append(Q)
 assert len(seen)==len(V)
 return comp
c0=[]
for L in scc(range(len(S)),dict(enumerate(Z))):
 W=set(L)
 if len(W)>1 or any(u in Z[u] for u in W):
  c0.extend((u,v,0) for u in W for v in Z[u] if v in W)
assert len(c0)==11 and len({u for u,v,r in c0})==9
# All possible edges of a count closed walk of reduced cost exactly one.
ke=set();plus=[];cache={};rc={}
for u,v in one:
 if v not in cache:cache[v]=reach(v,Z)
 F=cache[v]
 if u not in F:continue
 if u not in rc:rc[u]=reach(u,rev)
 W=F&rc[u];plus.append((u,v));ke.add((u,v,1))
 ke.update((x,y,0) for x in W for y in Z[x] if y in W)
assert len(plus)==35 and len(ke)==146
M={k:[i for i in range(256) if i.bit_count()==k] for k in range(9)}
R=[[((x<<k)|(x>>(8-k)))&255 for k in range(8)] for x in range(256)]
Mreq={(k,r):[m for m in M[k] if m&r==r] for k in range(9) for r in range(256)}
# Independent geometry via exact integer sum in disjoint 5-bit lanes.
# In a column window, a receiver sees weights min(2,3-distance).
# A, B, C, D horizontal distances 2,1,0,1. E contributes weak at same row.
lanes=[]
for dx in (2,1,0,1):
 lane=[]
 for mask in range(256):
  total=0
  for y in range(8):
   signal=sum(max(0,min(2,3-dx-min((y-j)%8,(j-y)%8))) for j in range(8) if mask>>j&1)
   total|=signal<<(5*y)
  lane.append(total)
 lanes.append(lane)
def need_literal(a,b,c,d):
 x=lanes[0][a]+lanes[1][b]+lanes[2][c]+lanes[3][d];need=0
 for i in range(8):
  s=(x>>(5*i))&31
  if s==0:return None
  if s==1:need|=1<<i
 return need
def need(a,b,c,d):
 strong=c|R[c][1]|R[c][7]|b|d
 once=twice=0
 for w in (a,R[b][1],R[b][7],R[d][1],R[d][7],R[c][2],R[c][6]):
  twice|=once&w;once|=w
 req=255&~(strong|twice)
 return None if req&~once else req
def counts(s):return tuple(x.bit_count() for x in s)
def byedges(E):
 by=C.defaultdict(list)
 for u,v,r in sorted(E):by[S[u]].append((S[v][-1],r))
 return by
by0=byedges(c0);by=byedges(ke)
checks=0
def checked_need(st):
 global checks
 x=need(*st);assert x==need_literal(*st),st;checks+=1;return x
def next_edges(st,K,checked=False):
 x=checked_need(st) if checked else need(*st)
 if x is not None:
  for k,r in K:
   for e in Mreq[k,x]:yield st[1:]+(e,),r
# Equality graph, exact enumerated count patterns and all masks of each.
G={};V=set();edges0=0
for s,K in by0.items():
 for st in I.product(*(M[k] for k in s)):
  V.add(st)
  L=[v for v,r in next_edges(st,K,True)]
  if L:G[st]=L;V.update(L);edges0+=len(L)
cycles=[]
for comp in scc(V,G):
 W=set(comp)
 if len(W)==1 and comp[0] not in G.get(comp[0],[]):continue
 assert all(sum(v in W for v in G.get(u,()))==1 for u in W)
 cycles.append(W)
words=[[0,17,0,68],[0,34,0,136],[1,8,64,2,16,128,4,32],[1,32,4,128,16,2,64,8]]
expected=[{tuple(w[(i+j)%len(w)] for j in range(4)) for i in range(len(w))} for w in words]
assert {frozenset(c) for c in cycles}=={frozenset(c) for c in expected}
critical=set().union(*cycles);assert len(critical)==24 and edges0==7988 and len(V)==14752
# For proof of impossibility of one extra tower at n=6 mod8:
# A closed walk through any cyclic zero state can be augmented by a full
# zero cycle (length 4 or 8) so it starts at the representative.
# Row rotations/reflection carry the other cycles to it.
def trans(st,shift,flip):
 return tuple(sum(1<<((( -y if flip else y)+shift)%8) for y in range(8) if mask>>y&1) for mask in st)
for L,root in ((4,(0,17,0,68)),(8,(1,8,64,2))):
 W=next(W for W in cycles if root in W)
 for V0 in cycles:
  if len(V0)==L:assert any({trans(st,i,f) for st in W}==V0 for i in range(8) for f in (False,True))
def root_paths(root,period,bad):
 a=(root,0,0);prev={a:None};Q=[a]
 for st,c,l in Q:
  u=(st,c,l)
  for v,r in next_edges(st,by.get(counts(st),())):
   if c+r>1:continue
   z=(v,c+r,(l+1)%period)
   if z not in prev:prev[z]=u;Q.append(z)
 assert (root,1,bad) not in prev
 return len(prev),[r for r in range(period) if (root,1,r) in prev]
root4=root_paths((0,17,0,68),4,2)
root8=root_paths((1,8,64,2),8,6)
# A closed walk avoiding critical states must use one positive edge
# and a zero return path wholly in the following DAG.
G={};incoming=set()
for s,K in by.items():
 K=[(k,r) for k,r in K if r==0]
 if not K:continue
 for st in I.product(*(M[k] for k in s)):
  if st in critical:continue
  L=[v for v,r in next_edges(st,K,True) if v not in critical]
  if L:G[st]=L;incoming.update(L)
V=set(G)|incoming;deg={u:0 for u in V}
for L in G.values():
 for v in L:deg[v]+=1
Q=[u for u in sorted(V) if not deg[u]]
for u in Q:
 for v in G.get(u,()):
  deg[v]-=1
  if not deg[v]:Q.append(v)
assert len(Q)==len(V)==279676
assert sum(map(len,G.values()))==1345468
order={u:i for i,u in enumerate(Q)}
# One-edge predecessors of all nonempty zero paths; no need to store
# the far larger positive edge graph.
candidates=C.defaultdict(list)
for u in incoming:
 K=[(k,r) for k,r in by.get(counts(u),()) if r==1]
 if K:
  for v,r in next_edges(u,K,True):
   if v in G:candidates[v].append(u)
positive_candidates=sum(map(len,candidates.values()))
assert positive_candidates==218170
good=0;compatible_starts=0;lengthset=0
for v,cand in candidates.items():
 seen={v};todo=[v]
 for u in todo:
  for w in G.get(u,()):
   if w not in seen:seen.add(w);todo.append(w)
 if not seen.intersection(cand):continue
 compatible_starts+=1
 # Bit j encodes exact zero path length j; induction on topological order.
 L={v:1}
 for u in sorted(seen,key=order.__getitem__):
  for w in G.get(u,()):L[w]=L.get(w,0)|(L[u]<<1)
 for u in cand:
  b=L.get(u,0)
  if b:good+=1;lengthset|=b<<1
lengths=[j for j in range(lengthset.bit_length()) if lengthset>>j&1]
assert (good,compatible_starts,lengths)==(318,278,[2,3,4,5,6,7])
# Exact positive upper certificate: words have matching four-mask
# initial/final seam, so insert any number of zero cycles.
w10=[64,2,16,128,4,32,1,40,1,8];pump=[64,2,16,128,4,32,1,8]
assert tuple(w10[-2:]+w10[:2])==tuple(pump[-2:]+pump[:2])==(1,8,64,2)
def direct(w):
 n=len(w);T={(x,y) for y,c in enumerate(w) for x in range(8) if c>>x&1}
 assert n>=5
 return all(sum(max(0,min(2,3-min((x-a)%8,(a-x)%8)-min((y-b)%n,(b-y)%n))) for a,b in T)>=2 for x in range(8) for y in range(n))
assert direct(w10) and direct(pump) and sum(x.bit_count() for x in w10)==11 and sum(x.bit_count() for x in pump)==8
assert not direct([0]*10)
def upper(n):
 if n%8==2:return w10+pump*((n-10)//8)
 w=[(17 if y%4==0 else 68 if y%4==2 else 0) for y in range(n)]
 if n%4==2:w[0]|=68
 return w
def optimum(n):
 return n+(0 if n%4==0 else 2 if n%8==6 else 1)
for n in range(8,81):
 w=upper(n);assert len(w)==n and sum(x.bit_count() for x in w)==optimum(n) and direct(w),n
out={'result':'PASS','count_states':len(S),'count_edges':sum(map(len,A)),'potential_range':[min(P),max(P)],'critical_count_states':9,'critical_count_edges':11,'critical_geometry_states':24,'critical_cycle_lengths':[4,4,8,8],'equality_mask_graph_states':len(V) if False else 14752,'equality_mask_graph_edges':edges0,'near_count_positive_edges':len(plus),'near_count_edges':len(ke),'root4':root4,'root8':root8,'acyclic_geometry_states':len(V),'acyclic_geometry_edges':sum(map(len,G.values())),'positive_candidates':positive_candidates,'return_edges':good,'return_path_start_count':compatible_starts,'all_closed_lengths_avoiding_critical':lengths,'literal_geometry_comparisons':checks,'base10':w10,'pump8':pump,'direct_upper_controls':73,'negative_empty_rejected':True,'seconds':time.monotonic()-start_time,'scope':'Every n>=8. Count-first exact graph, all near-optimal original geometry, finite certificate and global cycle pumping; no solver.'}
print(json.dumps(out),flush=True)
Path('width8-recomputed.json').write_text(json.dumps({'potential':P,'critical_count_edges':[[S[u],S[v][-1],r] for u,v,r in c0],'near_count_edges':[[S[u],S[v][-1],r] for u,v,r in sorted(ke)],'critical_words':words,'result':out},indent=2),encoding='utf-8')
