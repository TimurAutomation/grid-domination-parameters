"""Exact zero core and constructive common-root pumping; no solver."""
from pathlib import Path
from collections import deque
from itertools import product
from math import gcd
import hashlib,json
path=Path('torus-width9-zero-core.txt')
assert hashlib.sha256(path.read_bytes()).hexdigest()=='c9628f7a5bcd97ebf1ef44dc75544d28eb39ee8feeccd49e2e94c58dadfe64f6'
G={}
for l in path.read_text().splitlines():
 u,*v=map(int,l.split());G[u]=v
assert len(G)==288 and sum(map(len,G.values()))==342
M=[x for x in range(512) if x.bit_count()<=2]+[511]*7
def dec(u):
 out=[]
 for _ in range(4):out.append(u%53);u//=53
 return out[::-1]
def enc(w):
 s=0
 for x in w:s=53*s+M.index(x)
 return s
def literal(w):
 n=len(w);assert n>=5
 T={(i,j) for j,x in enumerate(w) for i in range(9) if x>>i&1}
 for i,j in product(range(9),range(n)):
  if (i,j) in T:continue
  if any(((i+a)%9,(j+b)%n) in T for a,b in ((1,0),(-1,0),(0,1),(0,-1))):continue
  assert sum(((i+a)%9,(j+b)%n) in T for a,b in ((2,0),(-2,0),(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1)))>=2
 return len(T)
# Every core edge is literal, with true overlap and central coverage.
def edgecheck(u,v):
 a,b=dec(u),dec(v);assert a[1:]==b[:3] and max(a+b)<46
 w=[M[x] for x in a+[b[-1]]]
 for i in range(9):
  hits=sum(min(2,3-d) for j,mask in enumerate(w) for k in range(9) if mask>>k&1 and (d:=abs(j-2)+min(abs(i-k),9-abs(i-k)))<=2)
  assert hits>=2
for u,vs in G.items():
 for v in vs:edgecheck(u,v)
root=enc([8,128,34,0]);assert root in G
# Complete exact reachability for short lengths across every root.
# Bitsets at state contain roots from which it is reached in exactly L steps.
V=sorted(G);idx={v:i for i,v in enumerate(V)}
B=[1<<i for i in range(len(V))]
seen={tuple(B):0};returns=[];cycle=None
for l in range(1,501):
 C=[0]*len(V)
 for u,vs in G.items():
  for v in vs:C[idx[v]]|=B[idx[u]]
 if any(C[i]>>i&1 for i in range(len(V))):returns.append(l)
 if tuple(C) in seen:
  cycle=(seen[tuple(C)],l-seen[tuple(C)]);break
 seen[tuple(C)]=l;B=C
assert cycle is not None
# Actual root loops, reconstruct shortest nonempty return in each residue mod15.
prev={(root,0):None};Q=deque([(root,0)]);ends={}
while Q:
 u,r=Q.popleft()
 for v in G[u]:
  key=v,(r+1)%15
  if v==root and key[1] not in ends:
   path=[v];k=(u,r)
   while k is not None:
    path.append(k[0]);k=prev[k]
   path.reverse()
   # State starts with first four columns; append one column per edge.
   # The sequence of first masks of source states is the cyclic word.
   w=[M[dec(x)[0]] for x in path[:-1]]
   assert w[:4]==[8,128,34,0] and literal(w)*5==6*len(w)
   ends[key[1]]=w
  if key not in prev:prev[key]=(u,r);Q.append(key)
print('zero returns through repetition',returns,'state recurrence',cycle,'root loops',[(k,len(v)) for k,v in sorted(ends.items())],flush=True)
L9=[8,128,34,0,264,64,2,16,129]
L13=[8,128,34,0,264,64,10,64,1,16,132,0,33]
L15=[8,128,34,0,264,64,2,272,0,68,1,16,132,0,33]
assert [literal(w) for w in (L9,L13,L15)]==[11,16,18]
# Use old loops plus newly certified zero loops. Find shortest matching base
# for EACH residue mod15, by exact dynamic programming over nonnegative slack<=4.
loops=[L9,L13,L15]+list(ends.values())
from heapq import heappush,heappop
D={(0,0):0};pr={};H=[(0,0,0)]
while H:
 l,r,c=heappop(H)
 if D[r,c]!=l:continue
 for j,w in enumerate(loops):
  k=5*sum(x.bit_count() for x in w)-6*len(w)
  rr=(r+len(w))%15;cc=c+k;ll=l+len(w)
  if cc>4:continue
  if ll<D.get((rr,cc),10**9):
   D[rr,cc]=ll;pr[rr,cc]=(r,c,j);heappush(H,(ll,rr,cc))
bases=[]
for r in range(15):
 c=(-6*r)%5
 if (r,c) not in D:continue
 l=D[r,c];key=(r,c);js=[]
 while key!=(0,0):
  a,b,j=pr[key];js.append(j);key=(a,b)
 js.reverse()
 w=sum((loops[j] for j in js),[])
 if w:assert len(w)==l and 5*literal(w)==6*l+c
 bases.append(dict(residue=r,slack=c,length=l,word=w,loops=js))
print('matching base lengths',[(x['residue'],x['length']) for x in bases],flush=True)
out=dict(status='PASS',zero_core_states=len(G),zero_core_edges=sum(map(len,G.values())),zero_length_recurrence=cycle,zero_returns=returns,root=root,root_zero_loops=[dict(residue=r,word=w,length=len(w)) for r,w in sorted(ends.items())],matching_bases=bases,loops=loops)
Path('torus-width9-zero-pump.json').write_text(json.dumps(out,indent=2))
