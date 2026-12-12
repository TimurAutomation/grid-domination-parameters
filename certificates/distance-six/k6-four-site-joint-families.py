"""Complete actual typed leaf-family projection for last confined K6 G2."""
from pathlib import Path
from collections import Counter
from itertools import combinations,product
from functools import lru_cache
from fractions import Fraction as R
import runpy,hashlib,json
src=Path('atom-pairs.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='28a0e6568f2a3b7080852baf61e71c4d32e9da41fc485f5f25c10bcd54592c2d'
m=runpy.run_path(str(src))
F,add,box,fp,alpha,Q,bit,bits,erosion,ban,setup=(m[k] for k in ('F','add','box','fp','alpha','Q','bit','bits','erosion','ban','setup'))
P=frozenset({(0,0),(2,2),(3,4),(4,3)})
assert m['local'](P,2,2)[0] is None
Broot,pb,G,V,A,B,w,adj,clique=setup(P)
full=(1<<len(G))-1
assert len(G)==301 and clique(full)==12
E0=Counter(add(g,{z}) for z in P for g in m['b0'])
E1=Counter(add(g,{z}) for z in P for g in m['b1'])
U=sorted(add(P,F));H=add(P,box(2))-set(U);sigma=alpha*len(P)-len(U)
Z=sorted(add(P,box(5))-add(P,box(2)));zb=bits(Z);zs=[bit(z) for z in Z]
a=[sum(p in fp(z) for z in P) for p in U]
om=[tuple(i for i,p in enumerate(U) if p in fp(z)) for z in Z]
rec={}
for i,z in enumerate(Z):
 for p in fp(z):rec[bit(p)]=rec.get(bit(p),0)|(1<<i)
near=[bits(add(g,box(6)))&zb for g in G]
def ids(M):
 while M:
  b=M&-M;M-=b;yield b.bit_length()-1
stat=Counter();left=[]
def test(S,types,weight,contact):
 stat['typed']+=1
 bb=Broot;ss=pb
 for i,t in zip(S,types):
  ss|=A[i];bb|=near[i]|(ban(G[i],isolated=True) if t==0 else ban(G[i],contact.get(i)))
 if bb&ss or erosion(bb):stat['impossible']+=1;return
 allow=sum(1<<i for i in ids((1<<len(Z))-1) if not zs[i]&bb)
 clauses={allow}|{rec.get(bit(p),0)&allow for p in H}
 # Every receiver all of whose witnesses lie in banned union or same-C
 # variable region must have a selected witness from the latter.
 for k in ids(erosion(bb|zb)):clauses.add(rec.get(1<<k,0)&allow)
 if 0 in clauses:stat['impossible_projection']+=1;return
 kept=[]
 for c in sorted(clauses,key=lambda c:(c.bit_count(),c)):
  if not any(t&c==t for t in kept):kept.append(c)
 cnt=[0]*len(U);limit=(Q*(R(weight,6)-sigma)).__ceil__();seen=set()
 def dfs(rem,cost,J):
  stat['nodes']+=1
  if cost>=limit or J in seen:return None
  if not rem:return J,cost
  seen.add(J)
  def opts(c):
   out=[]
   for i in ids(c):
    d=sum(Q*a[k]//((a[k]+cnt[k])*(a[k]+cnt[k]+1)) for k in om[i])
    if cost+d<limit:out.append((d,i))
   return out
  for d,i in sorted(min((opts(c) for c in rem),key=len)):
   for k in om[i]:cnt[k]+=1
   ans=dfs(tuple(c for c in rem if not c>>i&1),cost+d,J|1<<i)
   for k in om[i]:cnt[k]-=1
   if ans is not None:return ans
  return None
 ans=dfs(tuple(kept),0,0)
 if ans is None:stat['paid']+=1;return
 J,cost=ans;X=[Z[i] for i in ids(J)]
 b=Counter(p for z in X for p in fp(z))
 raw=sigma+sum(R(b[p],a[i]+b[p]) for i,p in enumerate(U))
 assert raw==sigma+R(cost,Q)<R(weight,6) and set(H)<=add(X,F)
 stat['relaxed']+=1
 left.append(dict(leaves=[sorted(G[i]) for i in S],types=list(types),weights=[min((6,3)[t],(E0,E1)[t][G[i]]) for i,t in zip(S,types)],cap=weight,raw=str(raw),witness=X))
def family(S):
 stat['high_cliques']+=1
 contact={}
 for i,j in combinations(S,2):
  hit=V[i]&V[j]
  if hit:
   assert len(hit)==1;p=next(iter(hit))
   for k in (i,j):
    if k in contact and contact[k]!=p:stat['inconsistent']+=1;return
    contact[k]=p
 opts=[]
 for i in S:
  v=[]
  if E0[G[i]] and i not in contact:v.append((0,min(6,E0[G[i]])))
  if E1[G[i]]:v.append((1,min(3,E1[G[i]])))
  if not v:return
  opts.append(v)
 for q in product(*opts):
  c=sum(v for _,v in q)
  if c>=9:test(S,[t for t,v in q],c,contact)
def walk(M,S,c):
 if c>=9:family(S)
 if c+clique(M)<9:return
 while M:
  b=M&-M;M-=b;i=b.bit_length()-1;walk(M&adj[i],S+(i,),c+w[i])
walk(full,(),0)
assert stat['high_cliques']==8174,stat
assert stat['typed']==sum(stat[k] for k in ('impossible','impossible_projection','paid','relaxed'))
out=dict(status='PASS',scope='whole four-site G2 all actual typed leaf families, cap<=8 already paid; relaxed survivors only',P=sorted(P),counts=dict(stat),residuals=left)
Path('k6-four-site-joint-families-recomputed.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print(stat,flush=True)
