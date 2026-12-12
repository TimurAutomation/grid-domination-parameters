"""Independent bitboard replay of complete K6 merged-star residual.
Literal coordinate placements, bitboard dilation, direct rational multiplicity
recomputation, reverse branch ordering; no shared geometry/DFS implementation.
"""
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
from functools import lru_cache
from math import lcm
import json,hashlib
W=61;O=30;Q=lcm(*range(1,26));assert Q%60==0
F=tuple((x,y) for x,y in product(range(-3,4),repeat=2) if max(abs(x),abs(y)) in (0,3))
def box(r):return tuple(product(range(-r,r+1),repeat=2))
B1,B2,B3,B5=map(box,(1,2,3,5))
def add(A,B):return frozenset((x+u,y+v) for x,y in A for u,v in B)
def dist(a,b):return max(abs(a[0]-b[0]),abs(a[1]-b[1]))
def bit(z):
 x,y=z;assert abs(x)<25 and abs(y)<25,z
 return 1<<((y+O)*W+x+O)
def bits(A):return sum(map(bit,A))
def ids(M):
 while M:
  b=M&-M;M-=b;yield b
def point(b):
 i=b.bit_length()-1;return (i%W-O,i//W-O)
def shift(M,z):
 x,y=z;d=x+W*y
 return M<<d if d>=0 else M>>-d
def dil(M,B):
 r=0
 for z in B:r|=shift(M,z)
 return r
def erosion(M):
 r=M
 for z in F:
  r&=shift(M,z)
  if not r:break
 return r
def canon(A):
 return min(tuple(sorted((x-min(a for a,b in T),y-min(b for a,b in T)) for x,y in T)) for T in (frozenset((s*(y if f else x),t*(x if f else y)) for x,y in A) for f,s,t in product((0,1),(-1,1),(-1,1))))
def normalize(A,B):
 x=min(a for a,b in A);y=min(b for a,b in A)
 return add(A,{(-x,-y)}),add(B,{(-x,-y)})
p=Path(__file__).with_name('weak-pair-data.json')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='2d4b42491a4b1895538684413d16fe0c7fa94ef61b1f2911aed763be0ce5f48a'
d=json.loads(p.read_bytes())
weak=set()
for v in ((1,2),(2,2)):
 P=frozenset({(0,0),v})
 C=frozenset(tuple(r['z']) for r in d['rows'] if not r['paid'] and frozenset(map(tuple,r['P']))==P)
 assert len(C) in (10,12)
 for f,s,t in product((0,1),(-1,1),(-1,1)):
  def tr(A):return frozenset((s*(y if f else x),t*(x if f else y)) for x,y in A)
  weak.add(normalize(tr(P),tr(C)))
def placements(A,shapes):
 for P,C in shapes:
  for v in {(x-u+dx,y-w+dy) for x,y in A for u,w in P for dx,dy in B2 if max(abs(dx),abs(dy))==2}:
   T=add(P,{v})
   if min(dist(a,b) for a in A for b in T)==2:yield T,add(C,{v})
short={(frozenset((i,s*i) for i in range(l)),frozenset()) for l,s in product(range(1,4),(-1,1))}
COST=[[0]+[Q*a//b for b in range(1,26)] for a in range(26)]
@lru_cache(maxsize=40000)
def receivers(P):
 U=dil(P,F)
 return tuple(( (P & (w:=dil(u,F))).bit_count(), w) for u in ids(U))
def raw(P,T):
 return Q//5*101*P.bit_count()-sum(COST[a][(T&w).bit_count()] for a,w in receivers(P))
pairlim=Q*4//3
@lru_cache(maxsize=10000)
def pairbank(A):
 X=bits(A);out=set()
 for P,C in placements(A,weak):
  M=bits(P);B=(dil(M,B1)&~M)|(dil(M,B2)&~dil(M,B1)&~bits(C))
  if B&X or raw(M,M|X)>=pairlim:continue
  out.add((M,B))
 return tuple(sorted(out))
def ncap(ax,T):
 if not ax:return 0
 Z=dil(ax,B5)&~dil(T,B2);pts=[point(b) for b in ids(Z)]
 return min([dil(Z,B1).bit_count()//9]+[len({((x-i)//3,(y-j)//3) for x,y in pts}) for i,j in product(range(3),repeat=2)])
def env(T,U,cap,debt):return 1212*T.bit_count()-60*U.bit_count()-10*cap-13*debt
def evaluate(T,ps,B,cap,ax,stat):
 stat['adverse_groups']+=1
 if erosion(B):stat['impossible_membership']+=1;return
 N=ncap(ax,T);U=dil(T,F);target=Q//60*(10*cap+13*N)
 if Q//5*101*T.bit_count()-Q*U.bit_count()>=target:stat['intrinsic_paid']+=1;return
 groups=(T,)+ps;lim=(target,)+(pairlim,)*len(ps)
 if any(raw(P,T)>=b for P,b in zip(groups,lim)):stat['known_paid']+=1;return
 H=dil(T,B2)&~U
 V=dil(H,F)&~(T|B)
 # Each clause is actual same-G5 witness subset; direct recomputation
 # uses the complete selected union, not the producer's incremental array.
 clauses={dil(h,F)&V for h in ids(H)}
 kept=[]
 for c in sorted(clauses,key=lambda c:(c.bit_count(),c)):
  if not any(k&c==k for k in kept):kept.append(c)
 seen=set()
 def dfs(rem,J):
  if J in seen:return False
  seen.add(J)
  if any(raw(P,T|J)>=b for P,b in zip(groups,lim)):return False
  if not rem:return True
  # Different order: smallest literal clause, reverse selected-site order.
  for z in reversed(list(ids(min(rem,key=int.bit_count)))):
   if dfs(tuple(c for c in rem if not c&z),J|z):return True
  return False
 ans=dfs(tuple(kept),0);stat['hole_nodes']+=len(seen)
 if ans:
  raise AssertionError(('unpaid actual-domain relaxation',list(map(point,ids(T))),ps))
 stat['joint_paid']+=1
def test(A):
 X=bits(A);n=len(A);root=dil(X,B3);B0=dil(X,B1)&~X
 cap0=16 if n==5 and canon(A)==canon({(i,i) for i in range(5)}) else 4*n
 ax=bits(v for v in A if any(abs(v[0]-w[0])+abs(v[1]-w[1])==1 for w in A))
 debt=ncap(ax,X);base=env(X,root,cap0,debt)
 stat=Counter()
 if base+96>=0:stat['envelope_all']=1;return dict(stat)
 branches=set()
 def put(L,ps,T,B,U):
  cap=4*L.bit_count()+8*len(ps)
  spare=env(T,U&~root,cap,0)
  assert spare>0
  if base+spare<0:branches.add((L,tuple(sorted(ps)),T,B,U,cap))
 for P,B in pairbank(A):put(0,(P,),P,B,dil(P,F))
 for L0,_ in set(placements(A,short)):
  L=bits(L0);BL=dil(L,B1)&~L
  put(L,(),L,BL,dil(L,F))
  cand=[(P,B) for P,B in pairbank(L0) if not P&dil(X,B2) and not B&X and raw(P,X|L|P)<pairlim]
  def grow(i,T,ps,B,U):
   if ps:
    if base+env(T,U&~root,4*L.bit_count()+8*len(ps),0)>=0:return
    put(L,ps,T,B,U)
   for j in range(i,len(cand)):
    P,D=cand[j]
    if P&B or T&D or any(P&dil(R,B2) for R in ps):continue
    T1=T|P
    if any(raw(R,X|T1)>=pairlim for R in ps+(P,)):continue
    grow(j+1,T1,ps+(P,),B|D,U|dil(P,F))
  grow(0,L,(),BL,dil(L,B3))
 # Reverse lexicographic branch order versus producer's spare-priority order.
 branches=sorted(branches,reverse=True)
 stat['branches']=len(branches);stat['decorated']=sum(bool(L and ps) for L,ps,*_ in branches)
 sel=defaultdict(int);ban=defaultdict(int);pair=defaultdict(int);leaf=defaultdict(int)
 for i,(L,ps,T,B,U,c) in enumerate(branches):
  k=1<<i
  for z in ids(T):sel[z]|=k
  for z in ids(B):ban[z]|=k
  for P in ps:
   for z in ids(P):pair[z]|=k
  for z in ids(L):leaf[z]|=k
 conf=[];near=[]
 for i,(L,ps,T,B,U,c) in enumerate(branches):
  C=1<<i;N=0
  for z in ids(T):C|=sel[z]|ban[z]
  for z in ids(B):C|=sel[z]
  for P in ps:
   for z in ids(dil(P,B2)):C|=pair[z]
  if L:
   for z in ids(dil(L,B2)):N|=leaf[z]
  conf.append(C);near.append(N)
 allp=sum(1<<i for i,b in enumerate(branches) if b[1]);alll=sum(1<<i for i,b in enumerate(branches) if b[0])
 def search(M,T,ps,B,U,cap,nleaf,ln,tri):
  stat['growth_nodes']+=1
  if ps and nleaf:evaluate(T,ps,B,cap,ax,stat)
  if not ps and not M&allp:return
  if not nleaf and not M&alll:return
  while M:
   b=M&-M;M-=b;i=b.bit_length()-1
   L,pp,S,D,V,c=branches[i]
   if L and (tri or (nleaf>=2 and ln>>i&1)):continue
   T1=T|S;U1=U|V;c1=cap+c
   if env(T1,U1,c1,debt)>=0:continue
   pp1=ps+pp
   if any(raw(P,T1)>=pairlim for P in pp1):continue
   assert not T&S and not (S&B or T&D)
   t1=tri or bool(L and nleaf==1 and ln>>i&1)
   N=M&~conf[i]
   if t1:N&=~alll
   search(N,T1,pp1,B|D,U1,c1,nleaf+bool(L),ln|near[i],t1)
 search((1<<len(branches))-1,X,(),B0,root,cap0,0,0,False)
 return dict(stat)
expected=Path(__file__).with_name('merged-star-data.json')
assert hashlib.sha256(expected.read_bytes()).hexdigest()=='34e3da920d1834c701ddee6edfced6d10e9a2a3816dd01885ac4d96fb5520944'
old=json.loads(expected.read_bytes());oldrows={tuple(map(tuple,r['A'])):r for r in old['rows']}
S={((0,0),)};out=[]
fields=('branches','decorated','adverse_groups','intrinsic_paid','joint_paid','known_paid','impossible_membership','envelope_all')
for n in range(1,6):
 for t in sorted(S):
  r=test(frozenset(t));prior=oldrows[t]['stats']
  assert all(r.get(k,0)==prior.get(k,0) for k in fields),(t,r,prior)
  out.append(dict(A=t,stats=r))
  if 'branches' in r:print(t,r,flush=True)
  receivers.cache_clear();pairbank.cache_clear()
 S={canon(frozenset(t)|{z}) for t in S for z in add(frozenset(t),B1)-frozenset(t)}
assert len(out)==124
totals=dict(sum((Counter(r['stats']) for r in out),Counter()))
assert totals['adverse_groups']==481588 and totals['intrinsic_paid']==416548 and totals['joint_paid']==65040
Path('merged-star-replay-recomputed.json').write_text(json.dumps(dict(status='PASS',scope='independent bitboard geometry, direct rational multiplicity, reverse search; exact per-root census agrees',counts=totals,rows=out),separators=(',',':'))+'\n')
print(totals,flush=True)
