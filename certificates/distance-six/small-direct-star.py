"""Complete small unmatched nonshort anchor + all assigned independent bad pairs.
Derived finite domain via exact positive envelope increments, not size ladder.
"""
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as R
from functools import lru_cache
import runpy,hashlib,json
src=Path(__file__).with_name('atom-pairs.py')
data=Path(__file__).with_name('weak-pair-data.json')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='28a0e6568f2a3b7080852baf61e71c4d32e9da41fc485f5f25c10bcd54592c2d'
assert hashlib.sha256(data.read_bytes()).hexdigest()=='2d4b42491a4b1895538684413d16fe0c7fa94ef61b1f2911aed763be0ce5f48a'
m=runpy.run_path(str(src))
F,add,box,fp,alpha,Q,dist,canon,bit,bits,erosion=(m[k] for k in ('F','add','box','fp','alpha','Q','dist','canon','bit','bits','erosion'))
d=json.loads(data.read_bytes())
types=[frozenset({(0,0),v}) for v in ((1,2),(2,2))]
W={P:frozenset(tuple(r['z']) for r in d['rows'] if not r['paid'] and frozenset(map(tuple,r['P']))==P) for P in types}
orients=set()
for P in types:
 for f,s,t in product((0,1),(-1,1),(-1,1)):
  def tr(A):return frozenset((s*(y if f else x),t*(x if f else y)) for x,y in A)
  G=tr(P);x=min(a for a,b in G);y=min(b for a,b in G)
  orients.add((add(G,{(-x,-y)}),add(tr(W[P]),{(-x,-y)})))
def pban(P,W):return (add(P,box(1))-P)|(add(P,box(2))-add(P,box(1))-W)
def ids(M):
 while M:
  b=M&-M;M-=b;yield b.bit_length()-1
@lru_cache(None)
def footprint(P):return add(P,F)
def raw_known(P,T):
 U=footprint(P);a=Counter(u for v in P for u in fp(v));b=Counter(u for v in T-P for u in fp(v))
 return int(Q*(alpha*len(P)-len(U)))+sum(Q*b[u]//(a[u]+b[u]) for u in U)
def ncap(A,T):
 axial=frozenset(v for v in A if any(abs(v[0]-w[0])+abs(v[1]-w[1])==1 for w in A))
 if not axial:return 0
 Z=add(axial,box(5))-add(T,box(2))
 return min([len(add(Z,box(1)))//9]+[len({((x-i)//3,(y-j)//3) for x,y in Z}) for i,j in product(range(3),repeat=2)])
def nonshort(A):return not (len(A)<=3 and (len(A)==1 or all(abs(a[0]-b[0])==abs(a[1]-b[1]) for a in A for b in A)))
def test(A):
 cap=16 if len(A)==5 and canon(A)==canon({(i,i) for i in range(5)}) else 4*len(A)
 root=add(A,box(3));base=alpha*len(A)-len(root)-R(cap,6)-R(13*ncap(A,A),60)
 stat=Counter();left=[]
 # Every direct pair contributes at least 91/15 beyond the root envelope.
 if base+R(91,15)>=0:return dict(A=sorted(A),base=str(base),stats={'envelope_all':1},residuals=[])
 B0=add(A,box(1))-A
 cand=set()
 for T,C in orients:
  for a in A:
   for b in T:
    for dx,dy in box(2)-box(1):
     v=(a[0]-b[0]+dx,a[1]-b[1]+dy);P=add(T,{v});W=add(C,{v});B=pban(P,W)
     if min(dist(x,y) for x in A for y in P)!=2 or P&B0 or A&B:continue
     if raw_known(P,A|P)>=Q*4//3:continue
     cand.add((P,B))
 cand=sorted(cand,key=lambda t:(sorted(t[0]),sorted(t[1])))
 stat['pair_placements']=len(cand)
 def evaluate(T,ps,B):
  stat['adverse_groups']+=1
  if erosion(bits(B)):stat['impossible_membership']+=1;return
  # Known lower resource for all group and every attached pair; no double use.
  target=R(cap+8*len(ps),6)+R(13*ncap(A,T),60)
  U0=footprint(T);sig=alpha*len(T)-len(U0)
  if sig>=target:stat['intrinsic_paid']+=1;return
  U=[sorted(U0)]+[sorted(footprint(P)) for P in ps]
  group=[T]+list(ps);a=[[sum(u in fp(v) for v in P) for u in us] for P,us in zip(group,U)]
  cnt=[[sum(u in fp(v) for v in T-P) for u in us] for P,us in zip(group,U)]
  base=[int(Q*(alpha*len(P)-len(us)))+sum(Q*b//(aa+b) for aa,b in zip(aa0,bb0)) for P,us,aa0,bb0 in zip(group,U,a,cnt)]
  lim=[int(Q*target)]+[Q*4//3]*len(ps);assert R(lim[0],Q)==target
  if any(x>=y for x,y in zip(base,lim)):stat['known_paid']+=1;return
  H=sorted(add(T,box(2))-U0);Z=sorted(add(H,F)-T-B)
  hit=[sum(1<<j for j,u in enumerate(H) if u in fp(z)) for z in Z]
  om=[[tuple(i for i,u in enumerate(us) if u in fp(z)) for z in Z] for us in U]
  rows=[[i for i,h in enumerate(hit) if h>>j&1] for j in range(len(H))]
  seen=set()
  def inc(i):return [sum(Q*a[k][j]//((a[k][j]+cnt[k][j])*(a[k][j]+cnt[k][j]+1)) for j in om[k][i]) for k in range(len(U))]
  def dfs(rem,cost,J):
   if any(x>=y for x,y in zip(cost,lim)) or J in seen:return None
   seen.add(J)
   if not rem:return J,cost
   def opts(j):
    out=[]
    for i in rows[j]:
     v=inc(i);n=[x+y for x,y in zip(cost,v)]
     if all(x<y for x,y in zip(n,lim)):out.append((sum(v),i,n))
    return out
   for _,i,n in sorted(min((opts(j) for j in ids(rem)),key=len)):
    for k in range(len(U)):
     for j in om[k][i]:cnt[k][j]+=1
    t=dfs(rem&~hit[i],n,J|1<<i)
    for k in range(len(U)):
     for j in om[k][i]:cnt[k][j]-=1
    if t is not None:return t
   return None
  ans=dfs((1<<len(H))-1,base,0);stat['hole_nodes']+=len(seen)
  if ans is None:stat['joint_paid']+=1
  else:
   J,c=ans;X=frozenset(Z[i] for i in ids(J));assert set(H)<=add(X,F)
   assert [raw_known(P,T|X) for P in group]==c
   stat['relaxed']+=1
   left.append(dict(A=sorted(A),pairs=[sorted(P) for P in ps],group=sorted(T),witness=sorted(X),raw=[str(R(x,Q)) for x in c],target=str(target)))
 def grow(start,T,ps,B,U):
  # All future pair branches have positive envelope spare. Use generic
  # singleton bound here, since it is monotone safe across extensions.
  env=alpha*len(T)-len(U)-R(cap+8*len(ps),6)-R(13*ncap(A,A),60)
  if env>=0:stat['envelope_prefix']+=1;return
  if ps:evaluate(T,ps,B)
  for j in range(start,len(cand)):
   P,D=cand[j]
   if P&B or T&D or any(min(dist(x,y) for x in P for y in R0)<3 for R0 in ps):continue
   T1=T|P
   if any(raw_known(R0,T1)>=Q*4//3 for R0 in ps+(P,)):continue
   grow(j+1,T1,ps+(P,),B|D,U|footprint(P))
 grow(0,A,(),B0,root)
 return dict(A=sorted(A),base=str(base),stats=dict(stat),residuals=left)
S={((0,0),)};out=[]
for n in range(1,6):
 for t in sorted(S):
  A=frozenset(t)
  if not nonshort(A):continue
  r=test(A);out.append(r)
  if r['stats'].get('adverse_groups'):print(r['A'],r['stats'],len(r['residuals']),flush=True)
 S={canon(frozenset(t)|{z}) for t in S for z in add(frozenset(t),box(1))-frozenset(t)}
assert len(out)==121
result=dict(status='PASS',scope='all small nonshort root atoms with zero original leaves, any assigned independent bad-pair direct branches',rows=out,counts=dict(sum((Counter(r['stats']) for r in out),Counter())),residuals=sum(len(r['residuals']) for r in out))
Path('k6-small-direct-star-closure.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
print({k:v for k,v in result.items() if k!='rows'},flush=True)
