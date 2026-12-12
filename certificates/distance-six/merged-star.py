"""Complete derived finite complement of small merged star anchors.
Every branch has strictly positive closed-envelope spare. All unpaid pair
branches are pairwise G2-separated, and their original weak contacts and
exact known raw budgets constrain common selected geometry.
"""
from pathlib import Path
import hashlib,json
src=Path(__file__).with_name('small-direct-star.py')
# Use only the definitions, not its execution. Native input pin covers bytes.
exec(compile(src.read_text(encoding='utf-8').split('\ndef test(A):')[0],str(src),'exec'))
from collections import defaultdict
beta=R(293,15);pairlim=Q*4//3
B1=box(1);B2=box(2);B3=box(3);D2=B2-B1
@lru_cache(maxsize=50000)
def pairbank(A):
 out=set()
 B0=add(A,B1)-A
 for T,C in orients:
  shifts={(a[0]-b[0]+dx,a[1]-b[1]+dy) for a in A for b in T for dx,dy in D2}
  for v in shifts:
   P=add(T,{v});W=add(C,{v});B=pban(P,W)
   if min(dist(x,y) for x in A for y in P)!=2 or P&B0 or A&B:continue
   if raw_known(P,A|P)>=pairlim:continue
   out.add((P,B))
 return tuple(sorted(out,key=lambda t:(sorted(t[0]),sorted(t[1]))))
def leaves(A):
 out=set()
 for l,s in product(range(1,4),(-1,1)):
  T=frozenset((i,s*i) for i in range(l))
  for v in {(a[0]-b[0]+dx,a[1]-b[1]+dy) for a in A for b in T for dx,dy in D2}:
   B=add(T,{v})
   if min(dist(x,y) for x in A for y in B)==2:out.add(B)
 return sorted(out,key=lambda b:(len(b),sorted(b)))
def evaluate(A,T,ps,B,cap,stat,left):
 stat['adverse_groups']+=1
 if erosion(bits(B)):stat['impossible_membership']+=1;return
 target=R(cap,6)+R(13*ncap(A,T),60)
 U0=footprint(T);sig=alpha*len(T)-len(U0)
 if sig>=target:stat['intrinsic_paid']+=1;return
 group=[T]+list(ps);U=[sorted(U0)]+[sorted(footprint(P)) for P in ps]
 a=[[sum(u in fp(v) for v in P) for u in us] for P,us in zip(group,U)]
 cnt=[[sum(u in fp(v) for v in T-P) for u in us] for P,us in zip(group,U)]
 base=[int(Q*(alpha*len(P)-len(us)))+sum(Q*b//(aa+b) for aa,b in zip(aa0,bb0)) for P,us,aa0,bb0 in zip(group,U,a,cnt)]
 lim=[int(Q*target)]+[pairlim]*len(ps);assert R(lim[0],Q)==target
 if any(x>=y for x,y in zip(base,lim)):stat['known_paid']+=1;return
 H=sorted(add(T,B2)-U0);Z=sorted(add(H,F)-T-B)
 idx=[{u:i for i,u in enumerate(us)} for us in U];ih={u:i for i,u in enumerate(H)}
 hit=[sum(1<<ih[u] for u in fp(z) if u in ih) for z in Z]
 om=[[tuple(idx[k][u] for u in fp(z) if u in idx[k]) for z in Z] for k in range(len(U))]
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
  left.append(dict(A=sorted(A),pairs=[sorted(P) for P in ps],group=sorted(T),witness=sorted(X),raw=[str(R(x,Q)) for x in c],target=str(target),cap=cap))
def test(A):
 cap0=16 if len(A)==5 and canon(A)==canon({(i,i) for i in range(5)}) else 4*len(A)
 root=add(A,B3);B0=add(A,B1)-A;debt=R(13*ncap(A,A),60)
 base=alpha*len(A)-len(root)-R(cap0,6)-debt
 stat=Counter();left=[]
 # At least one bad pair, so a direct branch or decorated leaf contributes
 # >=24/15 spare even in the worst singleton leaf.
 if base+R(24,15)>=0:return dict(A=sorted(A),base=str(base),stats={'envelope_all':1},residuals=[])
 branches=[]
 def put(L,ps,T,B,U):
  cap=(4*len(L) if L else 0)+8*len(ps)
  assert len(T)==(len(L) if L else 0)+2*len(ps)
  spare=alpha*len(T)-R(cap,6)-len(U-root)
  assert spare>0
  if base+spare>=0:return
  branches.append(dict(L=L,ps=ps,T=T,B=B,U=U,cap=cap,spare=spare))
 for P,B in pairbank(A):put(None,(P,),P,B,footprint(P))
 for L in leaves(A):
  BL=add(L,B1)-L
  put(L,(),L,BL,footprint(L))
  closed=add(L,B3)
  # Assign a pair touching root directly. Every other pair attached to a
  # leaf has distance >=3 from root and can be assigned to any one leaf.
  cand=[(P,B) for P,B in pairbank(L) if min(dist(x,y) for x in A for y in P)>=3 and not (P&B0 or A&B) and raw_known(P,A|L|P)<pairlim]
  def grow(start,T,ps,B,U):
   if ps:
    spare=alpha*len(T)-R(4*len(L)+8*len(ps),6)-len(U-root)
    assert spare>0
    if base+spare>=0:return
    put(L,ps,T,B,U)
   for i in range(start,len(cand)):
    P,D=cand[i]
    if P&B or T&D or any(min(dist(x,y) for x in P for y in P0)<3 for P0 in ps):continue
    T1=T|P
    if any(raw_known(P0,A|T1)>=pairlim for P0 in ps+(P,)):continue
    grow(i+1,T1,ps+(P,),B|D,U|footprint(P))
  grow(0,L,(),BL,closed)
 stat['branches']=len(branches);stat['decorated']=sum(bool(b['L']) and bool(b['ps']) for b in branches)
 # Physical branch conflict masks via inverted indices. All future branch
 # increments relative to common root square are strictly positive.
 branches.sort(key=lambda b:(not bool(b['ps']),-b['spare'],sorted(b['T']),sorted(b['B'])))
 selidx=defaultdict(int);banidx=defaultdict(int);pairidx=defaultdict(int);leafidx=defaultdict(int)
 for i,b in enumerate(branches):
  bit0=1<<i
  for z in b['T']:selidx[z]|=bit0
  for z in b['B']:banidx[z]|=bit0
  for p in b['ps']:
   for z in p:pairidx[z]|=bit0
  for z in b['L'] or ():leafidx[z]|=bit0
 conf=[];near=[]
 for i,b in enumerate(branches):
  c=1<<i;n=0
  for z in b['T']:c|=selidx[z]|banidx[z]
  for z in b['B']:c|=selidx[z]
  for p in b['ps']:
   for z in add(p,B2):c|=pairidx[z]
  if b['L']:
   for z in add(b['L'],B2):n|=leafidx[z]
  conf.append(c);near.append(n)
 allpairs=sum(1<<i for i,b in enumerate(branches) if b['ps'])
 allleaves=sum(1<<i for i,b in enumerate(branches) if b['L'])
 def search(M,T,ps,B,U,cap,nleaf,ln,tri):
  stat['growth_nodes']+=1
  if alpha*len(T)-len(U)-R(cap,6)-debt>=0:stat['envelope_prefix']+=1;return
  if ps and nleaf:evaluate(A,T,ps,B,cap,stat,left)
  if not ps and not M&allpairs:return
  if not nleaf and not M&allleaves:return
  while M:
   b0=M&-M;M-=b0;i=b0.bit_length()-1;b=branches[i];L=b['L']
   if L and (tri or (nleaf>=2 and ln>>i&1)):continue
   T1=T|b['T'];U1=U|b['U'];cap1=cap+b['cap']
   if alpha*len(T1)-len(U1)-R(cap1,6)-debt>=0:stat['envelope_child']+=1;continue
   ps1=ps+b['ps']
   if any(raw_known(P,T1)>=pairlim for P in ps1):stat['pair_known_paid']+=1;continue
   assert not T&b['T'] and not (b['T']&B or T&b['B'])
   tri1=tri or bool(L and nleaf==1 and ln>>i&1)
   N=M&~conf[i]
   if tri1:N&=~allleaves
   search(N,T1,ps1,B|b['B'],U1,cap1,nleaf+bool(L),ln|near[i],tri1)
 search((1<<len(branches))-1,A,(),B0,root,cap0,0,0,False)
 return dict(A=sorted(A),base=str(base),stats=dict(stat),residuals=left)
S={((0,0),)};out=[]
for n in range(1,6):
 for t in sorted(S):
  A=frozenset(t);r=test(A);out.append(r)
  if 'branches' in r['stats']:print('ROOT',r['A'],r['stats'],'residuals',len(r['residuals']),flush=True)
  Path('k6-small-merged-star-progress.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
 S={canon(frozenset(t)|{z}) for t in S for z in add(frozenset(t),B1)-frozenset(t)}
assert len(out)==124 and sum('branches' in r['stats'] for r in out)==18
res=dict(status='PASS',scope='complete derived small merged-star complement, at least one original short leaf and one attached bad pair; all branch geometry and original raw debts',rows=out,counts=dict(sum((Counter(r['stats']) for r in out),Counter())),residuals=sum(len(r['residuals']) for r in out))
Path('merged-star-recomputed.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
print({k:v for k,v in res.items() if k!='rows'},flush=True)
