"""K6: complete derived finite whole-G2 complement of 17 short residuals.
The previous exact induced-path theorem supplies the diameter bound; it is
not an arbitrary size ladder. Enumerate all actual connected extensions
under the original underpayment inequality. Pay whole component with
the SAME original leaf charge and all assigned deficient singleton debts.
"""
from pathlib import Path
from fractions import Fraction as R
from collections import Counter
import hashlib,json
src=Path('k6-underpaid-path-obstruction.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='887df94b805afdc8516480419bf22956cb5d4dc4f58c717bd80a7956c346f026'
exec(compile(src.read_text(encoding='utf-8').split('\nout=[]')[0],str(src),'exec'))
data=load('k6-underpaid-path-obstruction.json','debf1d663bd501d4366decdffb77e7b061ee2d589b48c7d6203e10f81aeaca45')
assert data['summary']=={'bounded_G2_if_underpaid':17,'relaxed_far_path':2}
B1=box(1);B2=box(2);B4=box(4);B5=box(5)
from functools import lru_cache
fp=lru_cache(None)(fp)
W=121
@lru_cache(None)
def bit(z):
 x,y=z;assert -54<=x<=54 and -54<=y<=54;return 1<<((y+60)*W+x+60)
def bits(A):return sum(bit(z) for z in A)
def erosion(A):
 b=bits(A);e=b
 for x,y in F:
  d=x+W*y;e&=(b>>d) if d>=0 else (b<<-d)
  if not e:return False
 return True

def singleton_cap(G):
 axial=frozenset(v for v in G if any(abs(v[0]-w[0])+abs(v[1]-w[1])==1 for w in G))
 if not axial:return 0
 Z=add(axial,B5)-add(G,B2)
 return min([len(add(Z,B1))//9]+[len({((x-i)//3,(y-j)//3) for x,y in Z}) for i,j in product(range(3),repeat=2)])
def test(P,contacts):
 B=add(P,B1)-P
 if contacts is not None:B|=add(P,B2)-add(P,B1)-contacts
 UP=sorted(add(P,F));n=len(P);a=[sum(u in fp(v) for v in P) for u in UP];cnt=[0]*len(UP)
 sigP=alpha*n-len(UP);limitP=int(Q*R(2*n,3));baseP=int(Q*sigP)
 Z=sorted(add(P,B4)-P-B);ix={z:i for i,z in enumerate(Z)}
 om=[tuple(j for j,u in enumerate(UP) if u in fp(z)) for z in Z]
 nb=[sum(1<<j for j,y in enumerate(Z) if i!=j and d(z,y)<=2) for i,z in enumerate(Z)]
 first=sum(1<<i for i,z in enumerate(Z) if min(d(z,v) for v in P)<=2)
 def incP(i):return sum(Q*a[k]//((a[k]+cnt[k])*(a[k]+cnt[k]+1)) for k in om[i])
 stat=Counter();seen=set();bad=[];hist=Counter()
 # Same proof for every actual whole G2; no dependence on local optimality.
 def evaluate(J,costP):
  stat['whole_candidates']+=1
  G=P|frozenset(Z[i] for i in ids(J));N=len(G)
  hist[N]+=1
  if contacts is not None and not J:
   # The two-atom whole G2 is already settled, without the proper-pair route.
   stat['old_whole_pair']+=1;return
  # Exact whole G2 membership is stronger than old whole G1 bans.
  ban0=add(G,B2)-G
  assert not ban0&G and not B&G
  ban0|=B
  if erosion(ban0):
   stat['impossible_membership']+=1;return
  UG=sorted(add(G,F));sigmaG=alpha*N-len(UG)
  qN=singleton_cap(G);target=R(2*N,3)+R(13*qN,60)
  if sigmaG>=target:
   stat['intrinsic_paid']+=1;return
  H=sorted(add(G,B2)-set(UG));X=sorted(add(H,F)-G-ban0)
  ag=[sum(u in fp(v) for v in G) for u in UG];cg=[0]*len(UG)
  cp=cnt.copy()
  ig={u:i for i,u in enumerate(UG)};ip={u:i for i,u in enumerate(UP)};ih={u:i for i,u in enumerate(H)}
  og=[tuple(sorted(ig[u] for u in fp(z) if u in ig)) for z in X]
  op=[tuple(sorted(ip[u] for u in fp(z) if u in ip)) for z in X]
  hit=[sum(1<<ih[u] for u in fp(z) if u in ih) for z in X]
  rows=[[i for i in range(len(X)) if hit[i]>>j&1] for j in range(len(H))]
  limG=int(Q*(target-sigmaG));local=set()
  assert R(limG,Q)==target-sigmaG
  def inc(A,C,O):return sum(Q*A[k]//((A[k]+C[k])*(A[k]+C[k]+1)) for k in O)
  def dfs(rem,pcredit,gcredit,M):
   stat['hole_nodes']+=1
   if pcredit>=limitP or gcredit>=limG or M in local:return None
   local.add(M)
   if not rem:return M,pcredit,gcredit
   def opts(j):
    out=[]
    for i in rows[j]:
     v=inc(a,cp,op[i]);w=inc(ag,cg,og[i])
     if pcredit+v<limitP and gcredit+w<limG:out.append((v,w,i))
    return out
   rr=min((opts(j) for j in ids(rem)),key=len)
   for v,w,i in sorted(rr,key=lambda v:(v[0]+v[1],-v[2])):
    for k in op[i]:cp[k]+=1
    for k in og[i]:cg[k]+=1
    ans=dfs(rem&~hit[i],pcredit+v,gcredit+w,M|1<<i)
    for k in op[i]:cp[k]-=1
    for k in og[i]:cg[k]-=1
    if ans is not None:return ans
   return None
  ans=dfs((1<<len(H))-1,costP,0,0)
  if ans is None:
   stat['joint_holes_paid']+=1;return
  M,pcredit,gcredit=ans;W=frozenset(X[i] for i in ids(M))
  assert set(H)<=add(W,F)
  bp=Counter(u for v in (G-P)|W for u in fp(v))
  bg=Counter(u for v in W for u in fp(v))
  rP=sigP+sum(R(bp[u],a[i]+bp[u]) for i,u in enumerate(UP))
  rG=sigmaG+sum(R(bg[u],ag[i]+bg[u]) for i,u in enumerate(UG))
  assert rP==R(pcredit,Q)<R(2*n,3) and rG==sigmaG+R(gcredit,Q)<target
  stat['relaxed']+=1
  bad.append(dict(G=sorted(G),witness=sorted(W),sP=str(rP),sG=str(rG),demand=str(target),singleton_cap=qN))
 def grow(J,front,cost):
  stat['growth_nodes']+=1
  if J in seen or cost>=limitP:return
  seen.add(J)
  evaluate(J,cost)
  for i in reversed(list(ids(front&~J))):
   e=incP(i)
   if cost+e>=limitP:continue
   for k in om[i]:cnt[k]+=1
   grow(J|1<<i,front|nb[i],cost+e)
   for k in om[i]:cnt[k]-=1
 grow(0,first,baseP)
 assert stat['whole_candidates']==sum(hist.values())
 assert stat['whole_candidates']==sum(stat[k] for k in ('old_whole_pair','impossible_membership','intrinsic_paid','joint_holes_paid','relaxed'))
 return dict(P=sorted(P),kind='star' if contacts is None else 'pair',stats=dict(stat),sizes=dict(hist),residuals=bad)
out=[]
for row in data['rows']:
 if row['result']!='bounded_G2_if_underpaid':continue
 P=frozenset(map(tuple,row['P']));C=None if row['contacts'] is None else frozenset(map(tuple,row['contacts']))
 r=test(P,C);out.append(r);print({k:v for k,v in r.items() if k!='residuals'},flush=True)
 # Durable job output: exact completed shape only; final receipt requires all17.
 Path('k6-bounded-underpaid-components-replay-progress.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
result=dict(status='PASS',scope='complete derived bounded whole-G2 complement of 17 short residuals; same leaf assignment and assigned singleton debt; relaxed survivors not actual countercovers',rows=out,paid_shapes=sum(not r['residuals'] for r in out),remaining_shapes=sum(bool(r['residuals']) for r in out),totals=dict(sum((Counter(r['stats']) for r in out),Counter())))
assert len(out)==17
Path('k6-bounded-underpaid-components-replay-recomputed.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
print({k:v for k,v in result.items() if k!='rows'},flush=True)
