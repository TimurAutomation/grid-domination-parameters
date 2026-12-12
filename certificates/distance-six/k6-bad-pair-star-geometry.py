"""Exact geometry of independent unpaid pair blocks and tree absorption.
All original actual G1 membership and weak contact constraints literal.
"""
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as R
import runpy,hashlib,json
src=Path('atom-pairs.py')
data=Path('weak-pair-data.json')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='28a0e6568f2a3b7080852baf61e71c4d32e9da41fc485f5f25c10bcd54592c2d'
assert hashlib.sha256(data.read_bytes()).hexdigest()=='2d4b42491a4b1895538684413d16fe0c7fa94ef61b1f2911aed763be0ce5f48a'
m=runpy.run_path(str(src))
F,add,box,fp,alpha,Q,dist=(m[k] for k in ('F','add','box','fp','alpha','Q','dist'))
d=json.loads(data.read_bytes())
types=[frozenset({(0,0),v}) for v in ((1,2),(2,2))]
W={P:frozenset(tuple(r['z']) for r in d['rows'] if not r['paid'] and frozenset(map(tuple,r['P']))==P) for P in types}
def norm(P,W):
 x=min(a for a,b in P);y=min(b for a,b in P);return add(P,{(-x,-y)}),add(W,{(-x,-y)})
orients=set()
for P in types:
 for f,s,t in product((0,1),(-1,1),(-1,1)):
  def tr(A):return frozenset((s*(y if f else x),t*(x if f else y)) for x,y in A)
  orients.add(norm(tr(P),tr(W[P])))
def ban(P,W):return (add(P,box(1))-P)|(add(P,box(2))-add(P,box(1))-W)
cases=set()
for P in types:
 B=ban(P,W[P])
 for A,C in orients:
  for a in P:
   for b in A:
    for dx,dy in box(2)-box(1):
     v=(a[0]-b[0]+dx,a[1]-b[1]+dy);G=add(A,{v});D=add(C,{v})
     if min(dist(x,y) for x in P for y in G)!=2:continue
     if G&B or P&ban(G,D):continue
     cases.add((P,G,B|ban(G,D)))
assert len(cases)==124
stat=Counter();left=[]
def ids(M):
 while M:
  b=M&-M;M-=b;yield b.bit_length()-1
for P,G,B in sorted(cases,key=lambda t:(sorted(t[0]),sorted(t[1]),sorted(t[2]))):
 T=P|G;H=sorted(add(T,box(2))-add(T,F));Z=sorted(add(H,F)-B-T)
 U=[sorted(add(A,F)) for A in (P,G)];a=[[sum(u in fp(v) for v in A) for u in us] for A,us in zip((P,G),U)]
 cnt=[[sum(u in fp(v) for v in T-A) for u in us] for A,us in zip((P,G),U)]
 base=[int(Q*(alpha*2-len(us)))+sum(Q*b//(aa+b) for aa,b in zip(aa0,bb0)) for us,aa0,bb0 in zip(U,a,cnt)]
 lim=Q*4//3
 if max(base)>=lim:stat['known_paid']+=1;continue
 hit=[sum(1<<j for j,u in enumerate(H) if u in fp(z)) for z in Z]
 om=[[tuple(i for i,u in enumerate(us) if u in fp(z)) for z in Z] for us in U]
 rows=[[i for i,h in enumerate(hit) if h>>j&1] for j in range(len(H))]
 seen=set()
 def inc(i):return [sum(Q*a[k][j]//((a[k][j]+cnt[k][j])*(a[k][j]+cnt[k][j]+1)) for j in om[k][i]) for k in range(2)]
 def dfs(rem,cost,J):
  if max(cost)>=lim or J in seen:return None
  seen.add(J)
  if not rem:return J,cost
  def opts(j):
   out=[]
   for i in rows[j]:
    c=inc(i);n=[x+y for x,y in zip(cost,c)]
    if max(n)<lim:out.append((sum(c),i,n))
   return out
  for _,i,n in sorted(min((opts(j) for j in ids(rem)),key=len)):
   for k in range(2):
    for j in om[k][i]:cnt[k][j]+=1
   t=dfs(rem&~hit[i],n,J|1<<i)
   for k in range(2):
    for j in om[k][i]:cnt[k][j]-=1
   if t is not None:return t
  return None
 ans=dfs((1<<len(H))-1,base,0);stat['nodes']+=len(seen)
 if ans is None:stat['joint_paid']+=1
 else:
  stat['relaxed']+=1
  left.append((sorted(P),sorted(G),[str(R(c,Q)) for c in ans[1]]))
assert stat['joint_paid']==124 and not left
square=box(3);budget=R(293,15);increments={}
for l in (1,2,3):
 vals=[];vals2=[]
 for s in (-1,1):
  P=frozenset((i,s*i) for i in range(l))
  for z in add(box(2),frozenset((-x,-y) for x,y in P)):
   B=add(P,{z})
   if min(max(abs(x),abs(y)) for x,y in B)!=2:continue
   vals.append(len(add(B,F)-square));vals2.append(len(add(B,box(3))-square))
 increments[str(l)]=[max(vals),max(vals2)]
assert increments=={'1':[15,24],'2':[30,37],'3':[46,50]}
pi={}
for v in ((1,2),(2,2)):
 vals=[]
 for f,s,t in product((0,1),(-1,1),(-1,1)):
  P=frozenset({(0,0),(s*(v[1] if f else v[0]),t*(v[0] if f else v[1]))})
  for z in add(box(2),frozenset((-x,-y) for x,y in P)):
   B=add(P,{z})
   if min(max(abs(x),abs(y)) for x,y in B)!=2:continue
   vals.append(len(add(B,F)-square))
 pi[str(v)]=max(vals)
assert list(pi.values())==[32,33]
out=dict(status='PASS',scope='actual unpaid proper-pair blocks independent; exact closed-square star branch increments',adjacent_cases=len(cases),stats=dict(stat),short_shell_square_increments=increments,pair_shell_increments=pi)
Path('k6-bad-pair-star-geometry-recomputed.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print(out,flush=True)
