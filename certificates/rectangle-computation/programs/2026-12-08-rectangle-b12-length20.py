"""Coupled paid two-strip paths from at least one actual endpoint per strip.
Unknown corners remain wildcards, but strip paths and core receivers are coupled.
Every omitted endpoint constraint is a relaxation only.
"""
from pathlib import Path
import numpy as np,struct,zlib,json,hashlib
from collections import defaultdict,deque,Counter
from itertools import product
from functools import lru_cache
K=19683;rev=lambda k:(k%K)*K+k//K
raw=Path('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677'
D=dict(struct.iter_unpack('<QB',zlib.decompress(raw)))
E=lambda k:D.get(rev(k),0)-D.get(k,0)
P=[tuple((k//3**i)%3 for i in range(8,-1,-1)) for k in range(K)]
V=[tuple(p[i]+(p[i-1] if i else 0)+(p[i+1] if i<8 else 0) for i in range(9)) for p in P]
@lru_cache(maxsize=60000)
def edges(k,cap):
 a,b=divmod(k,K);z=[P[a][i]+V[b][i] for i in range(9)];out=[]
 for g in range(3):
  zz=z[:];zz[8]+=g
  lo=[max(0,2-v) for v in zz]
  w=P[b][0]+sum(max(0,v-2) for v in zz)
  wmax=(cap+2-E(k)+4)//2
  if w>wmax:continue
  def dfs(i,p,rem,inc):
   if i==9:
    k2=b*K+p;cost=2*(w+inc-1)+E(k)-E(k2)
    assert cost>=0
    if cost<=cap:out.append((k2,g,cost))
    return
   for x in range(lo[i],min(2,lo[i]+rem)+1):
    q=x-lo[i];dfs(i+1,3*p+x,rem-q,inc+q)
  dfs(0,0,wmax-w,0)
 return tuple(out)
@lru_cache(maxsize=256)
def graph(root,cap,back):
 # Exact bounded directed reachability from one physical inward root.
 ds={root:0};q=[deque() for _ in range(cap+1)];q[0].append(root)
 A=defaultdict(set)
 for c in range(cap+1):
  while q[c]:
   u=q[c].popleft()
   if ds[u]!=c:continue
   for v,g,z in edges(u,cap-c):
    if back:A[rev(v)].add((rev(u),g,z))
    else:A[u].add((v,g,z))
    if c+z<ds.get(v,cap+1):ds[v]=c+z;q[c+z].append(v)
 nodes=set(map(rev,ds)) if back else set(ds)
 return nodes,{u:tuple(sorted(v)) for u,v in A.items()}
def strip(l,r,cap):
 assert l>=0 or r>=0
 if l>=0:
  nodes,A=graph(l,cap,False)
  if r>=0:
   rr,AA=graph(r,cap,True)
   nodes=nodes&rr
   A={u:tuple((v,g,z) for v,g,z in A.get(u,()) if (v,g,z) in AA.get(u,())) for u in nodes}
  ini={l} & nodes
 else:
  nodes,A=graph(r,cap,True);ini=nodes
 end={rev(r)}&nodes if r>=0 else nodes
 return nodes,A,ini,end
def finite_prefix(A,ini,d,cap):
 f={u:0 for u in ini}
 for _ in range(d):
  nxt={}
  for u,c in f.items():
   for v,g,z in A.get(u,()):
    if c+z<=cap:nxt[v]=min(nxt.get(v,cap+1),c+z)
  f=nxt
 return f
def finite_tail(A,end,d,cap):
 B=defaultdict(set)
 for u,ee in A.items():
  for v,g,z in ee:B[v].add((u,g,z))
 return finite_prefix(B,end,d,cap)
@lru_cache(maxsize=200000)
def core_next(h,prev,cur,x,y,cap):
 # x,y are the actual two strip innermost receiver-neighbor weights.
 z=[prev[i]+cur[i]+(cur[i-1] if i else x)+(cur[i+1] if i+1<h else y) for i in range(h)]
 lo=[max(0,2-v) for v in z]
 base=2*sum(max(0,v-2) for v in z)
 if base>cap:return ()
 out=[]
 def dfs(i,a,c):
  if i==h:out.append((tuple(a),c));return
  for v in range(lo[i],3):
   cost=c+2*(v-lo[i])
   if cost>cap:break
   dfs(i+1,a+[v],cost)
 dfs(0,[],base)
 return tuple(out)
def solve(m,a,b,r,s):
 lt,lb,c,rt,rb,d,_,_=s;cap=12-c-d;h=m-18;shift=b-a
 T,TA,ti,te=strip(lt,rt,cap);U,UA,ui,ue=strip(lb,rb,cap)
 ti=finite_prefix(TA,ti,shift,cap);ue=finite_tail(UA,ue,shift,cap)
 phase=(r-m-shift)%5
 # A whole path with common length zero is allowed as a separate outcome.
 zero=phase==0 and any(u in te and v in ue and c0+ue[v]<=cap for u,c0 in ti.items() for v in ui)
 # At first common step initial previous and current core profiles
 # unconstrained. Generate only after exact ghosts and edge choices.
 C=list(product(range(3),repeat=h));cur_by=defaultdict(list)
 for g in C:cur_by[g[0],g[-1]].append(g)
 seen=set();front=set();checks=0
 for u,c0 in ti.items():
  x=P[u%K][-1]
  for v in ui:
   y=P[v%K][-1]
   for u2,g,pay in TA.get(u,()):
    for v2,j,qay in UA.get(v,()):
     left=cap-c0-pay-qay
     if left<0:continue
     for cur in cur_by[g,j]:
      for prev in C:
       for nxt,z in core_next(h,prev,cur,x,y,left):
        front.add((u2,v2,cur,nxt,c0+pay+qay+z,1%5))
       checks+=1
 if len(front)>1000000:return dict(unknown='resource',graph=[len(T),len(U)],front=len(front))
 initial=len(front);steps=[];accepted=[];history={};length=1
 while front:
  state=frozenset(front)
  if state in history:
   repeat=(history[state],length);break
  history[state]=length
  seen|=front;steps.append(len(front))
  for u,v,p,g,c0,j in front:
   if j==phase and u in te and v in ue and c0+ue[v]<=cap:
    accepted.append(length);break
  nxt=set()
  for u,v,p,g,c0,j in front:
   x=P[u%K][-1];y=P[v%K][-1]
   for u2,gt,pay in TA.get(u,()):
    if gt!=g[0]:continue
    for v2,gb,qay in UA.get(v,()):
     left=cap-c0-pay-qay
     if gb!=g[-1] or left<0:continue
     for h2,z in core_next(h,p,g,x,y,left):
      nxt.add((u2,v2,g,h2,c0+pay+qay+z,(j+1)%5))
     checks+=1
  front=nxt;length+=1
  if len(seen)+len(front)>1000000 or sum(len(k) for k in history)>2000000:return dict(unknown='resource',graph=[len(T),len(U)],front=len(front),seen=len(seen))
 return dict(zero=zero,positive=bool(accepted),accepted=accepted,repeat=repeat if front else None,graph=[len(T),len(U)],initial=initial,seen=len(seen),layers=steps,checks=checks,cap=cap)
if __name__=='__main__':
 cfg={20:(0,2,3)}
 allres=json.loads(Path('rectangle-b12-survivors.json').read_bytes());out={}
 for m,(a,b,r) in cfg.items():
  rows=[]
  for i,s in enumerate(allres[str(m)]):
   q=solve(m,a,b,r,s);rows.append(q)
   print('COUPLED',m,i,s,q,flush=True)
  out[m]=rows
  print('SUMMARY',m,Counter('UNKNOWN' if 'unknown'in x else (x['zero'],x['positive']) for x in rows),flush=True)
 Path('rectangle-b12-length20.json').write_text(json.dumps(out,indent=2))

