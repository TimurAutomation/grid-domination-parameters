"""Finite strict-domain collars from complete prior endpoint certificates.
Every actual strict cover has a reflected representative in the retained
disjunction. No assumption of existence of any relaxed endpoint."""
from pathlib import Path
import json,struct,hashlib,importlib.util
from collections import defaultdict,Counter
from itertools import product
from functools import lru_cache
K=19683;rev=lambda k:(k%K)*K+k//K
root=Path('evidence/rectangle-narrow-pair-proof-20261208/inputs')
def read(p):return list(struct.iter_unpack('<IIB',Path(p).read_bytes()))
C=[]
for t in range(3):
 H=defaultdict(list)
 for a,b,c in read(root/f'rectangle-narrow-corner-t{t}.bin'):H[a].append((b,c))
 C.append(H)
p=Path('programs/2026-12-08-rectangle-b12-coupled.py')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='a7afeda693ec39b88006adde1790db5946a23dec2a3f69f2356070244a00c24e'
spec=importlib.util.spec_from_file_location('paired',p);M=importlib.util.module_from_spec(spec);spec.loader.exec_module(M)
P=M.P
@lru_cache(maxsize=1024)
def paths(l,r,cap,n):
 if l==r==-1:return (None,)
 N,A,I,F=M.strip(l,r,cap)
 tail=[{u:0 for u in F}]
 for _ in range(n):
  q={}
  for u,ee in A.items():
   for v,g,z in ee:
    if v in tail[-1] and z+tail[-1][v]<=cap:q[u]=min(q.get(u,100),z+tail[-1][v])
  tail.append(q)
 out=[]
 def dfs(u,rem,c,ks,gs):
  if rem==0:
   if u in F:out.append((tuple(ks),tuple(gs),c))
   return
  for v,g,z in A.get(u,()):
   if c+z+tail[rem-1].get(v,100)<=cap:dfs(v,rem-1,c+z,ks+[v],gs+[g])
 for u in I:
  if tail[n].get(u,100)<=cap:dfs(u,n,0,[u],[])
 return tuple(out)
def fix(f,i,j,v,m,n):
 assert 0<=i<m and 0<=j<n,(i,j,m,n)
 k=i*n+j
 if k in f:return f[k]==v
 f[k]=v;return True
def horizontal(f,k,t,side,m,n):
 # pair outward from physical left/right corner into middle
 i0=0 if side<2 else m-1
 di=1 if side<2 else -1
 j0=0 if side%2==0 else n-1
 dj=1 if side%2==0 else -1
 for z,u in enumerate(divmod(k,K)):
  for d,v in enumerate(P[u]):
   if not fix(f,i0+di*d,j0+dj*(8+t+z),v,m,n):return False
 return True
def vertical(f,k,t,side,m,n):
 i0=0 if side<2 else m-1
 di=1 if side<2 else -1
 j0=0 if side%2==0 else n-1
 dj=1 if side%2==0 else -1
 for z,u in enumerate(divmod(k,K)):
  for d,v in enumerate(P[u]):
   if not fix(f,i0+di*(8+t+z),j0+dj*d,v,m,n):return False
 return True
def stripfix(f,path,t,bot,m,n):
 if path is None:return True
 ks,gs,c=path
 for j,k in enumerate(ks):
  for z,u in enumerate(divmod(k,K)):
   for d,v in enumerate(P[u]):
    if not fix(f,m-1-d if bot else d,8+t+j+z,v,m,n):return False
 for j,g in enumerate(gs):
  if not fix(f,m-10 if bot else 9,9+t+j,g,m,n):return False
 return True
def good(f,m,n):
 # exact actual receiver feasibility on partially fixed full grid
 for k,v in f.items():
  i,j=divmod(k,n);N=[k]
  if i:N.append(k-n)
  if i+1<m:N.append(k+n)
  if j:N.append(k-1)
  if j+1<n:N.append(k+1)
  if sum(f.get(z,2) for z in N)<2:return False
 return True
def endopts(x,y,a,b,c): # known original inward horizontal keys or wildcard
 # actual cheap corner T_t minima c_i; unknown high >=6.
 if x<0:
  for v,d in C[b][y]:
   if d+6<=c:yield (rev(v),v,6+d)
 elif y<0:
  for v,d in C[a][x]:
   if d+6<=c:yield (v,rev(v),6+d)
 else:
  D={v:d for v,d in C[b][y]}
  for v,d in C[a][x]:
   e=D.get(rev(v),100)
   if d+e<=c:yield (v,rev(v),d+e)
def solve(m,n,B,a,b,ss):
 ell=n-m;out=set();stats=Counter()
 # The perimeter bank prices are lower bounds; actual end charges can
 # exceed them. Enumerate cheap vertical interfaces with entire remaining
 # total budget, not by fixing each end to its recorded minimum.
 for s in ss:
  lt,lb,c,rt,rb,d,lx,ly=s
  cap=B-c-d
  if cap<0:continue
  top=paths(lt,rt,cap-ly,ell);bot=paths(lb,rb,cap-lx,ell)
  if not top or not bot:continue
  stats['path_surviving_tuples']+=1
  for A,Z in product(top,bot):
   paid=(A[2] if A else 0)+(Z[2] if Z else 0)
   if paid>cap:continue
   f={}
   if not stripfix(f,A,a,False,m,n) or not stripfix(f,Z,b,True,m,n):continue
   if not good(f,m,n):continue
   stats['paths']+=1
   # Known cheap horizontal keys retain the original one, not the
   # recovered expensive endpoint from a relaxed path.
   for v,w,c1 in endopts(lt,lb,a,b,B-d-paid):
    for x,y,d1 in endopts(rb,rt,a,b,B-c-paid):
     if max(c,c1)+max(d,d1)+paid>B:continue
     q=f.copy()
     # right end bank is rotated180, so x is BR and y TR.
     if not all(vertical(q,k,t,side,m,n) for k,t,side in ((v,a,0),(w,b,2),(x,a,3),(y,b,1))):continue
     # For the wholly unknown strip there are no horizontal fixed
     # profiles beyond any literal cheap corner keys.
     if not all(horizontal(q,k,t,side,m,n) for k,t,side in ((lt,a,0),(lb,b,2),(rt,b,1),(rb,a,3)) if k>=0):continue
     if not good(q,m,n):continue
     stats['consistent_collars']+=1
     out.add(tuple(sorted(q.items())))
 print('COLLARS',m,n,dict(stats),'unique',len(out),flush=True)
 return sorted(out),dict(stats)
prior=json.loads(Path('evidence/rectangle-b14-proof-20261208/inputs/rectangle-b14-proof.json').read_bytes())
cases=[tuple(x) for x in prior['remaining']]
ss14=json.loads(Path('rectangle-b14-survivors.json').read_bytes())
ss12=json.loads(Path('rectangle-b12-survivors.json').read_bytes())
out={}
for m,n in cases:
 B=12 if (m,n) in ((20,23),(21,21)) else 14
 a,b={20:(0,2),21:(1,2),22:(2,2)}[m]
 ss=(ss12 if B==12 else ss14)[str(m)]
 if ell:=n-m:
  if B==14 and ell>=b-a:
   rr=json.loads(Path(f'rectangle-b14-independent-{m}.json').read_bytes())
   allowed={tuple(z['s']) for z in rr if (ell in z['accepted'] if z['s'][0]==z['s'][3]==-1 or z['s'][1]==z['s'][4]==-1 else (ell==b-a and z['zero'] or ell-(b-a) in z['accepted']))}
   ss=[s for s in ss if tuple(s) in allowed]
  if (m,n)==(20,23):
   rr=json.loads(Path('rectangle-b12-length20.json').read_bytes())['20']
   ss=[s for s,z in zip(ss,rr) if ell-(b-a) in z['accepted']]
 print('CASE',m,n,len(ss),flush=True)
 q,z=solve(m,n,B,a,b,ss)
 out[f'{m}x{n}']=dict(B=B,a=a,b=b,stats=z,collars=q)
 Path('rectangle-final-nine-collars.json').write_text(json.dumps(out,separators=(',',':')))
