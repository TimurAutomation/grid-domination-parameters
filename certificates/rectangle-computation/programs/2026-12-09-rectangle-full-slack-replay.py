"""Independent replay: physical left-nullspace, multiset enumeration, and literal seed union.
No Smith decomposition, no producer imports, no floating-point lower or infeasibility."""
from pathlib import Path
from fractions import Fraction as F
from math import ceil,lcm
from itertools import product
from sympy import Matrix
import numpy as np
import json,hashlib,re
def load(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h
 return json.loads(p.read_bytes())
bank=load('evidence/rectangle-modular-demand-batch1-20261208/inputs/rectangle-modular-demand-batch.json','8d94ce3de04e15480b521a4a6164ed266621602e43776bc6c8c072f573278ff9')
old=load('evidence/rectangle-residue-close-20261209/inputs/rectangle-residue-close.json','08c9c720e1f40f56c6a2947941529594dc940778d40084d598d92d1477835c83')
new=load('evidence/rectangle-full-slack-lattice-20261209/inputs/rectangle-full-slack-lattice.json','ebe2e82106eb8a39cfe55bfb4d7d560b117815555c9bfe17810e63759bc1de12')
old={(r['m'],r['n']):{z['q']:z for z in r['rows']} for r in old['rows']}
new={(r['m'],r['n']):{z['q']:z for z in r['rows']} for r in new['rows']}
p=Path('demand-families-ALL-LENGTH-12-FAMILIES-20261208.md');assert hashlib.sha256(p.read_bytes()).hexdigest()=='6b51286e7c8001c98a066cbcce692ab3e023709de59f819b433e94eb8676eb09'
pars={(3,3):(1,5,11),(3,4):(7,9,26),(3,5):(14,5,18),(3,6):(27,3,13),(3,7):(12,1,5),(3,8):(9,4,23),(3,9):(23,9,58),(3,10):(88,36,259),(4,3):(19,10,28),(4,4):(13,7,26),(4,5):(27,7,32),(5,3):(1,3,10)}
seeds={(int(m),int(q)):[int(x) for x in s.split(',')] for m,q,s in re.findall(r'^- \((\d+),(\d+)\): ([\d, ]+)$',p.read_text(encoding='utf-8'),re.M)}
def prior(m,n,q):
 a,t,b=pars[m,q];s=seeds[m,q]
 if n<a:return s[n-1]
 k,r=divmod(n-a,t);return s[a+r-1]+k*b
def run(r):
 m,n,d=r['m'],r['n'],r['period'];N=m*n;I,J=r['I'],r['J'];K=[j for j in range(N) if j not in J]
 A=Matrix([[int(abs(i//n-j//n)+abs(i%n-j%n)<=1) for j in range(N)] for i in range(N)])
 av=np.array(A.tolist(),dtype=np.int64);M=A.extract(I,J)
 rho=F(r['rho']);y=list(map(F,r['dual']));Q=r['quotient'];D=Q['scale'];mods=Q['mods'];R=Matrix(Q['rows']);b=R*Matrix([1]*len(I))
 assert min(y)>=0 and sum(y)==rho and max(sum(y[i]*int(A[i,j]) for i in range(N)) for j in range(N))<=1
 assert I==[i for i in range(N) if y[i]>0] and J==[j for j in range(N) if sum(y[i]*int(A[i,j]) for i in range(N))==1]
 assert all(int((R*M)[i,j])%h==0 for i,h in enumerate(mods) for j in range(len(J)))
 assert all(int(b[i])*d%h==0 for i,h in enumerate(mods)) and d*rho==int(d*rho)
 def canon(t):return tuple(int(x)%h for x,h in zip(t,mods))
 def plus(a,b):return tuple((x+y)%h for x,y,h in zip(a,b,mods))
 def minus(a,b):return tuple((x-y)%h for x,y,h in zip(a,b,mods))
 zero=tuple(0 for h in mods);dist={tuple(a):v for a,v in Q['potential']};assert dist[zero]==0
 E=[Matrix([int(i==k) for i in range(len(I))]) for k in range(len(I))]+[-A.extract(I,[j]) for j in K]
 W=[int(D*y[i]) for i in I]+[int(D*(1-sum(y[i]*int(A[i,j]) for i in range(N)))) for j in K]
 G=[canon(-R*c) for c in E];assert min(W)>0
 gs={}
 for g,w in zip(G,W):gs[g]=min(gs.get(g,w),w)
 for g,w in gs.items():
  for a,v in dist.items():assert plus(a,g) in dist and dist[plus(a,g)]<=v+w
 def lower(q):return ceil(q*rho+F(dist[canon(q*b)],D))
 def literal(q,f,k):
  assert len(f)==N and all(isinstance(z,int) and z>=0 for z in f) and sum(f)==k and min(av@np.array(f,dtype=np.int64))>=q
 literal(d,r['ray'],int(d*rho))
 # Left-nullspace of physical incidence, computed directly, not Smith rows.
 Z=[]
 for z in M.T.nullspace():
  z=z*lcm(*(int(x.q) for x in z));assert z.T*M==Matrix.zeros(1,len(J)) and sum(z)==0
  Z.append(z)
 E0=[tuple(int((z.T*c)[0]) for z in Z) for c in E]
 # Multiset generation chooses next nonzero unit, not an assignment for each zero variable.
 order=sorted(range(len(W)),key=lambda i:(W[i],-sum(abs(x) for x in E0[i])))
 L=len(W);C=[W[i] for i in order];H=[G[i] for i in order];Z0=[E0[i] for i in order]
 lo=[[F(0)]*len(Z) for i in range(L+1)];hi=[[F(0)]*len(Z) for i in range(L+1)]
 for i in range(L-1,-1,-1):
  lo[i]=[min(lo[i+1][j],F(Z0[i][j],C[i])) for j in range(len(Z))]
  hi[i]=[max(hi[i+1][j],F(Z0[i][j],C[i])) for j in range(len(Z))]
 # Independent cost reachability using ordinary unbounded-coin recurrence.
 Bmax=max(int(D*(lower(q)-q*rho)) for q in r['unresolved'])
 possible=np.zeros((L+1,Bmax+1),dtype=bool);possible[:,0]=True
 for i in range(L-1,-1,-1):
  possible[i]=possible[i+1]
  w=C[i]
  for j in range(w,Bmax+1):possible[i,j]|=possible[i,j-w]
 def enum(q):
  B=int(D*(lower(q)-q*rho));patterns=[];nodes=0;counts=[0]*L
  def visit(i,b,g,z):
   nonlocal nodes
   nodes+=1
   if not possible[i,b] or dist.get(g,b+1)>b:return
   if any(-z[j]<b*lo[i][j] or -z[j]>b*hi[i][j] for j in range(len(Z))):return
   if b==0:
    if g==zero and not any(z):patterns.append(counts.copy())
    return
   for k in range(i,L):
    if C[k]>b:break
    j=order[k];counts[j]+=1
    visit(k,b-C[k],minus(g,H[k]),tuple(x+y for x,y in zip(z,Z0[k])))
    counts[j]-=1
  visit(0,B,canon(q*b),(0,)*len(Z))
  return patterns,nodes
 # Independent direct physical augmented row reduction; one or two original free coordinates.
 def feasible(q,pat):
  rhs=Matrix([q]*len(I))
  for c,v in zip(E,pat):rhs+=c*v
  B,piv=M.row_join(rhs).rref()
  if len(J) in piv:return False
  free=[j for j in range(len(J)) if j not in piv]
  den=lcm(*(int(x.q) for x in B));assert len(free)<=2
  W0=np.array([[int(B[i,j]*den) for j in free] for i in range(len(piv))],dtype=object).reshape(len(piv),len(free))
  val=np.array([int(B[i,-1]*den) for i in range(len(piv))],dtype=object)
  for a in product(range(q+1),repeat=len(free)):
   v=val-W0@np.array(a,dtype=object)
   if any(x<0 or x>q*den or x%den for x in v):continue
   f=[0]*N
   for j,x in zip(K,pat[len(I):]):f[j]=x
   for j,x in zip(free,a):f[J[j]]=x
   for j,x in zip(piv,v):f[J[j]]=int(x//den)
   if min(av@np.array(f,dtype=np.int64))>=q:return True
  return False
 covered={};permanent=[];finite=[];replays=[]
 for s in r['seeds']:
  q=s['q'];assert s['k']==lower(q)
  if s.get('prior'):assert prior(m,n,q)==s['k']
  else:literal(q,s['f'],s['k'])
  covered[q%d]=q
 for s in r['prefix']:
  q=s['q'];assert s['k']==lower(q)+1 and prior(m,n,q)==s['k'] and covered[q%d]==q+d
  finite.append(q)
 for q in r['unresolved']:
  o=old[m,n][q];k=o.get('exact',o.get('upper'));assert k in (lower(q),lower(q)+1);literal(q,o['witness'],k)
  if o.get('exact')==lower(q):covered[q%d]=q;continue
  if o.get('exact')==lower(q)+1 and o.get('tail')==q+d:
   literal(q+d,o['tail_witness'],lower(q+d));finite.append(q);covered[q%d]=q+d
   # Direct previous DP finite exclusion independently replayed below too.
   pat,nodes=enum(q);assert not any(feasible(q,p) for p in pat)
   replays.append(dict(q=q,patterns=len(pat),nodes=nodes));continue
  a=new[m,n][q];assert a['complete'];pat,nodes=enum(q)
  assert len(pat)==a['patterns'],(m,n,q,len(pat),a['patterns'])
  if a.get('permanent_plus1'):
   assert not pat and k==lower(q)+1
   permanent.append(q%d);covered[q%d]=q
  else:
   t=a['tail'];literal(t,a['tail_witness'],lower(t));assert t>=q and (t-q)%d==0
   assert a['excluded']==list(range(q,t,d)) and k==lower(q)+1
   for p in pat:
    for s in a['excluded']:assert not feasible(s,p),(m,n,s)
   finite.extend(a['excluded']);covered[q%d]=t
  replays.append(dict(q=q,patterns=len(pat),nodes=nodes))
 assert set(covered)==set(range(d))
 # All q>=3 covered by initial seeds, finite exceptions, permanent residues.
 for q in range(3,3+d):
  assert covered[q%d]<=q or all(j in finite for j in range(q,covered[q%d],d))
 corr=[q for q in range(d) if lower(q)>ceil(q*rho)]
 # Permanent extra correction may overlap earlier modular correction; preserve +2 if any.
 total={q:lower(q)-ceil(q*rho)+int(q in permanent) for q in range(d)}
 assert all(v in (0,1,2) for v in total.values())
 return dict(m=m,n=n,rho=str(rho),period=d,correction={q:v for q,v in total.items() if v},finite=sorted(finite),permanent=sorted(permanent),replays=replays,covered=covered)
rows=[]
for r in bank['rows']:
 if r['status']!='PARTIAL':continue
 z=run(r);rows.append(z);print({k:v for k,v in z.items() if k not in ('replays','covered')},flush=True)
 Path('rectangle-full-slack-replay.json').write_text(json.dumps(dict(status='PASS',rows=rows),indent=2),encoding='utf-8')
print('COMPLETE',len(rows),flush=True)
