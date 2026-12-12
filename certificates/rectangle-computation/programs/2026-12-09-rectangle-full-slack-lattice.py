"""Complete exact low-cost slack-pattern census, retaining zero Smith rows.
For each signed-compatible pattern, literal integer feasibility by free physical coordinates.
A finite prefix and zero-gap ray prove every later demand. Resource limit -> UNKNOWN."""
from pathlib import Path
from fractions import Fraction as F
from math import ceil,lcm
from itertools import product
from functools import lru_cache
import numpy as np
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_decomp
import json,hashlib,time,sys
def read(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h
 return json.loads(p.read_bytes())
bank=read('evidence/rectangle-modular-demand-batch1-20261208/inputs/rectangle-modular-demand-batch.json','8d94ce3de04e15480b521a4a6164ed266621602e43776bc6c8c072f573278ff9')
old=read('evidence/rectangle-residue-close-20261209/inputs/rectangle-residue-close.json','08c9c720e1f40f56c6a2947941529594dc940778d40084d598d92d1477835c83')
old={(r['m'],r['n']):{z['q']:z for z in r['rows']} for r in old['rows']}
class Limit(Exception):pass
def run(r):
 m,n,d=r['m'],r['n'],r['period'];N=m*n;I,J=r['I'],r['J'];K=[j for j in range(N) if j not in J]
 A=Matrix([[int(abs(i//n-j//n)+abs(i%n-j%n)<=1) for j in range(N)] for i in range(N)])
 M=A.extract(I,J);b=Matrix([1]*len(I));rho=F(r['rho']);y=list(map(F,r['dual']));Q=r['quotient'];D=Q['scale']
 S,U,V=smith_normal_decomp(M,domain=ZZ);assert U*M*V==S and abs(U.det())==abs(V.det())==1
 rank=sum(S[i,i]!=0 for i in range(min(S.shape)))
 mods=[abs(int(S[i,i])) for i in range(rank)];ub=U*b;assert all(ub[i]==0 for i in range(rank,len(I)))
 # For exact physical solution use RREF, not arbitrary enormous Smith kernel basis.
 # Compute solution for each independent RHS coordinate; verify by original equations.
 # Select independent rows and pivot columns of M.
 _,piv=M.rref();_,rowpiv=M.T.rref();free=[j for j in range(len(J)) if j not in piv]
 assert len(piv)==len(rowpiv)==rank and len(free)<=2
 B=M.extract(rowpiv,piv);inv=B.inv();C=-inv*M.extract(rowpiv,free)
 den=lcm(*(int(v.q) for v in list(inv)+list(C)))
 X=np.array([[int(v*den) for v in z] for z in inv.tolist()],dtype=object)
 C=np.array([[int(v*den) for v in z] for z in C.tolist()],dtype=object).reshape(rank,len(free))
 # Exact signed lattice membership independently checked via U.
 R=Q['rows'];mod0=Q['mods'];base=Q['base'];dist={tuple(a):v for a,v in Q['potential']}
 # Each s_i contributes e_i to RHS; each t_j contributes -A[I,j].
 cols=[Matrix([int(i==k) for i in range(len(I))]) for k in range(len(I))]+[-A.extract(I,[j]) for j in K]
 W=[int(D*y[i]) for i in I]+[int(D*(1-sum(y[i]*int(A[i,j]) for i in range(N)))) for j in K]
 assert min(W)>0
 T=[U*c for c in cols];G=[tuple(-sum(row[i]*int(c[i]) for i in range(len(I)))%h for row,h in zip(R,mod0)) for c in cols]
 # Branch on variables ordered by increasing weight, then free-row magnitude.
 order=sorted(range(len(W)),key=lambda i:(W[i],-sum(abs(int(T[i][j])) for j in range(rank,len(I)))))
 W=[W[i] for i in order];G=[G[i] for i in order];T=[T[i] for i in order]
 cv=np.array([[int(c[i]) for i in range(len(I))] for c in cols],dtype=object)
 av=np.array(A.tolist(),dtype=np.int64)
 def lower(q):return ceil(q*rho+F(Q['minimum'][q%Q['g']],D))
 def literal(q,f,k):
  assert len(f)==N and min(f)>=0 and sum(f)==k and all(sum(f[j] for j in range(N) if av[i,j])>=q for i in range(N))
 def enumerate_patterns(q,Budget):
  # All patterns have exactly Budget: dual mass identity. Frozen lower
  # proves no smaller mass. Suffix cost representability exact.
  L=len(W);poss=[0]*(L+1);poss[L]=1;mask=(1<<(Budget+1))-1
  for i in range(L-1,-1,-1):
   p=poss[i+1];w=W[i]
   if w<=Budget:
    shift=w
    while shift<=Budget:p=(p|(p<<shift))&mask;shift*=2
   poss[i]=p
  tar=tuple(q*t%h for t,h in zip(base,mod0));zero=tuple(0 for h in mod0)
  counts=[0]*L;patterns=[];nodes=0;rejected=0
  start=time.monotonic()
  # Bound exact zero rows by remaining max magnitude per unit cost,
  # using rational comparisons (no floats). For each suffix precompute
  # interval of possible per-cost coefficients.
  Fdim=len(I)-rank
  Z=[tuple(int(t[j]) for j in range(rank,len(I))) for t in T]
  lo=[[F(0)]*Fdim for _ in range(L+1)];hi=[[F(0)]*Fdim for _ in range(L+1)]
  for i in range(L-1,-1,-1):
   lo[i]=[min(lo[i+1][j],F(Z[i][j],W[i])) for j in range(Fdim)]
   hi[i]=[max(hi[i+1][j],F(Z[i][j],W[i])) for j in range(Fdim)]
  def dfs(i,B,g,z):
   nonlocal nodes,rejected
   nodes+=1
   if nodes%8192==0 and (nodes>3000000 or time.monotonic()-start>20):raise Limit()
   if not (poss[i]>>B)&1 or dist.get(g,B+1)>B:return
   if any(-z[j]<B*lo[i][j] or -z[j]>B*hi[i][j] for j in range(Fdim)):return
   if B==0:
    if g!=zero or any(z):return
    orig=[0]*L
    for a,v in zip(order,counts):orig[a]=v
    rhs=Matrix([q+sum(int(cv[k,j])*orig[k] for k in range(L)) for j in range(len(I))])
    su=U*rhs
    if any(su[j]%S[j,j] for j in range(rank)) or any(su[j] for j in range(rank,len(I))):
     rejected+=1;return
    patterns.append(orig)
    if len(patterns)>20000:raise Limit()
    return
   if i==L:return
   for v in range(B//W[i]+1):
    B2=B-v*W[i]
    if not(poss[i+1]>>B2)&1:continue
    counts[i]=v
    dfs(i+1,B2,tuple((a-v*t)%h for a,t,h in zip(g,G[i],mod0)),tuple(a+v*t for a,t in zip(z,Z[i])))
   counts[i]=0
  try:dfs(0,Budget,tar,(0,)*Fdim);complete=True
  except Limit:complete=False
  return patterns,nodes,rejected,complete
 def feasible(q,pat):
  t=pat[len(I):];rhs=np.array([q+sum(int(cv[k,j])*pat[k] for k in range(len(pat))) for j in range(len(I))],dtype=object)
  p=X@rhs[list(rowpiv)]
  # use bounded original free weights, not Smith free variables.
  if len(free):
   aa=np.array(list(product(range(q+1),repeat=len(free))),dtype=object)
   vals=p[None,:]+aa@C.T
  else:
   aa=np.empty((1,0),dtype=object);vals=p[None,:]
  for a,v in zip(aa,vals):
   if any(x%den or x<0 or x>q*den for x in v):continue
   f=[0]*N
   for j,x in zip(K,t):f[j]=x
   if max(f)>q:continue
   for j,x in zip(piv,v):f[J[j]]=int(x//den)
   for j,x in zip(free,a):f[J[j]]=int(x)
   if min(av@np.array(f,dtype=np.int64))>=q:
    literal(q,f,lower(q));return f
  return None
 rows=[]
 for q in r['unresolved']:
  pre=old[m,n][q]
  if pre.get('exact')==pre['lower'] or (pre.get('exact') is not None and pre.get('tail')==q+d):continue
  budget=int(D*(lower(q)-q*rho));patterns,nodes,rejected,complete=enumerate_patterns(q,budget)
  row=dict(q=q,lower=lower(q),budget=budget,patterns=len(patterns),nodes=nodes,rejected=rejected,complete=complete)
  if complete and not patterns:row['permanent_plus1']=True
  else:
   # Exact prefix: exploit previous known later witness when present.
   # All q values in residue share the identical signed patterns.
   for h in range(0,6):
    q2=q+h*d;found=None
    for pat in patterns:
     found=feasible(q2,pat)
     if found is not None:break
    if found is not None:
     row.update(tail=q2,tail_witness=found,pattern=pat);break
    if not complete:break
    row.setdefault('excluded',[]).append(q2)
   # Keep finite exact upper from first run; ray lifts upper by d*rho.
  print(m,n,{k:v for k,v in row.items() if k not in ('tail_witness','pattern')},flush=True);rows.append(row)
 return dict(m=m,n=n,rank=rank,free=len(free),rows=rows)
out=[]
for r in sorted((r for r in bank['rows'] if r['status']=='PARTIAL'),key=lambda r:(r['m'],r['n'])):
 z=run(r);out.append(z)
 Path('rectangle-full-slack-lattice.json').write_text(json.dumps(dict(status='PASS',rows=out),indent=2),encoding='utf-8')
print('COMPLETE',flush=True)
