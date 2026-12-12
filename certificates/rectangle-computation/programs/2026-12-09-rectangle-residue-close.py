"""Close only previously unmatched demand residues, exact DP or literal matching witnesses.
Modular potential tightens physical slack domain, never uses floating infeasibility."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import ceil,lcm
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
import hashlib,json,ast,time
P=Path('evidence/rectangle-modular-demand-batch1-20261208/inputs/rectangle-modular-demand-batch.json')
assert hashlib.sha256(P.read_bytes()).hexdigest()=='8d94ce3de04e15480b521a4a6164ed266621602e43776bc6c8c072f573278ff9'
bank=[r for r in json.loads(P.read_bytes())['rows'] if r['status']=='PARTIAL']
INF=2**29
def load(path,h,names):
 p=Path(path);assert hashlib.sha256(p.read_bytes()).hexdigest()==h
 t=ast.parse(p.read_text(encoding='utf-8'));ns=dict(globals())
 exec(compile(ast.Module(body=[x for x in t.body if isinstance(x,ast.FunctionDef) and x.name in names],type_ignores=[]),str(p),'exec'),ns)
 return ns
fold=load('programs/2026-12-08-rectangle-three-row-folded.py','8cb8302346b7aa75ebad1242d3065b302456071af651d66038eabdf04738265e',{'domain','init','step','alternate','lift','valid'})
raw=load('programs/2026-12-08-rectangle-demand-open-recurrence.py','48049dbd59dcedf2d01bac03ab8ebd3dda737d74476e88e36d152f5200259e8d',{'domain','initial','step','verify_step'})
def grid(m,n):return np.array([[int(abs(i//n-j//n)+abs(i%n-j%n)<=1) for j in range(m*n)] for i in range(m*n)],dtype=np.int64)
def literal(m,n,q,f,k):
 assert len(f)==m*n and min(f)>=0 and sum(f)==k
 assert all(sum(f[u*n+v] for u,v in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=u<m and 0<=v<n)>=q for i,j in product(range(m),range(n)))
def dp_exact(m,n,q):
 if m==3:
  pp,ms,need=fold['domain'](q);dp=fold['init'](ms)
  step=lambda a:fold['step'](a,q,ms,need)
  alternate=lambda a:fold['alternate'](a,q,pp,ms,need)
  V=np.stack([pp[:,0]+2*pp[:,1],pp[:,0]+pp[:,1]],axis=1);target=np.array([2*q,q])
 else:
  pp,ms,V,need=raw['domain'](m,q);dp=raw['initial'](ms)
  step=lambda a:raw['step'](a,m,q,ms,need)
  alternate=lambda a:raw['verify_step'](a,m,q,pp,ms,V,need)
  target=q
 # Store exact history in uint16 with unreachable sentinel.
 hist=[]
 for j in range(n):
  assert dp[dp<INF].max()<65535
  hist.append(np.minimum(dp,65535).astype(np.uint16))
  nxt=step(dp);assert np.array_equal(nxt,alternate(dp));dp=nxt
 B=int(dp[:,0].argmin());best=int(dp[B,0]);C=0;cols=[]
 for j in range(n,0,-1):
  cols.append(list(map(int,pp[B])))
  ok=np.all(pp+V[B]+pp[C]>=target,axis=1)
  vals=np.where(ok,hist[j-1][:,B].astype(np.int32),65535)
  A=int(vals.argmin());assert int(vals[A])<65535
  assert int(vals[A])==best-sum(sum(x) for x in cols[:-1])
  C,B=B,A
 assert B==0
 cols=cols[::-1]
 if m==3:cols,_,w=fold['lift'](cols,q);assert w==best
 f=np.array(cols,dtype=int).T.ravel().tolist();literal(m,n,q,f,best)
 return best,f,len(pp)**2
def solver(r,A,q,k):
 # Exact integer complementary slack budget, with modular residual lower.
 y=list(map(F,r['dual']));rho=F(r['rho']);Q=r['quotient'];D=Q['scale'];b=int(D*(k-q*rho));assert b>=0
 I,J=r['I'],set(r['J']);R=Q['rows'];mods=Q['mods'];N=len(A)
 dist={tuple(a):v for a,v in Q['potential']};target=tuple(q*t%h for t,h in zip(Q['base'],mods))
 def cap(w,sig):
  if not w:return q
  maxv=0
  for v in range(min(q,b//w)+1):
   rem=tuple((a-v*t)%h for a,t,h in zip(target,sig,mods))
   if v*w+dist.get(rem,b+1)<=b:maxv=v
  return maxv
 hi=np.full(N,q,dtype=float);upper=np.full(N,np.inf)
 for i,k0 in enumerate(I):
  w=int(D*y[k0]);sig=[-row[i] for row in R]
  upper[k0]=q+cap(w,sig)
 for j in range(N):
  if j in J:continue
  w=int(D*(1-sum(y[i]*int(A[i,j]) for i in range(N))));assert w>0
  sig=[sum(row[k0]*int(A[i,j]) for k0,i in enumerate(I)) for row in R];hi[j]=cap(w,sig)
 # Minimize true mass with tightened exact bounds. Numerical infeasibility not credited.
 z=milp(np.ones(N),integrality=np.ones(N),bounds=Bounds(np.zeros(N),hi),constraints=LinearConstraint(np.vstack((A,np.ones(N))),np.r_[np.full(N,q),-np.inf],np.r_[upper,k]),options={'time_limit':1.5})
 if z.x is None:return None
 f=np.rint(z.x).astype(np.int64)
 if max(abs(z.x-f))>1e-5 or min(f)<0 or min(A@f)<q or f.sum()>k:return None
 f=list(map(int,f));literal(r['m'],r['n'],q,f,sum(f));return f
out=[]
for r in sorted(bank,key=lambda r:(r['m'],r['n'])):
 m,n,d=r['m'],r['n'],r['period'];rho=F(r['rho']);Q=r['quotient'];A=grid(m,n)
 def lower(q):return ceil(q*rho+F(Q['minimum'][q%Q['g']],Q['scale']))
 rows=[]
 for q in r['unresolved']:
  lb=lower(q);row=dict(q=q,lower=lb);f=solver(r,A,q,lb)
  if f is not None:row.update(exact=lb,witness=f,method='modular-tightened-witness',tail=q)
  else:
   if m==3 or (m==4 and q<=6):
    k,f,states=dp_exact(m,n,q);assert k>=lb;row.update(exact=k,witness=f,method='exact-dual-DP',states=states)
   else:
    for k in (lb+1,lb+2):
     f=solver(r,A,q,k)
     if f is not None:row.update(upper=sum(f),witness=f);break
   if row.get('exact')==lb:row['tail']=q
   else:
    q2=q+d;l2=lower(q2);f2=solver(r,A,q2,l2)
    if f2 is None and m==3:
     k2,f2,states=dp_exact(m,n,q2);assert k2>=l2;row['next_exact']=k2;row['next_states']=states
     if k2!=l2:f2=None
    if f2 is not None:row.update(tail=q2,tail_witness=f2)
  rows.append(row);print(m,n, {k:v for k,v in row.items() if 'witness' not in k},flush=True)
  Path('rectangle-residue-close.json').write_text(json.dumps(dict(status='PASS',rows=out+[dict(m=m,n=n,rows=rows)]),indent=2),encoding='utf-8')
 out.append(dict(m=m,n=n,rows=rows))
print('COMPLETE',flush=True)
