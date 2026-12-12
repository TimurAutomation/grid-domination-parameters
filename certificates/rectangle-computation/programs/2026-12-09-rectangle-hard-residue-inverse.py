"""Direct exact lattice tests: HNF image, low-cost census, original q=1,2 DP.
8x8 inspect invariant factors and actual modular inverse, not dense quotient."""
from pathlib import Path
from fractions import Fraction as F
from math import lcm,ceil
from itertools import product
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import hermite_normal_form,smith_normal_form
from sympy.polys.matrices import DomainMatrix
import numpy as np,json,hashlib,ast
p=Path('evidence/rectangle-symmetric-face-20261209/inputs/rectangle-symmetric-face.json')
bank=json.loads(p.read_bytes())['rows']
def grid(m,n):return Matrix([[int(abs(i//n-j//n)+abs(i%n-j%n)<=1) for j in range(m*n)] for i in range(m*n)])
def invnum(B):
 R,d=DomainMatrix.from_Matrix(B).inv_den();X=R.to_Matrix();d=int(d)
 if d<0:X=-X;d=-d
 from math import gcd
 g=gcd(d,*map(int,X));X=X.applyfunc(lambda x:int(x)//g);d//=g
 assert X*B==d*Matrix.eye(B.rows)
 return X,d
def solve5(r,A):
 m,n=5,18;N=m*n;I,J=r['I'],r['J'];K=[j for j in range(N) if j not in J]
 y=list(map(F,r['dual']));D=lcm(*(x.denominator for x in y));rho=F(r['rho']);M=A.extract(I,J)
 H=hermite_normal_form(M);assert H.shape==(len(I),len(I));U,den=invnum(H)
 assert all(x%den==0 for x in U*M)
 # HNF necessity follows from U*M divisibility; sufficiency not needed for exclusions.
 b=U*Matrix([1]*len(I))
 ray=next(z['f'] for z in r['seeds'] if z['q']==3 and z['mass']==62)
 assert min(A*Matrix(ray))>=3 and sum(ray)==62 and all(3*x%den==0 for x in b)
 cols=[U[:,i] for i in range(len(I))]+[-U*A.extract(I,[j]) for j in K]
 W=[int(D*y[i]) for i in I]+[int(D*(1-sum(y[i]*int(A[i,j]) for i in range(N)))) for j in K];assert min(W)>0
 # All nonnegative cost patterns of target budget. For low cost, literal multiset enumeration.
 order=sorted(range(len(W)),key=lambda i:W[i]);Z=[W[i] for i in order]
 rows=[]
 for q in (4,5):
  k=ceil(q*rho);B=int(D*(k-q*rho));total=0;ok=0;witness=None
  counts=[0]*len(W)
  def dfs(i,rem,v):
   nonlocal total,ok,witness
   if rem==0:
    total+=1
    if all(x%den==0 for x in v):
     ok+=1;witness=counts.copy()
    return
   for j in range(i,len(Z)):
    if Z[j]>rem:break
    a=order[j];counts[a]+=1;dfs(j,rem-Z[j],v+cols[a]);counts[a]-=1
  dfs(0,B,q*b)
  rows.append(dict(q=q,lower=k,budget=B,patterns=total,compatible=ok,example=witness))
  print('5x18 signed',rows[-1],flush=True)
 # independently compute q1,q2 full original DP and literal witness by exact suffix minima.
 donor=Path('programs/2026-12-08-rectangle-demand-open-recurrence.py')
 assert hashlib.sha256(donor.read_bytes()).hexdigest()=='48049dbd59dcedf2d01bac03ab8ebd3dda737d74476e88e36d152f5200259e8d'
 tree=ast.parse(donor.read_text(encoding='utf-8'));ns=dict(np=np,product=product,INF=2**29)
 exec(compile(ast.Module(body=[x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name in ('domain','initial','step','verify_step')],type_ignores=[]),str(donor),'exec'),ns)
 seeds=[]
 for q in (1,2):
  P,mass,V,need=ns['domain'](m,q);dp=ns['initial'](mass);hist=[]
  for j in range(n):
   hist.append(dp);nxt=ns['step'](dp,m,q,mass,need);assert np.array_equal(nxt,ns['verify_step'](dp,m,q,P,mass,V,need));dp=nxt
  k=int(dp[:,0].min());B=int(dp[:,0].argmin());C=0;cols0=[]
  for j in range(n,0,-1):
   cols0.append(list(map(int,P[B])));ok=np.all(P+V[B]+P[C]>=q,axis=1)
   z=np.where(ok,hist[j-1][:,B],2**29);a=int(z.argmin())
   assert int(z[a])==k-sum(map(sum,cols0[:-1]));C,B=B,a
  assert B==0
  f=np.array(cols0[::-1],dtype=int).T.ravel().tolist();assert sum(f)==k and min(A*Matrix(f))>=q
  seeds.append(dict(q=q,k=k,f=f));print('5x18 exact q',q,k,flush=True)
 return dict(m=m,n=n,rho=str(rho),period=3,ray=ray,dual=r['dual'],I=I,J=J,annihilator_den=den,annihilator=[[int(x) for x in row] for row in U.tolist()],signed=rows,seeds=seeds)
def inspect8(r,A):
 X,den=invnum(A);S=smith_normal_form(A,domain=ZZ)
 diag=[abs(int(S[i,i])) for i in range(A.rows)];assert all(diag[i+1]%diag[i]==0 for i in range(len(diag)-1));assert diag[-1]==den
 print('8x8 inverse den',den,'invariants',[a for a in diag if a>1],flush=True)
 return dict(m=8,n=8,rho=r['rho'],inverse_den=den,invariants=diag,inverse=[[int(x) for x in row] for row in X.tolist()])
out=[]
for r in bank:
 A=grid(r['m'],r['n']);out.append(solve5(r,A) if r['m']==5 else inspect8(r,A))
 Path('rectangle-hard-residue-inverse.json').write_text(json.dumps(dict(status='PASS',rows=out),indent=2),encoding='utf-8')
