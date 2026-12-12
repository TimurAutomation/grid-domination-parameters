"""Exact strict-complementarity lattice period, constructive demand seeds.
LP/MILP only propose; rational dual, integer witness, Smith transformations and RREF checked."""
from pathlib import Path
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from fractions import Fraction as F
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_decomp
from math import lcm,ceil
from itertools import product
import json
def qstr(x):return str(x)
def dot(a,b):return sum(int(x)*y for x,y in zip(a,b))
def mat(A):return [[int(x) for x in row] for row in A]
def frac(xs):return [F(float(x)).limit_denominator(10**8) for x in xs]
def grid(m,n):return np.array([[int(abs(i//n-j//n)+abs(i%n-j%n)<=1) for j in range(m*n)] for i in range(m*n)],dtype=np.int64)
def exact_face(A):
 N=len(A);ones=np.ones(N)
 r=linprog(ones,A_ub=-A,b_ub=-ones,bounds=(0,None),method='highs');assert r.success
 x=frac(r.x);y=frac(-r.ineqlin.marginals);rho=sum(x);d=lcm(*(a.denominator for a in x))
 def verify(z,primal):
  assert len(z)==N and sum(z)==rho and all(t>=0 for t in z)
  assert all(dot(row,z)>=1 if primal else dot(row,z)<=1 for row in A)
 verify(x,True);verify(y,False)
 xs=[x];ys=[y];eye=np.eye(N,dtype=np.int64)
 for i in range(N):
  for primal in (True,False):
   for row in (True,False):
    V=xs if primal else ys
    def slack(z):return (dot(A[i],z)-1 if primal else 1-dot(A[i],z)) if row else z[i]
    if any(slack(z)>0 for z in V):continue
    c=A[i] if row else eye[i];c=c if row and not primal else -c
    r=linprog(c,A_ub=-A if primal else A,b_ub=-ones if primal else ones,A_eq=ones.reshape(1,N),b_eq=[float(rho)],bounds=(0,None),method='highs')
    assert r.success
    z=frac(r.x);verify(z,primal)
    if slack(z)>0:V.append(z)
 v=[sum(z[i] for z in xs)/len(xs) for i in range(N)];y=[sum(z[i] for z in ys)/len(ys) for i in range(N)]
 verify(v,True);verify(y,False)
 assert all((dot(A[i],v)>1)!=(y[i]>0) and (v[i]>0)!=(dot(A[i],y)<1) for i in range(N))
 I=[i for i in range(N) if y[i]>0];J=[i for i in range(N) if v[i]>0]
 M=Matrix(mat(A[np.ix_(I,J)]));b=Matrix([1]*len(I))
 S,U,V=smith_normal_decomp(M,domain=ZZ)
 assert U*M*V==S and abs(U.det())==abs(V.det())==1
 ub=U*b;g=1
 for i in range(len(I)):
  s=S[i,i] if i<min(S.shape) else 0
  if s:g=lcm(g,F(int(ub[i]),int(s)).denominator)
  else:assert ub[i]==0
 z=Matrix([int(g*ub[i]/S[i,i]) if i<min(S.shape) and S[i,i] else 0 for i in range(len(J))])
 u=V*z;assert M*u==g*b and all(t.is_Integer for t in u)
 assert d%g==0 and g%rho.denominator==0
 # Explicit modular constraints certify necessary divisibility; signed solution certifies sufficiency.
 rows=[]
 for i in range(len(I)):
  s=S[i,i] if i<min(S.shape) else 0
  if s and F(int(ub[i]),int(s)).denominator>1:rows.append(dict(modulus=abs(int(s)),multipliers=list(map(int,U.row(i))),rhs=int(ub[i])))
 assert lcm(*(F(r['rhs'],r['modulus']).denominator for r in rows))==g
 rec=dict(rho=str(rho),vertex_period=d,least_eventual_period=g,primal=list(map(qstr,v)),dual=list(map(qstr,y)),I=I,J=J,signed_g_solution=list(map(int,u)),modular_rows=rows,relative_interior_period=lcm(*(a.denominator for a in v)))
 return rec,M
def witness(A,q,cost):
 N=len(A)
 if not q:return [0]*N
 r=milp(np.zeros(N),integrality=np.ones(N),bounds=Bounds(np.zeros(N),np.full(N,q)),constraints=LinearConstraint(np.vstack((A,np.ones(N))),np.r_[np.full(N,q),-np.inf],np.r_[np.full(N,np.inf),cost]),options={'time_limit':1.5})
 if r.x is None:return None
 f=np.rint(r.x).astype(np.int64);assert np.max(abs(r.x-f))<1e-4 and min(f)>=0 and min(A@f)>=q and f.sum()==cost
 # independent literal cross validation performed in final replay.
 return list(map(int,f))
def lb(rec,q):
 rho=F(rec['rho']);g=rec['least_eventual_period']
 return ceil(q*rho)+int(q*rho==int(q*rho) and q%g!=0)
def zero_face_enum(A,rec,M,qs):
 # All integer zero-excess solutions obey exact equations, zeros outside J.
 I,J=rec['I'],rec['J'];r,piv=M.row_join(Matrix([1]*len(I))).rref()
 assert all(i<len(J) for i in piv)
 free=[i for i in range(len(J)) if i not in piv];assert len(free)==3
 den=lcm(*(int(t.q) for t in r));rr=np.array([[int(t*den) for t in row] for row in r.tolist()],dtype=np.int64)
 # Full exact parametric representation verified at every pivot/row.
 N=len(A);out=[]
 for q in qs:
  P=np.array(list(product(range(q+1),repeat=len(free))),dtype=np.int64)
  vals=q*rr[:len(piv),-1][None,:]-P@rr[:len(piv),free].T
  good=np.all((vals%den==0)&(vals>=0)&(vals<=q*den),axis=1)
  P=P[good];vals=vals[good]//den
  F0=np.zeros((len(P),N),dtype=np.int64)
  F0[:,np.array(J)[list(piv)]]=vals;F0[:,np.array(J)[free]]=P
  assert np.all(F0@A[I].T==q)
  good=np.all(F0@A.T>=q,axis=1)
  candidates=F0[good];cost=int(q*F(rec['rho']))
  assert all(int(x.sum())==cost for x in candidates)
  out.append(dict(q=q,free_assignments=(q+1)**len(free),integral_assignments=len(P),feasible_count=len(candidates),witness=list(map(int,candidates[0])) if len(candidates) else None))
 return out,dict(pivots=list(piv),free=free,den=den,rref=mat(rr))
cases=[(3,3,2,[1,2]),(3,5,1,[1]),(4,8,1,[1]),(5,6,3,[1,2,3]),(5,7,4,[1,2,3,4]),(5,9,3,[2,3,7]),(6,6,8,list(range(2,10))),(6,8,None,[]),(7,7,8,[1,5,7,11,8,28,42,54])]
records=[]
for m,n,t,qs in cases:
 A=grid(m,n);rec,M=exact_face(A);rec.update(m=m,n=n,seed_period=t,seeds=[])
 for q in qs:
  cost=lb(rec,q);f=witness(A,q,cost);assert f is not None,(m,n,q,cost)
  rec['seeds'].append(dict(q=q,cost=cost,f=f))
 if t:
  assert any(x['q']==t and x['cost']==t*F(rec['rho']) for x in rec['seeds'])
  assert sorted(x['q']%t for x in rec['seeds'])==list(range(t))
  rec['formula_from']=max(q-t for q in qs)+1
 if (m,n)==(7,7):
  out,rr=zero_face_enum(A,rec,M,range(2,48,2));rec['zero_face_enum']=out;rec['rref']=rr
  extra=[]
  for x in out:
   q=x['q']
   if x['witness'] is None:
    cost=ceil(q*F(rec['rho']))+1;f=witness(A,q,cost);assert f is not None,(q,cost)
    extra.append(dict(q=q,cost=cost,f=f))
   else:extra.append(dict(q=q,cost=int(q*F(rec['rho'])),f=x['witness']))
  rec['finite_even_exact']=extra
  # all odd q>=5 via q5,7,9,11 and period8; q3 still needs independent UNSAT.
  for q in (9,3):
   cost=ceil(q*F(rec['rho']))+int(q==3);f=witness(A,q,cost);assert f is not None
   rec.setdefault('additional_candidates',[]).append(dict(q=q,cost=cost,f=f))
 if (m,n)==(5,9):
  q=4;cost=ceil(q*F(rec['rho']))+1;f=witness(A,q,cost);assert f is not None
  rec['additional_candidates']=[dict(q=q,cost=cost,f=f)]
 # Independent actual physical cross check for every witness; verify modular rows.
 for x in rec['seeds']+rec.get('finite_even_exact',[])+rec.get('additional_candidates',[]):
  f=x['f'];q=x['q'];assert sum(f)==x['cost'] and min(f)>=0
  assert all(sum(f[u*n+v] for u,v in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=u<m and 0<=v<n)>=q for i,j in product(range(m),range(n)))
 for row in rec['modular_rows']:
  u=row['multipliers'];s=row['modulus'];assert all(sum(int(M[i,j])*u[i] for i in range(M.rows))%s==0 for j in range(M.cols));assert sum(u)==row['rhs']
 records.append(rec);print(json.dumps({k:v for k,v in rec.items() if k in ('m','n','rho','vertex_period','least_eventual_period','relative_interior_period','formula_from')}),flush=True)
z=dict(status='PASS',records=records,boundary='Exact strict complementary LP faces, signed lattice periods and checked literal seeds. No floating infeasibility used. 7x7 finite even zero-face exhaustive; two additional candidate uppers require independent lower for 7x7 q3 and 5x9 q4.')
Path('rectangle-demand-lattice.json').write_text(json.dumps(z,indent=2),encoding='utf-8')
