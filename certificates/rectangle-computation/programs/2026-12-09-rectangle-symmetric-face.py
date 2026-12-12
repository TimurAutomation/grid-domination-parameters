"""Use orbit-compressed exact primal and dual LP reconstruction; no Smith transforms."""
from pathlib import Path
from fractions import Fraction as F
from math import lcm
from itertools import product
from sympy import Matrix
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
import numpy as np,json
def run(m,n):
 N=m*n
 A=np.array([[int(abs(i//n-j//n)+abs(i%n-j%n)<=1) for j in range(N)] for i in range(N)],dtype=int)
 def orb(i,j):
  p=(min(i,m-1-i),min(j,n-1-j));return tuple(sorted(p)) if m==n else p
 O=sorted(set(orb(i,j) for i,j in product(range(m),range(n))));idx=[O.index(orb(i,j)) for i,j in product(range(m),range(n))];L=len(O)
 w=np.bincount(idx,minlength=L);C=np.array([[sum(A[i,j] for j in range(N) if idx[j]==k) for k in range(L)] for i in range(N)])
 B=np.array([C[idx.index(k)] for k in range(L)])
 def exact(x,dual):
  rows=[];rhs=[]
  for k in range(L):
   if abs(x[k])<1e-8:rows.append([int(i==k) for i in range(L)]);rhs.append(0)
   if abs(B[k]@x-1)<1e-7:rows.append(list(map(int,B[k])));rhs.append(1)
  s,p=Matrix(rows).gauss_jordan_solve(Matrix(rhs))
  if p.rows:
   _,piv=Matrix(rows).rref();free=[i for i in range(L) if i not in piv]
   s=s.subs({v:F(float(x[j])).limit_denominator(10**8) for v,j in zip(p,free)})
  z=list(map(F,s));assert min(z)>=0
  assert all((sum(z[j]*int(B[i,j]) for j in range(L))<=1 if dual else sum(z[j]*int(B[i,j]) for j in range(L))>=1) for i in range(L))
  return z
 p=linprog(w,A_ub=-B,b_ub=-np.ones(L),bounds=(0,None),method='highs');d=linprog(-w,A_ub=B,b_ub=np.ones(L),bounds=(0,None),method='highs')
 x=exact(p.x,False);y=exact(d.x,True);rho=sum(int(a)*b for a,b in zip(w,x));assert rho==sum(int(a)*b for a,b in zip(w,y))
 x=[x[i] for i in idx];y=[y[i] for i in idx];den=lcm(*(a.denominator for a in x))
 I=[i for i in range(N) if y[i]>0];J=[j for j in range(N) if sum(y[i]*int(A[i,j]) for i in range(N))==1]
 assert all(sum(x[j]*int(A[i,j]) for j in range(N))>=1 for i in range(N))
 assert all(sum(y[i]*int(A[i,j]) for i in range(N))<=1 for j in range(N))
 ray=[int(den*a) for a in x];assert min(A@np.array(ray,dtype=np.int64))>=den and sum(ray)==den*rho
 print(m,n,'orbits',L,'rho',rho,'ray',den,'I,J',len(I),len(J),flush=True)
 M=Matrix([[int(A[i,j]) for j in J] for i in I])
 # rank and denominator of one rational particular solution; no huge unimodular transforms.
 from sympy.polys.matrices import DomainMatrix
 rank=DomainMatrix.from_Matrix(M).rank()
 print('rank',rank,'free',len(J)-rank,flush=True)
 # Find original literal optimum at a few actual demands via verified witnesses.
 seeds=[]
 for q in range(3,13):
  k=-(-q*rho.numerator//rho.denominator)
  for delta in range(3):
   s=milp(np.zeros(N),integrality=np.ones(N),bounds=Bounds(0,q),constraints=LinearConstraint(np.vstack((A,np.ones(N))),np.r_[np.full(N,q),-np.inf],np.r_[np.full(N,np.inf),k+delta]),options={'time_limit':0.7})
   if s.x is None:continue
   f=np.rint(s.x).astype(np.int64)
   if min(f)>=0 and min(A@f)>=q and sum(f)<=k+delta:
    seeds.append(dict(q=q,mass=int(sum(f)),lower=k,f=list(map(int,f))));break
 print('seeds',[(a['q'],a['mass']-a['lower']) for a in seeds],flush=True)
 return dict(m=m,n=n,rho=str(rho),orbits=L,ray_d=den,ray=ray,dual=list(map(str,y)),I=I,J=J,rank=rank,seeds=seeds)
out=[]
for m,n in ((5,18),(8,8)):
 out.append(run(m,n))
 Path('rectangle-symmetric-face.json').write_text(json.dumps(dict(status='PASS',rows=out),indent=2),encoding='utf-8')
