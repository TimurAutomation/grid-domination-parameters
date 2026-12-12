"""Recover exact symmetric primal/dual faces for the two remaining unknown dimensions.
No trust in floating infeasibility. Rational reconstruction uses independent exact linear equations."""
from pathlib import Path
from fractions import Fraction as F
from math import lcm
from itertools import product
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_decomp
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
import json
def grid(m,n):return np.array([[int(abs(i//n-j//n)+abs(i%n-j%n)<=1) for j in range(m*n)] for i in range(m*n)],dtype=np.int64)
def exact_vertex(A,z,dual=False):
 N=len(A);rows=[];b=[]
 for i in range(N):
  if abs(z[i])<1e-8:rows.append([int(i==j) for j in range(N)]);b.append(0)
 for i in range(N):
  if abs(A[i]@z-1)<1e-7:rows.append(list(map(int,A[i])));b.append(1)
 B=Matrix(rows);t=Matrix(b)
 sol,pars=B.gauss_jordan_solve(t)
 if pars.rows:
  # Select rational free coordinates equal to reported vertex coordinates.
  _,piv=B.rref();free=[j for j in range(N) if j not in piv]
  sol=sol.subs({v:F(float(z[j])).limit_denominator(10**8) for v,j in zip(pars,free)})
 f=[F(x) for x in sol];assert min(f)>=0
 assert all(sum(x*int(a) for x,a in zip(f,row))<=1 if dual else sum(x*int(a) for x,a in zip(f,row))>=1 for row in A)
 return f
def face(m,n):
 A=grid(m,n);N=len(A);one=np.ones(N)
 r=linprog(one,A_ub=-A,b_ub=-one,bounds=(0,None),method='highs')
 x=exact_vertex(A,r.x);y=exact_vertex(A,-r.ineqlin.marginals,True);rho=sum(x);assert sum(y)==rho
 # Average each orbit; no extra LP unless a complementary pair is unresolved.
 maps=[]
 for a,b in product((0,1),repeat=2):
  for flip in range(2 if m==n else 1):
   p=[]
   for i,j in product(range(m),range(n)):
    u,v=(m-1-i if a else i,n-1-j if b else j)
    if flip:u,v=v,u
    p.append(u*n+v)
   maps.append(p)
 def sym(z):return [sum(z[p[i]] for p in maps)/len(maps) for i in range(N)]
 x=sym(x);y=sym(y)
 def Ay(z,i):return sum(z[j]*int(A[i,j]) for j in range(N))
 # Try a maximum simultaneous margin LP on the optimal face for dual and primal.
 # For any valid y (strict complementarity not necessary for lower), derive I,J.
 for primal in (True,False):
  z=x if primal else y
  for i in range(N):
   for row in (False,True):
    v=Ay(z,i)-1 if primal and row else 1-Ay(z,i) if row else z[i]
    if v>0:continue
    other=y if primal else x
    opp=other[i] if row else 1-Ay(other,i) if primal else Ay(other,i)-1
    if opp>0:continue
    c=np.array(A[i] if row else np.eye(N)[i],dtype=float);c=c if row and not primal else -c
    s=linprog(c,A_ub=-A if primal else A,b_ub=-one if primal else one,A_eq=one.reshape(1,N),b_eq=[float(rho)],bounds=(0,None),method='highs')
    if not s.success:continue
    try:t=exact_vertex(A,s.x,not primal)
    except (AssertionError,ValueError):continue
    if sum(t)!=rho:continue
    v=Ay(t,i)-1 if primal and row else 1-Ay(t,i) if row else t[i]
    if v>0:z=[(a+b)/2 for a,b in zip(z,sym(t))]
   if primal:x=z
   else:y=z
 I=[i for i in range(N) if y[i]>0];J=[i for i in range(N) if Ay(y,i)==1]
 M=Matrix([[int(A[i,j]) for j in J] for i in I])
 S,U,V=smith_normal_decomp(M,domain=ZZ);assert U*M*V==S
 rank=sum(S[i,i]!=0 for i in range(min(S.shape)));b=U*Matrix([1]*len(I))
 assert all(b[i]==0 for i in range(rank,len(I)))
 g=lcm(*(F(b[i],S[i,i]).denominator for i in range(rank)))
 # Seek small zero-gap physical ray at g, exact validation only.
 ray=None
 for q in (g,2*g,3*g):
  if q>100000:break
  z=milp(np.zeros(N),integrality=np.ones(N),bounds=Bounds(0,q),constraints=LinearConstraint(np.vstack((A,np.ones(N))),np.r_[np.full(N,q),float(q*rho)],np.r_[np.full(N,np.inf),float(q*rho)]),options={'time_limit':2})
  if z.x is not None:
   a=np.rint(z.x).astype(np.int64)
   if min(a)>=0 and min(A@a)>=q and sum(a)==q*rho:ray=[q,list(map(int,a))];break
 print(m,n,'rho',rho,'g',g,'rank',rank,'I,J',len(I),len(J),'mods',[str(S[i,i]) for i in range(rank) if abs(S[i,i])>1],'ray',None if ray is None else ray[0],flush=True)
 return dict(m=m,n=n,rho=str(rho),g=g,rank=rank,I=I,J=J,primal=list(map(str,x)),dual=list(map(str,y)),ray=ray,mods=[int(S[i,i]) for i in range(rank) if abs(S[i,i])>1],U=[[int(z) for z in row] for row in U.tolist()],diag=[int(S[i,i]) for i in range(rank)],strict=all(x[j]>0 for j in J) and all(Ay(x,i)>1 for i in range(N) if i not in I))
out=[]
for m,n in ((5,18),(8,8)):
 out.append(face(m,n))
 Path('rectangle-two-hard-face.json').write_text(json.dumps(dict(status='PASS',rows=out),indent=2),encoding='utf-8')
