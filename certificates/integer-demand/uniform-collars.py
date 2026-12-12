"""Literal signed uniform-palette collar composition; no numerical solver."""
from fractions import Fraction as F
from math import floor,ceil
from itertools import product
T={
3:[[4,5,4,4,4,4,5,4,3,5,4,4,4,5,3],[3,2,2,3,3,2,2,3,3,3,2,3,2,3,3],[3,3,4,3,3,4,3,3,3,3,3,4,3,3,3]],
4:[[6,6,5,5,6],[3,3,4,4,3],[5,4,4,4,4]],
5:[[7,7,7,7,6,7,7,7,7,7],[4,4,4,5,5,5,4,4,4,5],[5,6,5,5,5,5,5,6,5,5]],
}
def delta(t):return [[x-t for x in row] for row in T[t]]
rates={}
for t,rows in T.items():
 L=len(rows[0]);D=delta(t)
 def val(y,x):return 0 if y<0 else rows[y][x%L] if y<3 else t
 assert min(map(min,rows))>=0
 for y,x in product(range(4),range(L)):
  assert val(y,x)+val(y-1,x)+val(y+1,x)+val(y,x-1)+val(y,x+1)>=5*t,(t,y,x)
 mu=F(sum(map(sum,D)),L);nu=F(sum(max(0,x) for row in D for x in row),L)
 assert min(map(min,D))>=-1 and mu<F(t,3)
 rates[t]=(mu,nu);print('literal template',t,'period',L,'mu',mu,'nu',nu)
assert rates[3][0]==F(14,15) and rates[4]==(F(6,5),F(9,5)) and rates[5]==(F(3,2),F(21,10))
def side(t,l):
 D=delta(t);L=len(D[0])
 # independent phase average; ghost positive contributions counted at actual receiver
 def cost(p):return sum(row[(p+j)%L] for row in D for j in range(l))+sum(max(0,row[(p+j)%L]) for row in D for j in (-1,l))
 p=min(range(L),key=cost);mu,nu=rates[t]
 assert F(sum(cost(j) for j in range(L)),L)==mu*l+2*nu
 assert cost(p)<=floor(mu*l+2*nu)
 return p,cost(p)
def field(t,m,n):
 D=delta(t);L=len(D[0]);p=[side(t,n)[0]]*2+[side(t,m)[0]]*2
 f=[[t]*n for _ in range(m)];c=[[0]*n for _ in range(m)]
 for s in range(4):
  l=n if s<2 else m
  def pos(d,j):return [(d,j),(m-1-d,j),(j,d),(j,n-1-d)][s]
  for d,row in enumerate(D):
   for j in range(l):
    y,x=pos(d,j);f[y][x]+=row[(p[s]+j)%L]
   for j,g in ((0,-1),(l-1,l)):
    y,x=pos(d,j);c[y][x]+=max(0,row[(p[s]+g)%L])
 assert min(map(min,f))>=0
 Fld=[[x+y for x,y in zip(a,b)]for a,b in zip(f,c)]
 for y,x in product(range(m),range(n)):
  assert sum(Fld[yy][xx] for yy,xx in ((y,x),(y-1,x),(y+1,x),(y,x-1),(y,x+1)) if 0<=yy<m and 0<=xx<n)>=5*t
 assert sum(map(sum,Fld))==t*m*n+2*side(t,m)[1]+2*side(t,n)[1]
 return Fld
checks=0
for t,m,n in product(T,range(8,23),range(8,23)):
 field(t,m,n);checks+=1
print('actual open rectangles',checks,'all literal PASS')
def choices(t):return [(a,b,c)for c in range(t//3+1)for b in range((t-3*c)//5+1) for a in [(t-3*c-5*b)//4] if 4*a+5*b+3*c==t]
def price(t,m,n):
 out=[]
 for a,b,c in choices(t):
  u=t*m*n+sum(k*2*(side(s,m)[1]+side(s,n)[1]) for s,k in ((4,a),(5,b),(3,c)))
  out.append((u,(a,b,c)))
 return min(out)
for t in range(3,121):
 a,b,c=min(choices(t),key=lambda p:p[2])
 assert 4*a+5*b+3*c==t and c<=2
 if t not in (3,6,7,11):assert c==0
for t,m,n in [(3,100,100),(4,100,100),(5,100,100),(12,100,100),(4,500,700),(20,500,700)]:
 old=t*(m*n+2*ceil(F(m,3))+2*ceil(F(n,3)))
 new,abc=price(t,m,n)
 assert new<old
 print('named comparison',5*t,m,n, 'area',t*m*n,'old',old,'new',new,'semigroup',abc)
