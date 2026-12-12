"""Exact lightweight author controls for global arbitrary-defect torus payment."""
from itertools import product,combinations
from fractions import Fraction as F
from math import ceil
import hashlib, pathlib
N=((1,0),(-1,0),(0,1),(0,-1)); D=((2,0),(-2,0),(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1))
def nb(v,ds=N):return {(v[0]+x,v[1]+y) for x,y in ds}
def uni(B,ds=N):return set().union(*(nb(v,ds) for v in B))
def canon(B):
 out=[]
 for sw,s,t in product((False,True),(-1,1),(-1,1)):
  z=[(s*(y if sw else x),t*(x if sw else y)) for x,y in B];u=min(x for x,y in z);v=min(y for x,y in z)
  out.append(tuple(sorted((x-u,y-v) for x,y in z)))
 return min(out)
shapes={((0,0),)};counts=[]
for k in (1,2,3):
 if k>1:
  shapes={canon(B+(v,)) for B in shapes for x,y in B for dx,dy in product(range(-4,5),repeat=2) if 0<abs(dx)+abs(dy)<=4 and (dx+dy)%2==0 for v in [(x+dx,y+dy)] if v not in B}
 count=0
 for B in shapes:
  U=set(B)|{z for z in uni(B,D) if len(nb(z,D)&set(B))>=2};A=uni(B)
  options=[uni(C) for j in range(k+1) for C in combinations(sorted(A),j)]
  for h in range(len(U)+1):
   for X in combinations(sorted(U),h):
    H=set(X);S=H|A;c=sum(len(nb(v)-S) for v in S)
    if c<=18:
     assert any(H<=P for P in options),(B,H,c)
     count+=1
 counts.append(count)
assert counts==[2,19,16],counts
print('restricted N(B) literal restoration',counts)
# Remainder arithmetic checked independently at all possible remainder lengths for sampled widths;
# proofs of universal inequalities are in the composed theorem.
checks=0
for a in range(7,300,2):
 c=min(F(720,a+6),F(800,a+14))
 assert c<=F(720,a+2) and c<=48 and 80*a>=c*(a+7)
 for rem in range(a+10):
  extra=0 if rem<=a+7 else (48 if rem==a+8 else 384)
  for p in (3,4,5,6,7,8,19):
   assert max(800,80*p+240)+extra>=c*(rem+p),(a,rem,p)
   checks+=1
  for p in (0,1,2,7,19):
   assert 80*a+80*p+extra>=c*(rem+p),(a,rem,p)
   checks+=1
 assert c*(a+6)<=720
# Width14 exact full band price remainder, with 17-row subruns.
pr=[0]*10+[40,208,376,384,384,561,561]
for rem,v in enumerate(pr):
 for p in (3,4,5,6,7,8,19):
  assert v+max(800,80*p+240)>=F(720,17)*(rem+p)
 for p in (0,1,2,7,19):
  assert v+560+80*p>=F(720,17)*(rem+p)
print('general remainder controls',checks,'width14 PASS')
for a,n in [(7,2000),(11,2000),(101,100000)]:
 area=F(a*n,4);b=n//2;k=ceil(F(b,a+2));k+=(b-k)%2
 assert k*(a-2)<=b<=k*(a+2)
 lo0=ceil(area+F(ceil(F(n,a+2)),76)); c=min(F(720,a+6),F(800,a+14))
 if a==7 and n>=40:c=max(c,F(720,17))
 lo=ceil(area+c*n/2880);hi=int(area+F(k,2));assert lo<=hi
 print('named comparison',2*a,n,'source',ceil(area),2*ceil(F(2*a,4))*ceil(F(n,4)),'old',lo0,hi,'new',lo,hi)
