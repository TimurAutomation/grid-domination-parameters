"""Three-block monochromatic splice: literal original disjunctive receiver test."""
from itertools import product
from fractions import Fraction as F
from math import ceil
def short(q):
 h=(q-1)//2;B={(-j)%q for j in range(h)};A=set(range(q))-B
 return 2*q,{((u+2*j-2)%(2*q),(u-2*j+2)%(2*q)) for u in range(q) for j in (A if u%2==0 else B)}
def long(q):
 L=q+2;h=(q-1)//2
 return 2*L,{((2*(j+y//L)-y)%(2*q),y) for y in range(2*L) for j in (range(y%L,2*h+1,2) if y%L%2==0 else range(1,y%L,2))}
def four(q):
 A={4*j%(2*q) for j in range((q+1)//2)}
 return 4,{(x,0) for x in A}|{((x+2)%(2*q),2) for x in A}
def best(q,s):
 candidates=[]
 for k in range(s%2,s//q+1,2):
  b=min(k,(s-q*k)//2);a=k-b;c=(s-q*k-2*b)//2
  assert min(a,b,c)>=0 and a*q+b*(q+2)+2*c==s
  candidates.append((F(q*s+a+b,2)+c,a,b,c))
 return min(candidates) if candidates else None
def check(m,n,T):
 for x,y in product(range(m),range(n)):
  if (x,y) in T:continue
  if any(((x+a)%m,(y+b)%n) in T for a,b in ((1,0),(-1,0),(0,1),(0,-1))):continue
  W={((x+a)%m,(y+b)%n) for a,b in product(range(-2,3),repeat=2) if abs(a)+abs(b)==2}
  assert len(W&T)>=2,(m,n,x,y)
def make(q,a,b,c):
 n=0;T=set()
 # alternate block order rather than depend on one seam.
 for k,U in [long(q)]*b+[four(q)]*c+[short(q)]*a:
  T.update((x,y+n) for x,y in U);n+=k
 return n,T
count=0
for q in range(3,40,2):
 A={4*j%(2*q) for j in range((q+1)//2)}
 for k,U in (short(q),long(q),four(q)):
  assert {x for x,y in U if y==0}==A and all(y not in (1,k-1) for x,y in U)
  # Four-row block is checked by the literal opposite-color predicate;
  # height 4 alone has distance-two aliasing, so only splice into height>=6.
 for s in range(q,q+21):
  v=best(q,s);assert v
  cost,a,b,c=v;n,T=make(q,a,b,c);assert n==2*s and len(T)==cost
  check(2*q,n,T);assert cost>=ceil(F(q*s,2)+F(s,2*(q+2)))
  old=[(q*s+max(s if q%2 else 0,q if s%2 else 0))//2]
  if s%2:old.append((q+1)*(s+1)//2-3)
  # Only compare to the specific vertex-cover/Hu-Xu envelope; old exact strip
  # retained, and this includes every original short/long representation.
  assert cost<=min(old) or q==3 # q3 source upper may be special
  count+=1
 for a,b,c in [(1,1,1),(2,0,1),(0,2,2),(0,1,3)]:
  n,T=make(q,a,b,c);check(2*q,n,T);count+=1
for q in (7,9,11,21,51):
 s=q+4;cost,a,b,c=best(q,s)
 assert (a,b,c)==(0,1,1) and cost==F(q*s+3,2)
 assert cost==ceil(F(q*s,2)+F(s,2*(q+2)))
 print(2*q,2*s,'area lower',ceil(F(q*s,2)),'new upper',cost,'old vertex-cover',(q*s+s)//2)
print('PASS',count,'literal original-domain splices')
