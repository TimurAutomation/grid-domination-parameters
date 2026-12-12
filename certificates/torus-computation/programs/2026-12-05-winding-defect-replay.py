"""Independent torus winding-cycle and actual defect controls.
The analytic proof is all-size; finite tests check literal quotient geometry.
"""
import json,itertools as I,math,sys
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
def egcd(a,b):
 if not b:return a,1,0
 g,x,y=egcd(b,a%b);return g,y,x-(a//b)*y
def quotient(m,n):
 g,p,q=egcd(m,n);c=p*m-q*n;h=2*m*n//g
 def reduce(u,v):
  a,b=divmod(u,g);return b,(v-a*c)%h
 return reduce,g,h
def cycles(m,n,axis):
 red,g,h=quotient(m,n)
 L=m if axis==0 else n;K=n if axis==0 else m;sign=1 if axis==0 else -1
 seen=set();rows=[]
 for j in range(K):
  x=2*j;y=0;walk=[]
  for k in range(L):
   walk.extend(((x+k,y+sign*k),(x+k+1,y+sign*k)))
  q=[red(*v) for v in walk]
  assert len(set(q))==2*L and not seen.intersection(q)
  seen.update(q)
  assert red(x+L,y+sign*L)==red(x,y)
  rows.append(walk)
 assert len(seen)==2*m*n
 return rows
# Clean adjacent half-cells with unique covering tiles cannot have
# opposite tile-color. Check all literal possible pairs of tiles.
def contains(t,h):return all(-2<=x-y<2 for x,y in zip(h,t))
checks=0
for du,dv in ((1,0),(0,1),(0,-1),(-1,0)):
 p=(0,0);q=(du,dv)
 for a,b in I.product(I.product(range(-4,5),repeat=2),repeat=2):
  if (a[0]-a[1])%2 or (b[0]-b[1])%2:continue
  if contains(a,p) and contains(b,q) and (a==b or (not contains(a,q) and not contains(b,p))):
   assert a[0]%2==b[0]%2
   checks+=1
def test(m,n,T):
 red,g,h=quotient(m,n)
 assert min(sum(max(0,min(2,3-abs(a)-abs(b))) for a,b in I.product(range(-2,3),repeat=2) if ((x+a)%m,(y+b)%n) in T) for x,y in I.product(range(m),range(n)))>=2
 occ=Counter(red(x+y+a,x-y+b) for x,y in T for a,b in I.product(range(-2,2),repeat=2))
 assert sum(occ.values())==16*len(T)
 O=sum(k-1 for k in occ.values());H=2*m*n-len(occ);delta=F(len(T))-F(m*n,8)
 P=0
 # pair orbits by oriented displacement with canonical positive half
 for dx,dy in I.product(range(-3,4),repeat=2):
  if not (dx>0 or dx==0 and dy>0) or not 1<=abs(dx)+abs(dy)<=3:continue
  P+=sum(((x+dx)%m,(y+dy)%n) in T for x,y in T)*(4-abs(dx))*(4-abs(dy))
 assert O-H==16*delta and P<=512*delta and 9*O<=8*P
 out=[]
 for axis,L,K in ((0,m,n),(1,n,m)):
  cc=cycles(m,n,axis);bad=[sum(occ[red(*p)]!=1 for p in c) for c in cc]
  assert sum(bad)==H+sum(v>1 for v in occ.values())
  if L%2:assert min(bad)>=1
  out.append({'axis':axis,'cycles':len(cc),'length':2*L,'odd_winding':bool(L%2),'minimum_bad':min(bad)})
 M=max(n if m%2 else 0,m if n%2 else 0,2*g if m%2 and n%2 else 0)
 assert H+O>=M and delta>=F(9*M,8048)
 return {'m':m,'n':n,'towers':len(T),'holes':H,'overlap_excess':O,'pair_budget':P,'delta':str(delta),'cycles':out,'lower_defect':str(F(9*M,8048))}
# Full partition arithmetic on every small actual torus dimension,
# actual feasible configurations include odd-even, coprime odd-odd,
# known compatible packings, and prior exact even squares.
for m,n in I.product(range(5,16),repeat=2):
 for axis in (0,1):cycles(m,n,axis)
rows=[]
for m,n in ((5,7),(7,7),(9,15),(9,14),(12,9),(7,20),(8,12),(12,16),(10,14),(6,11),(13,17)):
 mm=4*((m+3)//4);nn=4*((n+3)//4)
 T={(min(x,m-1),min(y,n-1)) for x,y in I.product(range(mm),range(nn)) if x%2==0 and y%2==0 and (x+y)%4==0}
 rows.append(test(m,n,T))
for m in (6,10,14):
 a=m//2;h=(a-1)//2;B={2*j*h%a for j in range(h)};A=set(range(a))-B
 T={((u+2*j+2)%m,(u-2*j)%m) for u in range(a) for j in (A if u%2==0 else B)}
 rows.append(test(m,m,T))
assert all(r['lower_defect']=='0' for r in rows if r['m']%2==r['n']%2==0)
# A different parity tile may contain a neighboring cell only if at
# least one of the two cells is also covered by the other tile.
assert contains((0,0),(0,0)) and contains((1,1),(1,0)) and contains((0,0),(1,0))
out={'result':'PASS','local_unique_color_checks':checks,'cycle_partition_dimensions':121,'actual_controls':rows,'scope':'Literal original half-cell quotient, all winding cycle partitions, actual feasible coverage and previous pair budget. All-size winding argument analytic.'}
Path('winding-defect-replay.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
print(json.dumps(out))
