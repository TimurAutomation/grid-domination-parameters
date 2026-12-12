"""Actual feasible torus controls for global corner cancellation and rotated defects."""
import json,itertools as I,math,sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
src=json.loads(Path(sys.argv[1]).read_bytes());C=dict(zip(map(tuple,src['keys']),src['values']))
xy=((1,1),(1,0),(0,0),(0,1));dirs=((0,1),(1,0),(0,-1),(-1,0))
def perm(m,f):return sum(1<<(f(j)%4) for j in range(4) if m>>j&1)
def charge(i,m,n,e,d):
 x,y,z=(perm(t,lambda j:j-i) for t in (m,n,e))
 return C[min((x,y,z,d),(perm(x,lambda j:-j),perm(z,lambda j:-j),perm(y,lambda j:-j),d))]
pairs=[(a,b) for a,b in I.combinations(list(I.product(range(4),repeat=2)),2) if 1<=abs(a[0]-b[0])+abs(a[1]-b[1])<=3]
def egcd(a,b):
 if not b:return a,1,0
 g,x,y=egcd(b,a%b);return g,y,x-(a//b)*y
def check(m,n,T,tag):
 assert all(0<=x<m and 0<=y<n for x,y in T)
 def sel(x,y):return (x%m,y%n) in T
 def sig(x,y):
  return sum(max(0,min(2,3-abs(a)-abs(b))) for a,b in I.product(range(-2,3),repeat=2) if sel(x+a,y+b))
 assert min(sig(x,y) for x,y in I.product(range(m),range(n)))>=2
 def pen(x,y):
  return sum(sel(x+a,y+b) and sel(x+c,y+d) for (a,b),(c,d) in pairs)
 P=sum(pen(x,y) for x,y in I.product(range(m),range(n)))
 tot=0
 # Both periods doubled for any parity; four copies of original.
 for a,b in I.product(range(2),repeat=2):
  masks={(i,j):sum(1<<p for p,(x,y) in enumerate(xy) if sel(a+2*i+x,b+2*j+y)) for i,j in I.product(range(m),range(n))}
  def M(i,j):return masks[i%m,j%n]
  star=0;pla=0;penalty=0
  for i,j in masks:
   c=M(i,j);N=M(i,j+1);E=M(i+1,j);S=M(i,j-1);W=M(i-1,j)
   dg=((M(i+1,j+1)>>2)&1,(M(i+1,j-1)>>3)&1,M(i-1,j-1)&1,(M(i-1,j+1)>>1)&1)
   sc=sum(charge(k,c,x,y,dg[k]) for k,(x,y) in enumerate(((N,E),(E,S),(S,W),(W,N))))
   assert 128*c.bit_count()+sc>=64
   star+=sc
   A,B,Q,D0=c,N,M(i+1,j+1),E
   pc=charge(0,A,B,D0,(Q>>2)&1)+charge(1,B,Q,A,(D0>>3)&1)+charge(2,Q,D0,B,A&1)+charge(3,D0,A,Q,(B>>1)&1)
   pp=pen(a+2*i,b+2*j)
   assert pc+pp<=0
   pla+=pc;penalty+=pp
  assert star==pla and sum(v.bit_count() for v in masks.values())==4*len(T)
  assert 128*4*len(T)+star>=64*m*n
  tot+=penalty
 assert tot==4*P and P<=512*len(T)-64*m*n
 g,p,q=egcd(m,n);c=p*m-q*n;h=2*m*n//g
 def reduce(u,v):
  a,b=divmod(u,g);return b,(v-a*c)%h
 occ=Counter(reduce(x+y+du,x-y+dv) for x,y in T for du,dv in I.product(range(-2,2),repeat=2))
 assert sum(occ.values())==16*len(T) and len(occ)<=2*m*n
 O=sum(k-1 for k in occ.values());H=2*m*n-len(occ);delta=F(len(T))-F(m*n,8)
 assert O-H==16*delta and 9*O<=8*P
 if m%2 and n%2:
  for i in range(g):
   counts=[k for (u,v),k in occ.items() if u==i];o=sum(k-1 for k in counts);hh=h-len(counts)
   assert (o-hh)%4==2 and o+hh>=2
  assert delta>=F(9*g,4024)
 return {'m':m,'n':n,'towers':len(T),'pair_budget':P,'holes':H,'overlap_excess':O,'delta':str(delta),'tag':tag}
out=[]
for m,n in ((8,8),(8,12),(12,16),(5,7),(7,7),(9,15),(12,9),(10,14),(6,11)):
 mm=4*((m+3)//4);nn=4*((n+3)//4)
 T={(min(x,m-1),min(y,n-1)) for x,y in I.product(range(mm),range(nn)) if x%2==0 and y%2==0 and (x+y)%4==0}
 out.append(check(m,n,T,'Qiao fold construction'))
for m in (6,10,14):
 a=m//2;h=(a-1)//2;B={2*j*h%a for j in range(h)};A=set(range(a))-B
 T={((u+2*j+2)%m,(u-2*j)%m) for u in range(a) for j in (A if u%2==0 else B)}
 out.append(check(m,m,T,'prior exact even-square construction'))
T={(x,y) for x,y in I.product(range(8),repeat=2) if x%2==0 and y%2==0 and (x+y)%4==0}
T.add((1,0));extra=check(8,8,T,'one added adjacent tower')
assert extra['pair_budget']>0
out.append(extra)
assert all(x['pair_budget']==0 for x in out[:3])
print(json.dumps({'result':'PASS','actual_controls':out,'scope':'Every global charge incidence, four doubled-torus partitions, literal pair-window count, half-cell quotient multiplicity, odd gcd residue. Finite controls supplement analytic all-size proof.'}))
