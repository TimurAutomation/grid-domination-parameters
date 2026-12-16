"""Exact controls for analytic quantized bridges; no size extrapolation."""
from itertools import product,combinations
from fractions import Fraction
def metric(x,y):return abs(x[0]-y[0])+abs(x[1]-y[1])
def Hmax(B):
 lo=min(y for x,y in B);hi=max(y for x,y in B)
 return {(x,y) for x in range(-2,4) for y in range(lo-2,hi+3) if (x+y)%2==0 and ((x,y) in B or sum(metric((x,y),b)==2 for b in B)>=2)}
def convex(B):
 b={y for x,y in B};assert all(x==y%2 for x,y in B)
 G=[sorted(y for y in b if y%2==p) for p in (0,1)];G=[g for g in G if g]
 assert all(all(v-u==2 for u,v in zip(g,g[1:])) for g in G)
 I={y+1 for g in G for y in g[:-1]}
 I.update(y for y in b if (y-1 in b)+(y+1 in b)==1)
 if len(G)==1:
  if len(G[0])==1:I.add(G[0][0])
 elif max(G[0])<min(G[1]) or max(G[1])<min(G[0]):
  l,r=sorted(G,key=lambda g:g[0]);gap=r[0]-l[-1];assert gap%2
  if gap==3:
   I.add(l[-1]+1)
   if len(r)==1:I.add(r[0]-1)
  elif gap>=5:I.update(g[0] for g in G if len(g)==1)
 return {(1-y%2,y) for y in I}
def check(B,T):
 assert len(T)<=len(B)
 assert all(any(metric(t,b)==1 for b in B) for t in T)
 assert all(any(metric(h,t)==1 for t in T) for h in Hmax(B)),(B,T)
count=0
for s,t,k,l in product(range(-6,7,2),range(-5,8,2),range(0,7),range(0,7)):
 if k+l==0:continue
 B={(0,s+2*j) for j in range(k)}|{(1,t+2*j) for j in range(l)}
 check(B,convex(B));count+=1
single=0
for k in range(1,11):
 for bits in product((0,1),repeat=k):
  if not any(bits):continue
  B={(0,2*j) for j,b in enumerate(bits) if b}
  check(B,{(x,y+1) for x,y in B});single+=1
B={(y%2,y) for y in (0,1,3,4)}
N={(x+dx,y+dy) for x,y in B for dx,dy in [(1,0),(-1,0),(0,1),(0,-1)]};H=Hmax(B)
assert not any(all(any(metric(h,t)==1 for t in T) for h in H) for T in combinations(N,4))
assert any(all(any(metric(h,t)==1 for t in T) for h in H) for T in combinations(N,5))
print('convex conversion',count,'single-column',single,'PASS; nonconvex cost 5 > 4')
def left(j):
 s=max(0,(j-5)//7+1);n=int(j-7*s==4)
 W=[(j-1,j-1,4)]+[(j-8-7*i,j-6-7*i,4) for i in range(s-1)] if s else []
 if n:W.append((3,3 if s==0 else 5,3))
 assert j<=7*s+3+n
 return W
def right(L,j):
 d=L-j;s=max(0,(d-8)//7+1);n=int(d-7*s==7)
 W=[(j+3,j+3,4)]+[(j+8+7*i,j+10+7*i,4) for i in range(s-1)] if s else []
 if n:W.append((L-4 if s==0 else L-6,L-4,3))
 assert d<=7*s+6+n
 return W
def no_clean(L):
 s=max(0,(L-4)//7);n=int(L==7*s+10)
 W=[(4+7*i,6+7*i,4) for i in range(s)]
 if n:W.append((4+7*s,6+7*s,3))
 assert L<=7*s+9+n
 return W
def disjoint(W,L):
 W=sorted(W)
 for i,(l,r,d) in enumerate(W):
  assert d<=l<=r<=L-1-d
  if i:assert l-W[i-1][1]>=5
windows=0
for L in range(1,300):
 W=no_clean(L);disjoint(W,L);assert all(1<=l<=L-4 and r==l+2 for l,r,d in W)
 for j in range(1,L-3):
  W=left(j);disjoint(W,L);assert all(r<=j-1 and 1<=l<j for l,r,d in W)
  W=right(L,j);disjoint(W,L);assert all(l>=j+3 and l<=L-4 for l,r,d in W)
  windows+=1
print('window controls',windows,'PASS')
def D(a):return 15 if a==7 else max(a+2,(a+19)//2)
checks=0
for a in (7,9,11,13,15,17,169,1001):
 for q in range(1,500):
  rmax=(720*q-1)//(80*min(a,10))
  for r in range(1,rmax+1):
   if a>=9:assert r<=q-1
   if a==7 and q==1:
    assert r==1 and (720*q-1-80*a)//80==1
    assert a-2+9+1<=D(a)
   else:assert a-3+4*r+9*q<=D(a)*q,(a,q,r)
   checks+=1
 assert D(a)>=a+2
 assert Fraction(4*720,80*min(a,10))+9<=D(a)
for a,b in [(15,17000),(17,19000),(19,210000),(15,1000000),(9,99),(11,182),(13,465)]:
 k=(b+a+1)//(a+2)
 if (k-b)%2:k+=1
 assert k*(a-2)<=b<=k*(a+2)
 target=Fraction(a*b,2)+Fraction(b,2*D(a))
 exact=(a*b+k)//2
 old=Fraction(a*b,2)+min(Fraction(b,2*(a+6)),Fraction(5*b,9*(a+14)))
 oldceil=-(-old.numerator//old.denominator)
 assert exact==-(-target.numerator//target.denominator)
 assert exact>oldceil
 print('exact',2*a,2*b,'old D lower',oldceil,'exact',exact,'gap',exact-oldceil)
print('bridge arithmetic',checks,'controls PASS')
