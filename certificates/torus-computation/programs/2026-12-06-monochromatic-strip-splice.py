"""Original monochromatic strip row theorem, exact periodic block and splice.
All-parameter proof is analytic; physical geometry replay provides controls."""
import itertools as I, math,json
from pathlib import Path
from fractions import Fraction as F
def longblock(q):
 h=(q-1)//2;L=q+2;n=2*L
 T=set()
 for y in range(n):
  b,r=divmod(y,L)
  J=range(r,2*h+1,2) if r%2==0 else range(1,r,2)
  for j in J:T.add(((2*(j+b)-y)%(2*q),y))
 return n,T
def shortblock(q):
 h=(q-1)//2;B={(-j)%q for j in range(h)};A=set(range(q))-B;n=2*q
 T={((u+2*j-2)%n,(u-2*j+2)%n) for u in range(q) for j in (A if u%2==0 else B)}
 return n,T
def seam(q,n,T):
 assert {x for x,y in T if y==0}=={4*k%(2*q) for k in range((q+1)//2)}
 assert all(y not in (1,n-1) for x,y in T)
def check(q,n,T,exact_lower=None):
 m=2*q
 assert all((x+y)%2==0 for x,y in T)
 # Direct all original odd receivers covered by an actual distance1 tower.
 for y in range(n):
  for x in range(1-y%2,m,2):
   assert any(((x+a)%m,(y+b)%n) in T for a,b in ((1,0),(-1,0),(0,1),(0,-1)))
 t=[sum(y==r for x,y in T) for r in range(n)]
 e=[2*t[r]+t[(r-1)%n]+t[(r+1)%n]-q for r in range(n)]
 assert min(e)>=0 and sum(e)==4*len(T)-q*n
 assert sum(e)>=math.ceil(F(n,q+2))
 if exact_lower is not None:assert len(T)==exact_lower
 return {'q':q,'n':n,'towers':len(T),'excess':sum(e),'nonzero_rows':sum(v>0 for v in e)}
def splice(q,a,b):
 n=0;T=set()
 for c in [shortblock(q)]*a+[longblock(q)]*b:
  k,U=c;seam(q,k,U)
  T|={(x,y+n) for x,y in U};n+=k
 return n,T
def coeff(q,s):
 L=q+2;k=math.ceil(F(s,L));k+=(s-k)%2
 if k*q>s:return None
 b=(s-q*k)//2;a=k-b
 assert a>=0 and b>=0 and a*q+b*L==s
 return a,b,k
controls=[];arithmetic=0;families=[]
for q in range(3,62,2):
 h=(q-1)//2;L=q+2
 n,T=longblock(q);seam(q,n,T);r=check(q,n,T,2*(h+1)**2)
 assert r['excess']==2 and r['nonzero_rows']==2
 n,T=shortblock(q);seam(q,n,T);check(q,n,T,(q*q+1)//2)
 for a,b in ((2,0),(1,1),(0,2),(2,3),(0,4),(3,0)):
  n,T=splice(q,a,b);r=check(q,n,T)
  assert len(T)==(q*n+2*(a+b))//4
  if a+b==2:
   assert n%4==0 and F(len(T))-F(q*n,4)==1
   families.append([2*q,n,len(T)])
  controls.append(r|{'a':a,'b':b})
 # Exact representability and least-block formula; arithmetic checks only.
 for s in range(q,2*q*L+1):
  c=coeff(q,s)
  if s>=q*q-1:assert c is not None
  if c:
   a,b,k=c
   assert F(q*s+k,2)==math.ceil(F(q*s,2)+F(s,2*L))
  arithmetic+=1
 # Representative large lengths, not a width sweep or exhaustive global proof.
 for s in (q*q-1,q*q,q*q+1,2*q*L+1):
  a,b,k=coeff(q,s);n,T=splice(q,a,b)
  controls.append(check(q,n,T,math.ceil(F(q*n,4)+F(n,4*L)))|{'a':a,'b':b})
out={'result':'PASS','controls':controls,'arithmetic_checks':arithmetic,'exact_unrestricted_two_block_families':families,
 'scope':'q odd>=3,m=2q, even n. Exact monochromatic lower ceil(q*n/4+n/(4*(q+2))), attained whenever n/2=a*q+b*(q+2) including all n>=2(q^2-1). Compatible original blocks, exact unrestricted gamma=mn/8+1 for n=2m,2m+4,2m+8 by prior area rigidity. General mixed optimum remains open.'}
Path('monochromatic-strip-splice.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
print(json.dumps({'result':'PASS','controls':len(controls),'arithmetic_checks':arithmetic,'exact_two_block_controls':len(families),'max_q':61,'example_q5': [v for v in families if v[0]==10]}))
