"""Periodic exact normal recurrence and general boundary path repair."""
from itertools import product
from functools import lru_cache
from pathlib import Path
import math
root=Path(__file__).parent
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def K(a):return tuple(a[i-1]+a[i]+a[(i+1)%len(a)] for i in range(len(a)))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def profile(L,h):
 assert h%2==1
 a=(0,)*L;b=(1,)+(0,)*(L-1);P=[b]
 for _ in range(h):a,b=b,sub(K(b),a);P.append(b)
 assert len(set(b))==1 and b[0]>0
 t=b[0];d=tuple(tuple((-1)**i*x for x in P[h-1-i]) for i in range(h))
 return t,d
def greedy(ds):
 a=list(ds);z=[0]*len(a)
 for i in range(len(a)):
  v=max(0,a[i]);j=min(i+1,len(a)-1);z[j]+=v
  for k in range(max(0,j-1),min(len(a),j+2)):a[k]-=v
 assert max(a,default=0)<=0
 return sum(z),z
def dual(ds):
 f=[0]*(len(ds)+3)
 for i,v in enumerate(ds):f[i+3]=max(f[i+2],f[i]+v)
 return f[-1]
for n in range(1,8):
 for ds in product(range(3),repeat=n):
  assert greedy(ds)[0]==dual(ds)
print('path repair primal-dual controls',sum(3**n for n in range(1,8)),flush=True)
for L,period in [(3,4),(4,6),(5,10)]:
 a=(0,)*L;b=(L-1,)+(-1,)*(L-1);start=(a,b);zeros=[]
 for j in range(period):
  assert max(map(abs,b))<=L-1
  if not any(b):zeros.append(j)
  a,b=b,sub(K(b),a)
 assert (a,b)==start
 print('period',L,period,'zeros',zeros,flush=True)
def points(h):return tuple((0,j) for j in range(h-1,0,-1))+((0,0),)+tuple((j,0) for j in range(1,h))
def raw_side(d,l,p):
 L=len(d[0]);k,j=divmod(l,L)
 return k*sum(map(sum,d))+sum(row[(p+i)%L] for row in d for i in range(j))
def corner(t,d,m,n,p,q,b,r):
 h=len(d);L=len(d[0])
 def f(i,j):return t+(d[i][(p+(n-1-j if r else j))%L] if i<h else 0)+(d[j][(q+(m-1-i if b else i))%L] if j<h else 0)
 ds=[]
 for i,j in points(h):
  w=sum(f(x,y) for x,y in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if x>=0 and y>=0)
  ds.append(max(0,5*t-w))
 assert greedy(ds)[0]==dual(ds)
 return greedy(ds)
@lru_cache(None)
def opt(L,h,m,n):
 t,d=profile(L,h);R=[raw_side(d,n,p) for p in range(L)];V=[raw_side(d,m,p) for p in range(L)]
 C=[[[corner(t,d,m,n,p,q,b,r)[0] for q in range(L)] for p in range(L)] for b,r in product(range(2),repeat=2)]
 best=None
 for a,b in product(range(L),repeat=2):
  x,c=min((V[c]+C[0][a][c]+C[2][b][c],c) for c in range(L))
  y,e=min((V[e]+C[1][a][e]+C[3][b][e],e) for e in range(L))
  val=(t*m*n+R[a]+R[b]+x+y,(a,b,c,e))
  if best is None or val<best:best=val
 return best
def literal(L,h,m,n):
 t,d=profile(L,h);value,ps=opt(L,h,m,n)
 f=[[t]*n for _ in range(m)]
 for s,p in enumerate(ps):
  for j in range(n if s<2 else m):
   for i,row in enumerate(d):
    x,y=((i,j),(m-1-i,j),(j,i),(j,n-1-i))[s];f[x][y]+=row[(p+j)%L]
 assert min(map(min,f))>=0
 def load(i,j):return sum(f[x][y] for x,y in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=x<m and 0<=y<n)
 expected=set()
 for b,r in product(range(2),repeat=2):
  _,z=corner(t,d,m,n,ps[b],ps[2+r],b,r)
  for i,j in points(h):
   x,y=(m-1-i if b else i,n-1-j if r else j);expected.add((x,y))
  for (i,j),v in zip(points(h),z):
   x,y=(m-1-i if b else i,n-1-j if r else j);f[x][y]+=v
 assert all(load(i,j)>=5*t for i,j in product(range(m),range(n)))
 assert sum(map(sum,f))==value
 return value
cases=0
for L,hs in [(3,(1,3,5,7,9,11)),(4,(5,11,17)),(5,(9,19,29))]:
 for h in hs:
  t,d=profile(L,h);assert t+2*min(0,*(x for row in d for x in row))>=0
  for i in range(h+1):
   for j in range(L):
    load=sum((d[i][k] if i<h else 0) for k in ((j-1)%L,j,(j+1)%L))+(d[i-1][j] if i else 0)+(d[i+1][j] if i+1<h else 0)
    assert load>=(t if i==0 else 0)
  for m,n in [(2*h+2,2*h+2),(2*h+3,2*h+4),(2*h+3+L,2*h+4),(2*h+3,2*h+4+L)]:
   literal(L,h,m,n);cases+=1
  print('layer',L,h,'q',5*t,'side',sum(map(sum,d)),'/',L,flush=True)
print('literal rectangles',cases,flush=True)
# Existing exact previous envelope, no old searches repeated.
p=root/'check-exact-corner-and-phases.py';z=p.read_text(encoding='utf-8')
env={'__file__':str(p)}
exec(z[:z.index('for d in product(range(5)')],env)
exec(z[z.index('def raw_side('):z.index('index={}\nfor r in data')],env)
env['index']={(r['t'],r['m'],r['n']):r for r in env['data']['rows']}
exec(z[z.index('def entry('):z.index('# Exact q15/20/25 donor effects')],env)
for L,h in [(3,3),(4,5),(3,5)]:
 t,d=profile(L,h);q=5*t
 for m,n in [(100,100),(500,700),(1000,1000)]:
  old=min(env['envelope'](m,n,q-105*k,1)+k*(21*m*n+12*(m+n)+64) for k in range(q//105+1))
  new=opt(L,h,m,n)[0]
  print('comparison',q,m,n,old,new,old-new,flush=True)
print('PASS')
