"""Exact arbitrary odd-depth uniform collars; compare strong retained uppers."""
from pathlib import Path
from itertools import product
from fractions import Fraction
import hashlib,json
root=Path(__file__).parent
def seq(h):
 D=[1,3]
 for i in range(2,h+1):D.append(3*D[-1]-D[-2])
 return D
def formula(h,m,n):
 assert h%2==1 and min(m,n)>=2*h+2
 D=seq(h);t=D[h];d=[(-1)**i*D[h-1-i] for i in range(h)]
 s=sum(d);assert 5*s==t+D[h-1]+1
 repair=2*D[h-1]+2*sum(D[h-1-i] for i in range(4,h,4))
 return t*m*n+2*s*(m+n)+4*repair,t,d,s,repair
def literal(h,m,n):
 U,t,d,s,R=formula(h,m,n)
 assert 3*d[0]+(d[1] if h>1 else 0)==t
 for i in range(1,h):assert d[i-1]+3*d[i]+(d[i+1] if i+1<h else 0)==0
 assert d[-1]==1 and t+2*min(0,*d)>=0
 f=[[t+(d[i] if i<h else 0)+(d[m-1-i] if m-1-i<h else 0)+(d[j] if j<h else 0)+(d[n-1-j] if n-1-j<h else 0) for j in range(n)] for i in range(m)]
 def cross(i,j):return [(x,y) for x,y in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=x<m and 0<=y<n]
 def load(i,j):return sum(f[x][y] for x,y in cross(i,j))
 actual_def={(i,j):max(0,5*t-load(i,j)) for i,j in product(range(m),range(n))}
 expected={}
 for b,r in product(range(2),repeat=2):
  def pos(i,j):return (m-1-i if b else i,n-1-j if r else j)
  expected[pos(0,0)]=2*d[0]
  for i in range(2,h,2):
   expected[pos(0,i)]=d[i];expected[pos(i,0)]=d[i]
  # Share corner with first positive receivers; pair later positive receivers.
  def add(i,j,v):
   assert v>=0
   x,y=pos(i,j);f[x][y]+=v
  first=d[2] if h>=3 else 0
  add(0,0,2*d[0]-2*first);add(0,1,first);add(1,0,first)
  for i in range(4,h,4):
   nxt=d[i+2] if i+2<h else 0
   add(0,i+1,nxt);add(i+1,0,nxt)
   add(0,i,d[i]-nxt);add(i,0,d[i]-nxt)
 assert all(v==expected.get(p,0) for p,v in actual_def.items())
 assert min(map(min,f))>=0
 assert all(load(i,j)>=5*t for i,j in product(range(m),range(n)))
 assert sum(map(sum,f))==U
 return U
controls=0
for h in range(1,16,2):
 for m,n in [(2*h+2,2*h+2),(2*h+3,2*h+7),(3*h+5,4*h+9)]:
  literal(h,m,n);controls+=1
# Exact inequality S=ceil(alpha*t), alpha=(5-sqrt5)/10:
# 0<S-alpha*t<1/5; prove via recurrence in document, check integer
# squared inequalities without floating point (alpha*t=(5t-sqrt(5)t)/10).
for h in range(1,102,2):
 D=seq(h);t=D[h];s=(t+D[h-1]+1)//5
 # 10s>5t-sqrt(5)t, and 10(s-1)<5t-sqrt(5)t
 assert 5*t-10*s>=0 and (5*t-10*s)**2<5*t*t
 assert 5*t-10*(s-1)>0 and (5*t-10*(s-1))**2>5*t*t
 if h>=3:assert 10*s<3*t
print('literal odd-depth controls',controls,'exact rounding controls',51,flush=True)
# Reuse only independently validated previous envelope definitions, not their searches.
p=root/'check-exact-corner-and-phases.py';z=p.read_text(encoding='utf-8')
env={'__file__':str(p)}
# load pinned data, repair definitions; skip the independent test loops
exec(z[:z.index('for d in product(range(5)')],env)
exec(z[z.index('def raw_side('):z.index('index={}\nfor r in data')],env)
env['index']={(r['t'],r['m'],r['n']):r for r in env['data']['rows']}
exec(z[z.index('def entry('):z.index('# Exact q15/20/25 donor effects')],env)
examples=[]
for h,m,n in [(3,100,100),(3,500,700),(3,1000,1000),(5,100,100),(5,500,700),(5,1000,1000)]:
 U,t,d,s,R=formula(h,m,n)
 old=env['envelope'](m,n,5*t,1)
 prof=env['profile'](m,n,t)
 new=min(old,U);examples.append((h,5*t,m,n,old,U,new,prof))
 print('h,q,m,n,old,new collar,envelope,old profile',examples[-1],flush=True)
assert any(new<old for h,q,m,n,old,U,new,prof in examples)
print('PASS general odd-depth theorem and actual comparisons',flush=True)
