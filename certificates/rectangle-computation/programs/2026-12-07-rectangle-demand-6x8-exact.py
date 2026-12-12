"""Exact all-demand 6x8 family, stdlib-only exact certificate replay."""
import json, hashlib
from pathlib import Path
from fractions import Fraction as F
from itertools import product
src=Path('evidence/rectangle-demand-lattice-20261207/inputs/rectangle-demand-lattice.json')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='66b7df9a46aca01526d06cb6e9ef0ece1487d8d2958b21f698ae9a051b118183'
rec=next(r for r in json.loads(src.read_bytes())['records'] if (r['m'],r['n'])==(6,8))
A=[[int(abs(i//8-j//8)+abs(i%8-j%8)<=1) for j in range(48)] for i in range(48)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
y=[int(5*F(x)) for x in rec['dual']];v=[F(x) for x in rec['primal']]
ay=[dot(row,y) for row in A]
assert all(z>=0 for z in y) and sum(y)==56 and max(ay)<=5
assert sum(v)==F(56,5) and min(v)>=0 and min(dot(row,v) for row in A)>=1
I=[i for i in range(48) if y[i]>0]; J=[j for j in range(48) if ay[j]==5]
K=[j for j in range(48) if j not in J]
assert I==rec['I'] and J==rec['J'] and len(I)==len(J)==44
M=[[A[i][j] for j in J] for i in I]
B=[[int(r==s) for s in range(44)]+[-A[i][j] for j in K] for r,i in enumerate(I)]
costs=[y[i] for i in I]+[5-ay[j] for j in K]
assert set(costs)=={1,2}
# Only necessary modular/zero rows are needed for the lower proof, not an SNF sufficiency claim.
T=[
[96,-85,-11,38,67,-214,145,69,-11,58,-94,109,2,-214,-85,38,47,-111,-84,103,67,145,58,-172,-32,242,-17,-88,-145,2,199,-85,-82,-53,147,-2,-257,58,199,-22,5,-6,0,0],
rec['modular_rows'][0]['multipliers'],
[-1,0,1,-1,1,-1,0,1,1,0,-1,1,0,-1,0,-1,0,1,-1,0,1,0,0,-1,0,1,-1,0,1,0,1,0,-1,1,0,-1,-1,0,1,-1,1,-1,0,1],
[-2,1,1,-1,1,-1,-1,2,1,-1,-1,1,1,-1,1,-1,1,2,-2,-1,1,-1,-1,-1,-1,0,0,1,1,1,1,1,-1,1,-1,-1,0,-1,1,-1,1,-1,1,0]]
def sig(z):return (z[0]%2,z[1]%30,z[2],z[3])
zero=(0,0,0,0)
assert all(sig([dot(t,col) for t in T])==zero for col in zip(*M))
def add(a,b):return ((a[0]+b[0])%2,(a[1]+b[1])%30,a[2]+b[2],a[3]+b[3])
signatures=[sig([dot(t,col) for t in T]) for col in zip(*B)]
targets=[sig([-q*sum(t) for t in T]) for q in range(15)]
assert len(set(targets))==15 and sig([-15*sum(t) for t in T])==zero
dp=[{zero:()}]+[{} for _ in range(7)]
for d in range(8):
 for s,route in dp[d].items():
  for i,(t,w) in enumerate(zip(signatures,costs)):
   if d+w<=7:dp[d+w].setdefault(add(s,t),route+(i,))
gaps=[next(d for d in range(8) if t in dp[d]) for t in targets]
assert gaps==[0,4,3,7,6,5,4,3,2,6,5,4,3,7,6]
# Exact Gaussian elimination of active equations augmented with the row-operation identity.
R=[[F(x) for x in row]+[F(i==j) for j in range(44)] for i,row in enumerate(M)]
piv=[]
for j in range(44):
 k=next((k for k in range(len(piv),44) if R[k][j]),None)
 if k is None:continue
 i=len(piv);R[i],R[k]=R[k],R[i];t=R[i][j];R[i]=[x/t for x in R[i]]
 for k in range(44):
  if k!=i and R[k][j]:
   t=R[k][j];R[k]=[x-t*z for x,z in zip(R[k],R[i])]
 piv.append(j)
free=[i for i in range(44) if i not in piv]
assert len(free)==2 and len(piv)==42
# Independently verify row transformation; elimination preserves exact solution set.
assert all(dot(row[44:],col)==row[j] for row in R for j,col in enumerate(zip(*M)))
def patterns(target,k,lo=0,st=zero,path=()):
 if k==0:
  if st==target:yield path
  return
 for i in range(lo,48):
  if costs[i]<=k:yield from patterns(target,k-costs[i],i,add(st,signatures[i]),path+(i,))
def verify(q,f,c):
 assert len(f)==48 and min(f)>=0 and sum(f)==c
 assert all(sum(f[u*8+w] for u,w in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=u<6 and 0<=w<8)>=q for i,j in product(range(6),range(8)))
exceptions={}
for q in (8,15):
 count=0; integral=0; feasible=0
 for route in patterns(targets[q%15],gaps[q%15]):
  count+=1;x=[route.count(i) for i in range(48)]
  rhs=[q+dot(row,x) for row in B]
  c=[dot(row[44:],rhs) for row in R]
  if any(c[42:]):continue
  for a,h in product(range(q+1),repeat=2):
   z=[c[i]-R[i][free[0]]*a-R[i][free[1]]*h for i in range(42)]
   if not all(t.denominator==1 and 0<=t<=q for t in z):continue
   f=[0]*48
   for i,j in enumerate(piv):f[J[j]]=int(z[i])
   for j,t in zip(free,(a,h)):f[J[j]]=t
   for i,j in enumerate(K):f[j]=x[44+i]
   assert [dot(row,[f[j] for j in J]) for row in M]==rhs
   integral+=1
   if min(dot(row,f) for row in A)>=q:feasible+=1
 assert count>0 and feasible==0
 exceptions[q]={'patterns':count,'free_assignments':count*(q+1)**2,'integral_assignments':integral,'feasible':feasible}
data="""3 111111101101001201011100111001111011100111101111
4 120121101111002310111100211012110012000222011211
5 220221201111002310212200311002120013100223011221
6 131220402101202220311202302013021112101223022131
7 240230411112202230301302303113032102201214122141
8 241331402112103430312301313013131113201334122241
9 241331503212203420412302513014131114201326023242
10 350440602212204430512402513015041115201436032351
11 261440713203303340511504405115043203303326144071
12 370442622214202450512604505115042214303437044171
13 470550802223305550603503605126052215202538044362
14 471551803313305640623503715026152125302548144372
15 480651913314305550713604716027062216302549054382
16 281661826513315630633603726116274115511448344384
17 4a0661a1331540567081270570713806331630364a065392
18 4a1653a1431640477081380670812805431640574a1662a1
19 5a1670c1432560667090370680823907431640364b1663a3
20 5b0861c2441651567092280790813907432650465b1672b3
21 5c0862c3441751468092290890913907432660565c1681c3
22 5c1871d25416616780a2290790923a08541750474d1773c3
23 6c1882d15426507980a24906a1913a18432850486d1774c3
24 6c2882e06426608a80b24906b1913b19432950386e1775c4
25 6f1883e354186058a0b23b09a0b23b08542760686e1892e3
26 5e2991f47516716790c33b09a0b22c0a751871474f2883e5
27 6f1a91g365177178a0d23b09b0b24c0a651960585g1984f4
28 7e1ba1g0762661bc80d35a05d2a14c2b532b603a7g2877e4
29 8f1ab1h1653770aba0e25b07d1b14d1b542b604a7h1986f4
30 7h1aa3h36529707ac0d24d0ac0d24d0a6529707a7h1aa3h3
32 7i1bb2j37629808ac0e24e0bd0e34e0b7529807a7i2ab3i4
38 8k3dd2m4a729a1acd0h45f0cf1f34h1e972c916b7m2cc5k7
45 7p4ff2q8d91bd29bg0k54j0hg0j54k0hda1cc28b6q3ff3p9"""
# Missing residue 1 (q31) uses q1 plus zero-ray; store q1 explicitly.
data+="\n1 001000101000100000100001100001000001000101000100"
seeds={}
for line in data.splitlines():
 a,t=line.split();q=int(a);f=[int(c,36) for c in t]
 g=gaps[q%15]+5*int(q in (8,15))
 assert (56*q+g)%5==0
 c=(56*q+g)//5;verify(q,f,c);seeds[q]={'f':f,'cost':c}
assert seeds[30]['cost']==336
# All residues modulo 30 after the only exceptions; every demand below a seed is either <3 or one of the checked exceptions.
tail={r:min(q for q in seeds if q%30==r and q not in (8,15)) for r in range(30)}
for r,q in tail.items():assert all(t<3 or t in exceptions for t in range(r,q,30))
out=dict(status='PASS',scope='6x8 and transpose, all integer q>=3',rho='56/5',modular_rows=T,gaps=gaps,dp_counts=list(map(len,dp)),exceptions=exceptions,seeds=seeds,tail=tail,least_eventual_period=15,boundary='Exact one dimension class; no claim on other rectangles or source admission.')
Path('rectangle-demand-6x8-exact.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
print(json.dumps({k:out[k] for k in ('gaps','dp_counts','exceptions','tail','scope')}))
