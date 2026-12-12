"""Exact local perfect-core identities, complete 5x5 torus enumeration,
and literal reversible pumping of already certified rectangular witnesses.
The universal bounded-defect/period theorem is analytic, not interpolation."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
import hashlib,json,ast,struct,zlib
from collections import Counter

def pin(p,s):
 p=Path(p); assert hashlib.sha256(p.read_bytes()).hexdigest()==s;return p
def norm(a):
 a=list(map(F,a))
 while len(a)>1 and not a[-1]:a.pop()
 return a
def add(a,b):
 return norm([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def scale(a,c):return norm([x*c for x in a])
def mul(a,b):
 z=[F(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):z[i+j]+=x*y
 return norm(z)
def compose(a,b):
 z=[F(0)]
 for x in reversed(a):z=add(mul(z,b),[x])
 return z
def divmod_poly(a,b):
 a=norm(a);b=norm(b);q=[F(0)]*max(1,(len(a)-len(b)+1))
 while a!=[0] and len(a)>=len(b):
  k=len(a)-len(b);c=a[-1]/b[-1];q[k]+=c
  a=add(a,[F(0)]*k+scale(b,-c))
 return norm(q),a
T=[[F(2)],[F(0),F(1)]]
for k in range(2,18):T.append(add(mul([0,1],T[-1]),scale(T[-2],-1)))
Fp={p:add(add([1],T[p]),compose(T[p],[-1,-1])) for p in (11,13,17)}
A=scale([0,2,-10,-15,15,26,4,-10,-10,-5,-1],F(1,11))
B=scale([-2,12,3,-18,-8,4,6,4,1],F(1,13))
C=[F(1,17)]
G=mul(mul(mul([0,1],[-1,1]),[1,1]),mul([2,1],[-1,1,1]))
assert add(add(mul(A,Fp[11]),mul(B,Fp[13])),mul(C,Fp[17]))==G
# Independent negative mutation.
assert add(add(mul(add(A,[1]),Fp[11]),mul(B,Fp[13])),mul(C,Fp[17]))!=G
assert max(len(a)-1+p for a,p in ((A,11),(B,13),(C,17)))==21
# x^6 G(x+x^-1) via a literal Laurent expansion.
H=[F(0)]*13
from math import comb
for k,g in enumerate(G):
 for j in range(k+1):H[6+k-2*j]+=g*comb(k,j)
H=norm(H)
factor=[1]
for v in ([1,1],[1,1],[1,0,1],[1,-1,1],[1,1,1],[1,1,1,1,1]):factor=mul(factor,v)
assert H==factor
dividend=[F(-1),F(-1)]+[F(0)]*58+[F(1),F(1)]
Q,rem=divmod_poly(dividend,H);assert rem==[0] and len(Q)==50 and mul(Q,H)==dividend
# Exact spectral residue support; rational factorization over cyclotomic x^5,
# x^12. Direct finite 5x5 torus classification is independent.
P=list(product(range(3),repeat=5))
def nextrow(a,b):return tuple(2-a[i]-b[i]-b[(i-1)%5]-b[(i+1)%5] for i in range(5))
found=set()
for a,b in product(P,repeat=2):
 rows=[a,b]
 for i in range(3):
  c=nextrow(rows[-2],rows[-1])
  if min(c)<0 or max(c)>2:break
  rows.append(c)
 if len(rows)!=5 or nextrow(rows[-2],rows[-1])!=a or nextrow(rows[-1],a)!=b:continue
 assert all(rows[i][j]+rows[(i-1)%5][j]+rows[(i+1)%5][j]+rows[i][(j-1)%5]+rows[i][(j+1)%5]==2 for i,j in product(range(5),repeat=2))
 found.add(tuple(v for row in rows for v in row))
expected=set()
codes=[tuple(int((i+s*j)%5==r) for i,j in product(range(5),repeat=2)) for s in (2,-2) for r in range(5)]
for a,b in combinations_with_replacement(codes,2):expected.add(tuple(x+y for x,y in zip(a,b)))
assert len(found)==len(expected)==55 and found==expected

# Literal periodic witness pumping, with old source definitions only, no solver.
import numpy as np
from math import ceil
src=pin('programs/2026-12-07-rectangle-residue-upper.py','5f39bdd50173b85a8b1d855e37f36afe678ff5167c43561874b7e5f6911de11d')
data=pin('evidence/rectangle-corner-patch-upper-20261207/inputs/rectangle-corner-patch-results.json','7b66df5ab1faf7e9b97a0e53189257bf7daffaf0dbbeb38862b3d786a59a7ad6')
D=dict(struct.iter_unpack('<QB',zlib.decompress(pin('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib','bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677').read_bytes())))
tree=ast.parse(src.read_text(encoding='utf-8'))
exec(compile(ast.Module(body=[x for x in tree.body if isinstance(x,ast.FunctionDef)],type_ignores=[]),str(src),'exec'),globals())
records={(r['m']%5,r['n']%5):r for r in json.loads(data.read_text())['records']}
def oriented(a,c):return a[::(-1 if c&2 else 1),::(-1 if c&1 else 1)]
def build(m,n):
 r=records[m%5,n%5];phi=r['phase']
 f,_=witness(n,m,2,phi) if r['transpose'] else witness(m,n,2,phi)
 if r['transpose']:f=f.T.copy()
 f=f.copy()
 for c,a in enumerate(r['patches']):oriented(f,c)[:5,:5]=np.array(a,dtype=np.int32)
 return f
def literal(f):
 m,n=f.shape
 assert np.min(f)>=0 and np.max(f)<=2
 return all(sum(int(f[x,y]) for x,y in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=x<m and 0<=y<n)>=2 for i in range(m) for j in range(n))
def excess(f,i,j):
 m,n=f.shape
 return sum(int(f[x,y]) for x,y in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=x<m and 0<=y<n)-2
K=3**9
def code(a):
 z=0
 for x in a:z=3*z+int(x)
 return z
def side_slack(f,j):
 A,B,C=[code(f[:9,k]) for k in (j-1,j,j+1)]
 w=int(f[0,j])+sum(excess(f,i,j) for i in range(9))
 return w-1-D.get(A*K+B,0)+D.get(B*K+C,0)
def check(f):
 m,n=f.shape; assert min(m,n)>=18 and literal(f)
 # Global defect budget across four strips, all orientations fixed.
 sides=[f,f[::-1,:],f.T,f.T[::-1,:]]
 ss=[sum(side_slack(z,j) for j in range(9,z.shape[1]-9)) for z in sides]
 core=sum(excess(f,i,j) for i in range(9,m-9) for j in range(9,n-9))
 assert min(ss)>=0 and core>=0 and sum(ss)+core<=40
 good=[j for j in range(10,n-10) if side_slack(f,j)==side_slack(f[::-1,:],j)==0 and all(excess(f,i,j)==0 for i in range(9,m-9))]
 good=set(good)
 # Find actual repeated adjacent full-column state in one all-good interval.
 choices=[(a,b) for a in range(11,n-16) for b in range(a+1,min(n-10,a+16)) if all(j in good for j in range(a,b)) and np.array_equal(f[:,a-1:a+1],f[:,b-1:b+1])]
 assert choices
 a,b=min(choices,key=lambda z:z[1]-z[0]);l=b-a
 cut=np.concatenate([f[:,:a],f[:,b:]],axis=1)
 grow=np.concatenate([f[:,:b],f[:,a:b],f[:,b:]],axis=1)
 assert literal(cut) and literal(grow)
 delta=2*(m+1)*l
 assert 5*(int(f.sum())-int(cut.sum()))==delta and 5*(int(grow.sum())-int(f.sum()))==delta
 assert l%5==0 or delta%5==0
 return dict(m=m,n=n,length=l,slack=ss,core=core,removed_mass=int(f.sum())-int(cut.sum()))
tests=[]
for m,n in product(range(19,24),range(39,44)):
 f=build(m,n);tests.append(check(f))
# Width18 zero-length vertical side test and transposed rectangular splice.
tests.append(check(build(18,43)));tests.append(check(build(43,19).T.copy()))
# Check wrong splice changes some actual neighborhood or exact mass.
f=build(19,39);negative=False
for a in range(11,19):
 cut=np.concatenate([f[:,:a],f[:,a+1:]],axis=1)
 if not literal(cut) or 5*(int(f.sum())-int(cut.sum()))!=2*(f.shape[0]+1):negative=True;break
assert negative
res=dict(status='PASS',polynomial={'G':[str(x) for x in G],'bezout':[list(map(str,v)) for v in (A,B,C)],'H':list(map(str,H)),'quotient':list(map(str,Q)),'radius':21,'periodic_relation_radius':220,'local_5_classification_radius':300},torus={'pairs_tested':len(P)**2,'solutions':len(found),'exact_patterns':[list(x) for x in sorted(found)]},pumping={'literal_tests':tests,'count':len(tests),'lengths':dict(Counter(r['length'] for r in tests)),'wrong_splice_rejected':negative},mutation_rejected=True,boundary='Exact finite identities and torus enumeration; universal local periodicity and pumping theorem proved analytically in report. No claim all seed optima evaluated.')
Path('rectangle-perfect-core-certificate.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(json.dumps({'status':'PASS','torus_pairs':len(P)**2,'torus_solutions':len(found),'pumping_tests':len(tests),'pump_lengths':res['pumping']['lengths'],'polynomial_radius':21,'negative_controls':2}))
