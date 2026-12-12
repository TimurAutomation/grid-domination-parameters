"""Independent literal certificate replay for two final fixed rectangles."""
from pathlib import Path
from fractions import Fraction as F
from math import ceil,lcm
from itertools import product
import numpy as np,json,hashlib
def read(p):return json.loads(Path(p).read_bytes())
def grid(m,n):return np.array([[int(abs(i//n-j//n)+abs(i%n-j%n)<=1) for j in range(m*n)] for i in range(m*n)],dtype=np.int64)
def literal(A,q,f,k):
 a=np.array(f,dtype=np.int64);assert len(a)==len(A) and min(a)>=0 and min(A@a)>=q and sum(a)==k
root=Path('evidence/rectangle-hard-completion-20261209/inputs')
B=read('evidence/rectangle-hard-residue-inverse-20261209/inputs/rectangle-hard-residue-inverse.json')
C=read(root/'rectangle-hard-completion.json');Q=read(root/'rectangle-8x8-transfer-quotient.json')
P=read('evidence/rectangle-8x8-physical-close-20261209/inputs/rectangle-8x8-physical-close.json')
r=B['rows'][0];A=grid(5,18);rho=F(r['rho']);y=list(map(F,r['dual']));D=lcm(*(x.denominator for x in y))
Y=np.array([int(D*x) for x in y],dtype=np.int64);assert min(Y)>=0 and sum(Y)==D*rho and max(Y@A)<=D
I,J=r['I'],r['J'];assert I==np.flatnonzero(Y>0).tolist() and J==np.flatnonzero(Y@A==D).tolist()
K=[i for i in range(90) if i not in J]
U=np.array(r['annihilator'],dtype=np.int64);d=r['annihilator_den'];assert np.all((U@A[np.ix_(I,J)])%d==0)
base=U.sum(axis=1)%d;assert np.all((3*base)%d==0)
G=np.concatenate((U,-U@A[np.ix_(I,K)]),axis=1)%d
W=[int(Y[i]) for i in I]+[int(D-(Y@A)[j]) for j in K]
def enum_cost(W,b,fn):
 # Independent ordinary multiset of nonzero increments, no normal-form library.
 order=sorted(range(len(W)),key=lambda i:(W[i],i));z=[0]*len(W);count=0
 def rec(i,rem):
  nonlocal count
  if rem==0:count+=1;fn(z);return
  for k in range(i,len(order)):
   j=order[k];w=W[j]
   if w>rem:break
   z[j]+=1;rec(k,rem-w);z[j]-=1
 rec(0,b);return count
counts=[]
for q in (4,5):
 cap=ceil(q*rho);b=int(D*(cap-q*rho));valid=0
 def check(z):
  global valid
  if np.all((q*base+G@np.array(z,dtype=np.int64))%d==0):valid+=1
 cnt=enum_cost(W,b,check);assert valid==0;counts.append(cnt)
assert counts==[0,3288]
literal(A,3,r['ray'],62);literal(A,4,C['q4']['witness'],84);literal(A,2,r['seeds'][1]['f'],43)
print('5x18 PASS both all-residue exclusions and literal q2,q3,q4 seeds',counts,flush=True)
A=grid(8,8);Y=np.array(Q['weights'],dtype=np.int64);assert min(Y)>0 and sum(Y)==400 and np.all(Y@A==27)
R=np.array(Q['rows'],dtype=object);mods=np.array(Q['mods'],dtype=np.int64);assert np.all((R@A)%mods[:,None]==0)
base=np.asarray(R.sum(axis=1)%mods,dtype=np.int64);assert np.array_equal(base,Q['base']) and np.all(27*base%mods==0)
G=np.asarray((-R)%mods[:,None],dtype=np.int64)
X=np.array(B['rows'][1]['inverse'],dtype=np.int64);den=B['rows'][1]['inverse_den'];assert np.array_equal(X@A,den*np.eye(64,dtype=np.int64))
ray=np.array(Q['ray'],dtype=np.int64);literal(A,27,ray,400);assert np.all(A@ray==27)
f=root/'rectangle-8x8-potential.bin';assert hashlib.sha256(f.read_bytes()).hexdigest()==C['8x8']['potential_sha256']
d=np.fromfile(f,dtype='<u2').reshape(tuple(mods[::-1]));assert d[0,0,0,0]==0
# Independent tensor translation replay, not the producer's Dial arithmetic.
for j,w in enumerate(Y):
 z=tuple(-int(x) for x in G[:,j][::-1])
 assert np.all(np.roll(d,z,axis=(0,1,2,3))<=d+int(w))
cost=[int(d[tuple((q*base%mods)[::-1])]) for q in range(27)]
assert cost==C['8x8']['costs']
def lb(q):return (400*q+cost[q%27])//27
for row in P['rows']:
 q=row['q'];t=row['tail'];assert row['exact'] and t in (q,q+27)
 literal(A,t,row['witness'],lb(t))
 if t!=q:
  assert q==3 and t==30;literal(A,q,row['prefix_upper'],lb(q)+1)
 assert row['lower']==lb(q)
assert {row['q']%27 for row in P['rows']}==set(range(27))
# Independent full low-cost census at q3, without potential pruning.
q=3;compatible=0;bad=0
def check(z):
 global compatible,bad
 e=np.array(z,dtype=np.int64)
 if not np.all((G@e-q*base)%mods==0):return
 compatible+=1
 num=X@(q+e);assert np.all(num%den==0)
 a=num//den;assert np.array_equal(A@a,q+e)
 if min(a)<0:bad+=1
cnt=enum_cost(Y.tolist(),cost[3],check);assert compatible==bad==4
print('8x8 PASS full tensor inequalities',d.size*64,'q3 patterns',cnt,'signed',compatible,'all negative',bad,flush=True)
out=dict(status='PASS',five=dict(patterns=counts),eight=dict(states=int(d.size),edges=int(d.size*64),q3_patterns=cnt,q3_signed=compatible,q3_nonphysical=bad,costs=cost,exact_residues=27))
Path('rectangle-hard-final-replay.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
