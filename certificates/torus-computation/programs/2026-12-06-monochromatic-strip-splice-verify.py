"""Independent replay using recurrence-generated long block and literal clipped signals.
Verify original controls, actual seams in both block orders, and exact arithmetic.
No optimizer or assumption that unrestricted optima are monochromatic."""
import sys,json,hashlib,math
from pathlib import Path
from fractions import Fraction as F
import numpy as np
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=='9ef9aa8824ae65b297202535dca83c3ca48c14082e7f079f046030d7d1e315d7'
src=json.loads(raw)
def long(q):
 L=q+2;A=np.zeros(q,dtype=np.int8);A[::2]=1
 rows=[A,np.zeros(q,dtype=np.int8)]
 # Exact zero-excess equation with periodic horizontal coordinates.
 for _ in range(1,L):
  p,t=rows[-2:];u=np.roll(1-t-np.roll(t,-1)-p,1)
  assert np.all((0<=u)&(u<=1));rows.append(u)
 assert np.array_equal(rows[-1],np.roll(A,1))
 rows=rows[:-1];rows=rows+[np.roll(t,1) for t in rows]
 n=len(rows);m=2*q;X=np.zeros((n,m),dtype=np.int8)
 for y,t in enumerate(rows):
  for j in np.flatnonzero(t):X[y,(2*int(j)-y)%m]=1
 return X
def short(q):
 h=(q-1)//2;X=np.zeros((2*q,2*q),dtype=np.int8)
 for u in range(q):
  for j in range(q):
   ok=(1<=j<=h+1)
   if ok==(u%2==0):
    X[(u-2*j+2)%(2*q),(u+2*j-2)%(2*q)]=1
 return X
def cover(X):
 n,m=X.shape
 weights=[(dx,dy,min(2,3-abs(dx)-abs(dy))) for dx in range(-2,3) for dy in range(-2,3) if abs(dx)+abs(dy)<=2]
 S=sum(w*np.roll(X,(dy,dx),axis=(0,1)) for dx,dy,w in weights)
 assert S.min()>=2
 assert not X[(np.indices(X.shape).sum(axis=0)%2)==1].any()
 return int(X.sum())
A={};B={}
for q in range(3,62,2):
 a,b=short(q),long(q)
 assert np.array_equal(a[0],b[0]) and not (a[1].any() or a[-1].any() or b[1].any() or b[-1].any())
 assert cover(a)==(q*q+1)//2 and cover(b)==(q+1)**2//2
 A[q]=a;B[q]=b
# Reverse original splice order: exact same row count; new physical seam order.
for r in src['controls']:
 q,a,b=r['q'],r['a'],r['b']
 X=np.concatenate([B[q]]*b+[A[q]]*a)
 assert X.shape==(r['n'],2*q)
 T=cover(X);assert T==r['towers']
 t=X.sum(axis=1,dtype=np.int64);e=2*t+np.roll(t,1)+np.roll(t,-1)-q
 assert min(e)>=0 and int(e.sum())==r['excess'] and int((e>0).sum())==r['nonzero_rows']
 assert T>=math.ceil(F(q*len(t),4)+F(len(t),4*(q+2)))
# Independent number-theoretic check: compare first feasible k with all
# possible block counts, and the formula for the lower bound.
checks=0
for q in range(3,62,2):
 L=q+2
 for s in range(q,2*q*L+1):
  ks=[k for k in range(s//q+1) if q*k<=s<=L*k and (s-q*k)%2==0]
  if s>=q*q-1:assert ks
  if ks:
   k=min(ks);assert (q*s+k)//2==math.ceil(F(q*s,2)+F(s,2*L))
  checks+=1
assert checks==src['arithmetic_checks']
families=[]
for m,n,T in src['exact_unrestricted_two_block_families']:
 assert m%4==2 and n in (2*m,2*m+4,2*m+8) and m*n%8==0 and T==m*n//8+1
 families.append([m,n,T])
# Distinct equality-pattern count for long period from the single high-row
# phase and q translations; count formula is analytic, small controls only.
counts=[]
for q in (3,5,7,9,11):
 X=B[q];L=q+2;S={np.roll(X,(dy,2*dx+dy),axis=(0,1)).tobytes() for dy in range(L) for dx in range(q)}
 assert len(S)==q*L
 counts.append([q,len(S)])
out={'result':'PASS','original_controls':len(src['controls']),'reversed_block_order':True,'exact_arithmetic_checks':checks,'unrestricted_families_checked':len(families),'equality_phase_counts':counts,'scope':'Independent exact clipped original signal and recurrence, all original construction controls. Exact monochromatic formula for representable lengths and all sufficiently long even lengths, unrestricted two-block families from prior area rigidity.'}
Path('monochromatic-strip-splice-verified.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
print(json.dumps(out))
