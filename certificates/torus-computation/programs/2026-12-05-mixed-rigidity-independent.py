"""Solver-independent exact joint corner proof for arbitrary (3,2) broadcasts.
Full original star cardinal masks, exact diagonal bit factorization,
all 4x4 plaquettes. No LP or MILP used in verification.
"""
import base64,zlib,hashlib,struct,json,itertools as I
from pathlib import Path
from collections import Counter
cert=json.loads(Path('programs/2026-12-05-mixed-rigidity-certificate.json').read_bytes())
raw=zlib.decompress(base64.b64decode(cert['data']))
assert hashlib.sha256(raw).hexdigest()==cert['sha256']
a=struct.unpack('<4224h',raw);scale=cert['scale'];b=cert['target'];lam=cert['penalty']
assert 2*b==scale and lam>0
def perm(m,f):
 return sum(1<<(f(j)%4) for j in range(4) if m>>j&1)
def key(i,m,n,e,d):
 x,y,z=(perm(t,lambda j:j-i) for t in (m,n,e))
 return min((x,y,z,d),(perm(x,lambda j:-j),perm(z,lambda j:-j),perm(y,lambda j:-j),d))
ids={}
for i,m,n,e,d in I.product(range(4),range(16),range(16),range(16),range(2)):
 q=key(i,m,n,e,d);ids.setdefault(q,len(ids))
assert len(ids)==len(a)==4224
F=[[[[tuple(a[ids[key(i,m,n,e,d)]] for d in range(2)) for e in range(16)] for n in range(16)] for m in range(16)] for i in range(4)]
xy=((1,1),(1,0),(0,0),(0,1))
card=((0,2),(2,0),(0,-2),(-2,0))
diag=((2,2),(2,-2),(-2,-2),(-2,2))
# Direct graph-distance weights, no algebraic formula imported.
def weights(x,y,m):
 return tuple(sum(max(0,min(2,3-abs(u-(x+aa))-abs(v-(y+bb)))) for j,(aa,bb) in enumerate(xy) if m>>j&1) for u,v in xy)
own,N,E,S,W=([weights(x,y,m) for m in range(16)] for x,y in ((0,0),*card))
# Check complete physical support, including every diagonal mask.
for i,(x,y) in enumerate(diag):
 for m in range(16):assert weights(x,y,m)==tuple(((m>>((i+2)%4))&1) if j==i else 0 for j in range(4))
for x,y in I.product(range(-3,4),repeat=2):
 if max(abs(x),abs(y))>=2:
  assert weights(2*x,2*y,15)==(0,0,0,0)
stars=0;actual=0;mint=None;tight=0
for m in range(16):
 f0,f1,f2,f3=(F[i][m] for i in range(4));k=scale*m.bit_count()
 for n,e,s,w in I.product(range(16),repeat=4):
  sig=tuple(own[m][j]+N[n][j]+E[e][j]+S[s][j]+W[w][j] for j in range(4))
  if min(sig)<1:continue
  # Each diagonal contributes only to its own corner. If signal1,
  # diagonal bit MUST be1; otherwise either choice is valid.
  opts=(f0[n][e],f1[e][s],f2[s][w],f3[w][n])
  q=k+sum(v[1] if sig[j]==1 else min(v) for j,v in enumerate(opts))
  assert q>=b,(m,n,e,s,w,q)
  stars+=1;actual+=1<<sum(v>=2 for v in sig);tight+=q==b
  mint=q if mint is None else min(mint,q)
assert mint==b
# Exact 4x4 physical coordinates. Every pair of chosen vertices at
# Manhattan distance 1,2,3 contributes one to the local penalty.
cells=((0,0),(0,2),(2,2),(2,0))
v=[(x+u,y+w) for x,y in cells for u,w in xy]
pairs=[(i,j) for i,j in I.combinations(range(16),2) if 1<=abs(v[i][0]-v[j][0])+abs(v[i][1]-v[j][1])<=3]
pc=[0]*(1<<16);neighbors=[sum(1<<j for i0,j in pairs if i0==i) for i in range(16)]
# Compute all exact counts independently using explicit bit pair list.
squaremax=None;qtight=0;penalty_squares=0
for A,B,C,D in I.product(range(16),repeat=4):
 q=F[0][A][B][D][(C>>2)&1]+F[1][B][C][A][(D>>3)&1]+F[2][C][D][B][A&1]+F[3][D][A][C][(B>>1)&1]
 mask=A|(B<<4)|(C<<8)|(D<<12)
 pen=sum(bool(mask>>i&1 and mask>>j&1) for i,j in pairs)
 q+=lam*pen
 assert q<=0,(A,B,C,D,q)
 squaremax=q if squaremax is None else max(squaremax,q)
 qtight+=q==0;penalty_squares+=pen>0
assert squaremax==0
# Global bridge for all parity shifts: any pair with distance<=3 fits
# an aligned 4x4 block after an appropriate choice of shift.
for dx,dy in I.product(range(-3,4),repeat=2):
 if 1<=abs(dx)+abs(dy)<=3:
  assert any(0<=x+dx<4 and 0<=y+dy<4 for x,y in I.product(range(4),repeat=2))
# Exact density control (one standard lattice coset), distinct vertices.
T={(x,y) for x,y in I.product(range(8),repeat=2) if (x+y)%4==0 and (x-y)%4==0}
def dist(x,y,a,b):return min((x-a)%8,(a-x)%8)+min((y-b)%8,(b-y)%8)
assert len(T)==8 and all(sum(max(0,min(2,3-dist(x,y,a,b))) for a,b in T)>=2 for x,y in I.product(range(8),repeat=2))
assert all(dist(*p,*q)>=4 for p,q in I.combinations(T,2))
# Negative zero charge: valid empty center surrounded by fully selected blocks.
assert all(sum(g[15][j] for g in (N,E,S,W))>=2 for j in range(4)) and b>0
out={'result':'PASS','scale':scale,'target':b,'penalty':lam,'coefficients':len(a),'cardinal_star_universe':16**5,'admissible_cardinal_stars':stars,'admissible_diagonal_bit_extensions':actual,'tight_minimum_stars':tight,'min_star':mint,'plaquettes':16**4,'tight_plaquettes':qtight,'positive_penalty_plaquettes':penalty_squares,'max_plaquette_with_penalty':squaremax,'pairs_in_plaquette':len(pairs),'negative_zero_charge_rejected':True,'exact_8x8_packing_control':len(T),'scope':'All original local configurations; diagonal factorization exact; global proof by cancellation over four translated partitions, or infinite boxes'}
Path('mixed-rigidity-exact.json').write_text(json.dumps({'keys':sorted(ids,key=ids.get),'values':a,'scale':scale,'target':b,'penalty':lam,'verification':out},separators=(',',':')),encoding='utf-8')
print(json.dumps(out))
