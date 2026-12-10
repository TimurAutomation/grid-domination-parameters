"""Solver-free integer certificate for the joint corner/plaquette law.
Checks every original star, not just symmetry representatives or LP rows.
"""
import base64,zlib,hashlib,json,itertools as I,sys
from fractions import Fraction
from pathlib import Path
from collections import Counter
k='31'
raw=Path(__file__).with_name('corner-charge-exact.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='61014f16e19986e5bc2a37fe9532921a4a157121747fa594c93e219272a3f0ac'
obj=json.loads(raw); a=obj['values'];D=obj['scale'];b=obj['target'];r=1
assert len(a)==2080
dirs=((0,1),(1,0),(0,-1),(-1,0))
def transform(m,fn):
 return sum(1<<(fn(j)%4) for j in range(4) if m>>j&1)
def key(i,m,n,e):
 x,y,z=(transform(v,lambda j:j-i) for v in (m,n,e))
 return min((x,y,z),tuple(transform(v,lambda j:1-j) for v in (x,z,y)))
ids={}
for i,m,n,e in I.product(range(4),range(16),range(16),range(16)):
 q=key(i,m,n,e);ids.setdefault(q,len(ids))
assert len(ids)==2080
assert sorted(ids,key=ids.get)==[tuple(x) for x in obj["keys"]]
F=[[[[a[ids[key(i,m,n,e)]] for e in range(16)] for n in range(16)] for m in range(16)] for i in range(4)]
# Reconstruct the physical graph without using the LP's signature formula.
def pos(x,y,j):
 dx,dy=dirs[j];return (3*x+dx,3*y+dy)
verts={pos(x,y,j):(x,y,j) for x,y,j in I.product(range(-3,4),range(-3,4),range(4))}
def distances(v):
 dist={v:0};front={v}
 for d in (1,2):
  new=set()
  for x,y in front:
   new.update((x+i,y+j) for i,j in I.product((-1,0,1),repeat=2) if (x+i,y+j) in verts)
  front=new-dist.keys()
  for u in front:dist[u]=d
 return dist
def reception(x,y,j,select):
 # upper-witness checks use a translation of the same original graph
 dd=distances(pos(0,0,j))
 return sum(min(r,3-d) for u,d in dd.items() if select(x+verts[u][0],y+verts[u][1],verts[u][2]))
contrib=[]
for x,y in ((0,0),*dirs):
 contrib.append([tuple(sum(min(r,3-d) for u,d in distances(pos(0,0,j)).items() if verts[u][:2]==(x,y) and m>>verts[u][2]&1) for j in range(4)) for m in range(16)])
for j in range(4):
 assert {verts[u][:2] for u in distances(pos(0,0,j))}<=set(((0,0),*dirs))
# Direct integer signal for each original four-port cell and all neighbors.
stars=0;starmin=None;tight=0;hist=Counter()
own,N,E,S,W=contrib
for m in range(16):
 f0,f1,f2,f3=(F[i][m] for i in range(4));cost=D*m.bit_count()
 for n,e,s,w in I.product(range(16),repeat=4):
  if any(own[m][j]+N[n][j]+E[e][j]+S[s][j]+W[w][j]<r for j in range(4)):continue
  q=cost+f0[n][e]+f1[e][s]+f2[s][w]+f3[w][n]
  assert q>=b,(k,m,n,e,s,w,q,b)
  stars+=1;hist[m]+=1;tight+=q==b
  starmin=q if starmin is None else min(q,starmin)
assert starmin==b
squaremax=None;qtight=0
for A,B,C,D0 in I.product(range(16),repeat=4):
 # A bottom left, B top left, C top right, D0 bottom right
 q=F[0][A][B][D0]+F[1][B][C][A]+F[2][C][D0][B]+F[3][D0][A][C]
 assert q<=0,(A,B,C,D0,q)
 squaremax=q if squaremax is None else max(squaremax,q)
 qtight+=q==0
assert squaremax==0
# A feasible empty cell surrounded by full masks refutes zero charges.
assert all(sum(contrib[i][15][j] for i in range(1,5))>=r for j in range(4)) and b>0
if k=='31':
 sel=lambda x,y,j:(x%2,y%2,j) in ((0,1,1),(1,0,0))
 reps=list(I.product(range(2),range(2),range(4)));upper=Fraction(2,16)
else:
 sel=lambda x,y,j:j==0
 reps=list(I.product(range(1),range(1),range(4)));upper=Fraction(1,4)
vals=[reception(*v,sel) for v in reps]
assert min(vals)>=r and Fraction(sum(sel(*v) for v in reps),len(reps))==upper
# Readable exact array with deterministic canonical keys.
keys=sorted(ids,key=ids.get)
out={'result':'PASS','frontier':k,'scale':D,'target':b,'lower':str(Fraction(b,D*4)),'upper':str(upper),'exact':Fraction(b,D*4)==upper,'star_universe':16**5,'feasible_stars':stars,'tight_stars':tight,'square_universe':16**4,'tight_squares':qtight,'min_star':starmin,'max_square':squaremax,'coefficient_count':len(a),'nonzero_coefficients':sum(x!=0 for x in a),'negative_zero_charge_rejected':True,'upper_representatives':len(reps),'minimum_upper_reception':min(vals),'source':'Original Chebyshev adjacency on retained port coordinates, direct clipped reception; no floating-point calculation'}
print(json.dumps(out))
