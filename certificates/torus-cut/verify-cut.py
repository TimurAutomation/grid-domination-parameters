"""Exact replay, no numerical solver. All original local states and planar shapes."""
import base64,zlib,hashlib,struct,json,itertools as I,subprocess
from pathlib import Path
raw=struct.pack('<4224h',*map(int,Path('cut-coefficients.txt').read_text(encoding='ascii').split()))
assert hashlib.sha256(raw).hexdigest()=='22167d3f3e223fad858b924c1c649b2218bd656e656d7d3d7e06cc42bc583a39'
a=struct.unpack('<4224h',raw)
scale,b,lam=720,360,20
def perm(m,f):return sum(1<<(f(j)%4) for j in range(4) if m>>j&1)
def key(i,m,n,e,d):
 x,y,z=(perm(t,lambda j:j-i) for t in (m,n,e))
 return min((x,y,z,d),(perm(x,lambda j:-j),perm(z,lambda j:-j),perm(y,lambda j:-j),d))
ids={}
for i,m,n,e,d in I.product(range(4),range(16),range(16),range(16),range(2)):
 q=key(i,m,n,e,d);ids.setdefault(q,len(ids))
assert len(ids)==len(a)==4224
F=[[[[tuple(a[ids[key(i,m,n,e,d)]] for d in range(2)) for e in range(16)] for n in range(16)] for m in range(16)] for i in range(4)]
xy=((1,1),(1,0),(0,0),(0,1));card=((0,2),(2,0),(0,-2),(-2,0));diag=((2,2),(2,-2),(-2,-2),(-2,2))
def weights(x,y,m):
 return tuple(sum(max(0,min(2,3-abs(u-(x+aa))-abs(v-(y+bb)))) for j,(aa,bb) in enumerate(xy) if m>>j&1) for u,v in xy)
own,N,E,S,W=([weights(x,y,m) for m in range(16)] for x,y in ((0,0),*card))
for i,(x,y) in enumerate(diag):
 for m in range(16):assert weights(x,y,m)==tuple(((m>>((i+2)%4))&1) if j==i else 0 for j in range(4))
for x,y in I.product(range(-3,4),repeat=2):
 if max(abs(x),abs(y))>=2:assert weights(2*x,2*y,15)==(0,0,0,0)
stars=actual=0;mint=100000
for m in range(16):
 f0,f1,f2,f3=(F[i][m] for i in range(4));k=scale*m.bit_count()
 for n,e,s,w in I.product(range(16),repeat=4):
  sig=tuple(own[m][j]+N[n][j]+E[e][j]+S[s][j]+W[w][j] for j in range(4))
  if min(sig)<1:continue
  opts=(f0[n][e],f1[e][s],f2[s][w],f3[w][n])
  q=k+sum(v[1] if sig[j]==1 else min(v) for j,v in enumerate(opts))
  assert q>=b
  stars+=1;actual+=1<<sum(v>=2 for v in sig);mint=min(mint,q)
assert (stars,actual,mint)==(1047633,16713216,b)
cells=((0,0),(0,2),(2,2),(2,0));v=[(x+u,y+w) for x,y in cells for u,w in xy]
def nb(p):return {(p[0]+x,p[1]+y) for x,y in ((1,0),(-1,0),(0,1),(0,-1))}
dom=[]
for p in v:
 for dr in ((1,0),(0,1)):
  r=(p[0]+dr[0],p[1]+dr[1])
  A=nb(p);B=nb(r)
  if A|B<=set(v):
   assert not A&B and len(A|B)==8
   dom.append((sum(1<<v.index(x) for x in A),sum(1<<v.index(x) for x in B)))
assert len(dom)==4
for dr in ((1,0),(0,1)):
 u=nb((0,0))|nb(dr)
 assert sum(all(a<=x<a+4 and b<=y<b+4 for x,y in u) for a,b in I.product(range(-3,2),repeat=2))==2
mx=-100000
for A,B,C,D in I.product(range(16),repeat=4):
 mask=A|(B<<4)|(C<<8)|(D<<12)
 q=F[0][A][B][D][(C>>2)&1]+F[1][B][C][A][(D>>3)&1]+F[2][C][D][B][A&1]+F[3][D][A][C][(B>>1)&1]+lam*sum(bool(mask&u)==bool(mask&w) for u,w in dom)
 assert q<=0,(A,B,C,D,q)
 mx=max(mx,q)
assert mx==0
print('PASS exact 4224-coefficient cut certificate, C<=72Delta',flush=True)
subprocess.run(['rustc','--edition=2021','-O','cut-shape.rs','-o','cut-shape.exe'],check=True,timeout=60)
r=subprocess.run([str(Path('cut-shape.exe').resolve())],capture_output=True,text=True,check=True,timeout=90)
print(r.stdout)
assert 'PASS [0, 1, 6, 10, 15, 19, 21, 24, 27, 29, 32, 34]' in r.stdout
Path('torus-orf-cut-affine-first.txt').write_text(r.stdout)
Path('torus-orf-cut-affine-first.json').write_text(json.dumps({'status':'PASS','stars':stars,'diagonal_extensions':actual,'plaquettes':65536,'scale':scale,'penalty':lam,'cut_bound':72,'max_h':[0,1,6,10,15,19,21,24,27,29,32,34],'scope':'First affine q odd>=11; full analytic bridge in the common physical cut proof'},indent=2))
