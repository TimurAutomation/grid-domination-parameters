"""Exact controls for localized cut-certificate slack via reflected monochromatic patches.
Analytic proof in accompanying document; finite tests are not the universal argument.
"""
import base64,zlib,hashlib,struct,itertools as I
from pathlib import Path
from collections import Counter
import json
raw=struct.pack('<4224h',*map(int,Path(__file__).with_name('cut-coefficients.txt').read_text(encoding='ascii').split()))
assert hashlib.sha256(raw).hexdigest()=='22167d3f3e223fad858b924c1c649b2218bd656e656d7d3d7e06cc42bc583a39'
a=struct.unpack('<4224h',raw)
def perm(m,f):return sum(1<<(f(j)%4) for j in range(4) if m>>j&1)
def key(i,m,n,e,d):
 x,y,z=(perm(t,lambda j:j-i) for t in (m,n,e))
 return min((x,y,z,d),(perm(x,lambda j:-j),perm(z,lambda j:-j),perm(y,lambda j:-j),d))
ids={}
for i,m,n,e,d in I.product(range(4),range(16),range(16),range(16),range(2)):
 q=key(i,m,n,e,d);ids.setdefault(q,len(ids))
def F(i,m,n,e,d):return a[ids[key(i,m,n,e,d)]]
xy=((1,1),(1,0),(0,0),(0,1));card=((0,2),(2,0),(0,-2),(-2,0));diag=((2,2),(2,-2),(-2,-2),(-2,2))
corners=[(x+xy[(i+2)%4][0],y+xy[(i+2)%4][1]) for i,(x,y) in enumerate(diag)]
star_support=set(corners)|{(x+u,y+v) for x,y in ((0,0),*card) for u,v in xy}
square_support=set(I.product(range(4),repeat=2))
def mask(f,x,y):return sum(1<<j for j,(u,v) in enumerate(xy) if f(x+u,y+v))
def star(f,x=0,y=0):
 m=mask(f,x,y);n,e,s,w=[mask(f,x+u,y+v) for u,v in card]
 opts=((n,e),(e,s),(s,w),(w,n))
 return 720*m.bit_count()-360+sum(F(i,m,l,r,int(f(x+corners[i][0],y+corners[i][1]))) for i,(l,r) in enumerate(opts))
def sq(f,x=0,y=0):
 A,B,C,D=[mask(f,x+u,y+v) for u,v in ((0,0),(0,2),(2,2),(2,0))]
 # Only monochromatic patterns with covered interior B considered when using H=0.
 return -(F(0,A,B,D,(C>>2)&1)+F(1,B,C,A,(D>>3)&1)+F(2,C,D,B,A&1)+F(3,D,A,C,(B>>1)&1))
def trans(v,mid,s,t,sw):
 x,y=v;return ((y if sw else x) if s==1 else mid-(y if sw else x),(x if sw else y) if t==1 else mid-(x if sw else y))
sym=0
for support,mid,fn in [(star_support,1,star),(square_support,3,sq)]:
 for phase in (0,1):
  pts=sorted(p for p in support if sum(p)%2==phase)
  for m in range(1<<len(pts)):
   T={p for i,p in enumerate(pts) if m>>i&1}
   v=fn(lambda x,y:(x,y) in T)
   for s,t,sw in I.product((-1,1),(-1,1),(False,True)):
    U={trans(p,mid,s,t,sw) for p in T}
    assert fn(lambda x,y:(x,y) in U)==v,(support,T,s,t,sw)
    sym+=1
# A pure monochromatic cover in B coordinates has B=(u+v,u-v) and
# A center (i+1/2,j+1/2) represented by lower-left integer tile index (i,j).
def plane_quad(i,j):
 return ((i<=-1 and j<=-1 and i%2==1 and j%2==1) or
         (i>=0 and j>=0 and i%2==0 and j%2==0) or
         (i>=1 and j<=-2 and i%2==1 and j%2==0) or
         (i<=-2 and j>=1 and i%2==0 and j%2==1))
def tiled(i,j):return i%2==0 and j%2==0
def added(i,j):return tiled(i,j) or (i,j)==(1,1)
def selected(tile,x,y):
 if (x+y)%2==0:return False
 return tile((x+y-1)//2,(x-y-1)//2)
def load(tile,u,v):return sum(tile(i,j) for i in (u-1,u) for j in (v-1,v))
# Window centre in doubled B coordinates; its distance to defect box.
def center2(x,y,k):return (x+y+k,x-y) # k=1 star,3 square
def within(c,u0,u1,v0,v1,r=3):
 return 2*(u0-r)<=c[0]<=2*(u1+r) and 2*(v0-r)<=c[1]<=2*(v1+r)
def local_sum(tile,box):
 u0,u1,v0,v1=box;f=lambda x,y:selected(tile,x,y)
 res=0;counts=Counter()
 # all centres in padded box obtained by conservative physical ranges
 for x in range(u0+v0-9,u1+v1+10):
  for y in range(u0-v1-9,u1-v0+10):
   for name,k,fn in [('S',1,star),('Q',3,sq)]:
    if within(center2(x,y,k),*box):
     z=fn(f,x,y);assert z>=0
     res+=z;counts[name]+=int(z>0)
 return res,dict(counts)
assert all(load(plane_quad,u,v)==1+int((u,v)==(0,0)) for u,v in I.product(range(-20,21),repeat=2))
assert all(load(added,u,v)==1+int(u in (1,2) and v in (1,2)) for u,v in I.product(range(-20,21),repeat=2))
cases=[]
for tile,box,E in [(plane_quad,(0,0,0,0),1),(added,(1,2,1,2),4)]:
 assert local_sum(tile,box)[0]==720*E,local_sum(tile,box)
 cases.append(dict(box=box,E=E,slack=local_sum(tile,box)))
 # reflect from arbitrary B rectangle containing the entire defect with an 8-cell margin
 u0,u1,v0,v1=box;lo=u0-8;hi=u1+9;bo=v0-9;to=v1+8
 W=hi-lo+1;H=to-bo+1
 def ref_index(i,l,r):
  # tile centre coordinate =i+1/2. Reflect around l-1/2 and r+1/2.
  t=(i-(l-1))%(2*(r-l+1))
  return l-1+min(t,2*(r-l+1)-t)
 def refl(i,j):return tile(ref_index(i,lo,hi),ref_index(j,bo,to))
 assert all(load(refl,u,v)==load(tile,u,v) for u,v in I.product(range(lo,hi+1),range(bo,to+1)))
 # Reflection gives four copies of original rectangle, multiplicity preserved.
 assert sum(load(refl,u,v)-1 for u,v in I.product(range(lo,lo+2*W),range(bo,bo+2*H)))==4*E
 assert local_sum(refl,box)[0]==720*E
 # Verify support localization away from defect on a large patch of actual plane tiles.
 f=lambda x,y:selected(tile,x,y)
 for x,y in I.product(range(-18,19),repeat=2):
  for k,fn in [(1,star),(3,sq)]:
   if not within(center2(x,y,k),*box):assert fn(f,x,y)==0
# Box merge budget and clean-gap contradiction. Sizes a>=755 odd.
assert 34+22*32==738 and 738+16<755
for a in (755,757,1001,1000001,10**20+1):
 assert 4*a+12>738+2+2*(a+1)
 assert 2880-40*54==720
print(json.dumps(dict(status='PASS',dihedral_symmetry_controls=sym,plane_overlap_controls=cases,reflection_controls=2,scope='exact local slack and all-size tail arithmetic; universal proof in document'),indent=2))
