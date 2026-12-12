"""Independent exact proof of gamma_2(19,24)=198 by conditional full-corner joins.
No SAT/MILP. All reverse split tables rebuilt from literal segment conditions.
"""
from pathlib import Path
import hashlib,json,numpy as np,subprocess
from bisect import bisect_left
from collections import Counter
src=Path('programs/2026-12-08-rectangle-overlap-allocation.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='d12858128440688fe5ab2ab213f8589e7343ec128c368bbff6cfbfcfd283aea0'
exec(compile(src.read_text(encoding='utf-8').split('def check_potential(')[0],str(src),'exec'),globals())
N=len(CODES[9]);INF=127
assert N==450410
# Literal independently generated split transitions. No Rust rank or map reuse.
ops=[]
for i in range(9):
 t=9-i
 pre=np.repeat(CODES[i],len(CODES[t]));su=np.tile(CODES[t],len(CODES[i]))
 p=pre%6;head=su//(6**(t-1));rest=su%(6**(t-1));ow=W[head];orr=R[head]
 wp=W[p] if i else np.zeros_like(p)
 rs=np.searchsorted(CODES[t-1],rest)
 assert np.array_equal(CODES[t-1][rs],rest)
 oo=[]
 for c in range(3):
  use=(orr<=c) if t>1 else np.ones(len(pre),dtype=bool)
  need=np.maximum(0,2-c-ow-wp);new=pre*6+D[c]+need
  co=np.maximum(0,c+ow+wp-2)
  if i:
   new=(pre-p+D[wp]+np.maximum(0,R[p]-c))*6+D[c]+need
   co+=np.maximum(0,c-R[p])
  ix=np.searchsorted(CODES[i+1],new);assert np.array_equal(CODES[i+1][ix],new)
  dst=ix*len(CODES[t-1])+rs
  oo.append((np.flatnonzero(use).astype(np.int32),dst[use].astype(np.int32),co[use].astype(np.int8),np.maximum(0,c-orr[use]).astype(np.int8),2*c if i==0 else 0))
 ops.append((len(pre),oo))
v=CODES[9].copy();dd=[]
for j in range(9):dd.append(v%6);v//=6
dd=np.stack(dd[::-1],axis=1)
term=np.where((R[dd[:,:8]]==0).all(axis=1),0,INF).astype(np.uint8)
assert int((term==0).sum())==28431
def coef(l,j):return 0 if j<0 else 1 if j<9 or j>=l-9 else 2
def rev(g,l,j,i,fixed=None):
 size,oo=ops[i]
 out=np.full(size,INF,dtype=np.int16)
 for c,(use,dst,co,oc,edge) in enumerate(oo):
  if fixed is not None and c!=fixed:continue
  out[use]=np.minimum(out[use],g[dst].astype(np.int16)+coef(l,j)*co+coef(l,j-1)*oc+edge)
 return out.astype(np.uint8)
def backward(l,retain):
 g=term.copy();tab={}
 for j in range(l-1,-1,-1):
  if j<retain:tab[j,9]=g
  for i in range(8,-1,-1):
   g=rev(g,l,j,i)
   if j<retain:tab[j,i]=g
 print('INDEPENDENT ALL SPLITS',l, 'minimum',int(g[0]),flush=True)
 return int(g[0]),tab
def encode(ds):
 z=0
 for d in ds:z=6*z+int(d)
 return z
def rank(ds):
 z=encode(ds);a=CODES[len(ds)];k=bisect_left(a,z)
 assert k<len(a) and int(a[k])==z
 return k
def idx(ds,i):return rank(ds[:i])*len(CODES[9-i])+rank(ds[i:])
def cross(a):
 z=a.astype(np.int16).copy()
 z[1:]+=a[:-1];z[:-1]+=a[1:];z[:,1:]+=a[:,:-1];z[:,:-1]+=a[:,1:]
 return z
def prefix(a,l,full=False):
 # a rows=depth, columns=along side. Exact truncated receiver sums.
 z=cross(a);n=a.shape[1];stop=n if full else n-1
 assert a.shape[0]==9 and np.min(a)>=0 and np.max(a)<=2
 if np.any(z[:8,:stop]<2):return None
 cost=2*int(a[0].sum())+int((np.maximum(0,z-2)*np.array([coef(l,j) for j in range(n)])[None,:]).sum())
 ds=(D[a[:,-1]]+np.maximum(0,2-z[:,-1])).tolist()
 return cost,rank(ds)
def enumerate_prefix(l,n,cap,tab):
 patch=np.zeros((9,n),dtype=np.int8);out=[];visits=0
 def dfs(j,i,ds,v):
  nonlocal visits
  visits+=1
  if j==n:
   z=prefix(patch,l,n==l)
   assert z is not None and z[0]==v and z[1]==rank(ds)
   out.append((patch.copy(),v+int(tab[j-1,9][z[1]])))
   return
  old=ds[i];b=int(W[old]);r=int(R[old]);p=int(W[ds[i-1]]) if i else 0;u=int(R[ds[i-1]]) if i else 0
  for c in range(r if i<8 else 0,3):
   new=ds.copy()
   new[i]=int(D[c])+max(0,2-c-b-p)
   if i:new[i-1]=int(D[p])+max(0,u-c)
   charge=coef(l,j)*(max(0,c+b+p-2)+(max(0,c-u) if i else 0))+coef(l,j-1)*max(0,c-r)+(2*c if i==0 else 0)
   nv=v+charge
   if nv+int(tab[j,i+1][idx(new,i+1)])>cap:continue
   patch[i,j]=c
   if i==8:dfs(j+1,0,new,nv)
   else:dfs(j,i+1,new,nv)
 dfs(0,0,[0]*9,0)
 assert len({a.tobytes() for a,c in out})==len(out)
 print('INDEPENDENT ENUM',l,n,cap,visits,len(out),flush=True)
 return out,visits
def conditional(a,l,tab):
 z=prefix(a,l)
 return INF if z is None else z[0]+int(tab[8,9][z[1]])
s19,t19=backward(19,19);s24,t24=backward(24,9)
assert (s19,s24)==(29,40)
a,va=enumerate_prefix(19,9,31,t19)
b,vb=enumerate_prefix(24,9,42,t24)
assert (len(a),len(b))==(134,414)
j1=[c+conditional(f.T,24,t24)-69 for f,c in a]
j2=[c+conditional(f.T,19,t19)-69 for f,c in b]
assert (min(j1),min(j2))==(4,5)
# Independent exhaustive literal side bank, then joint both ends.
bank,visits=enumerate_prefix(19,19,30,t19)
assert len(bank)==101
passed=[]
for f,c in bank:
 u=conditional(f[:,:9].T,24,t24);v=conditional(f[:,::-1][:,:9].T,24,t24)
 if c+u<=73 and c+v<=73:passed.append((f,c,u,v))
assert len(passed)==1
f,c,u,v=passed[0];assert (c,u,v)==(30,43,43) and np.array_equal(f,f[:,::-1])
# Both actual vertical sides equal this unique inward-oriented profile.
# Top horizontal strip's two literal corner blocks are f[:,:9].T,
# with right block reflected horizontally. Evaluate its full relaxed minimum.
left=f[:,:9].T
right=left[:,::-1]
g=term.copy()
for j in range(23,8,-1):
 for i in range(8,-1,-1):
  g=rev(g,24,j,i,int(right[i,j-15]) if j>=15 else None)
pc,st=prefix(left,24)
both=int(pc+int(g[st]))
assert both==56
# Independent constructive donor verifies exact upper value.
import ast
donor=Path('programs/2026-12-07-rectangle-residue-upper.py')
assert hashlib.sha256(donor.read_bytes()).hexdigest()=='5f39bdd50173b85a8b1d855e37f36afe678ff5167c43561874b7e5f6911de11d'
from itertools import product
from math import ceil
tree=ast.parse(donor.read_text(encoding='utf-8'))
# Retain independent charge helper under different name (donor defines cross).
exec(compile(ast.Module(body=[x for x in tree.body if isinstance(x,ast.FunctionDef)],type_ignores=[]),str(donor),'exec'),globals())
dat=Path('evidence/rectangle-corner-patch-upper-20261207/inputs/rectangle-corner-patch-results.json')
assert hashlib.sha256(dat.read_bytes()).hexdigest()=='7b66df5ab1faf7e9b97a0e53189257bf7daffaf0dbbeb38862b3d786a59a7ad6'
r=next(r for r in json.loads(dat.read_bytes())['records'] if (r['m']%5,r['n']%5)==(4,4))
upper,_=witness(24,19,2,r['phase']) if r['transpose'] else witness(19,24,2,r['phase'])
if r['transpose']:upper=upper.T.copy()
for k,x in enumerate(r['patches']):
 upper[::(-1 if k&2 else 1),::(-1 if k&1 else 1)][:5,:5]=np.array(x)
assert upper.shape==(19,24) and int(upper.sum())==198
literal_check(upper,2)
result=dict(status='PASS',width=19,length=24,exact=198,strict_cap=197,side_minima=[29,40],strict_scaled_waste_cap=146,strict_slack_cap=8,corner_min_extra=[min(j1),min(j2)],corner_prefix_counts=[len(a),len(b)],corner_search_nodes=[va,vb],vertical_side_count=len(bank),vertical_search_nodes=visits,compatible_vertical_sides=len(passed),side_cost=c,horizontal_single_corner_costs=[u,v],horizontal_both_corners_min=both,horizontal_cap=43,side=f.tolist(),upper_witness=upper.tolist(),independent_full_reverse_replay=True,boundary='Exact one original dimension pair (and transpose), not entire width19 or whole finite kernel.')
Path('rectangle-full-corner-exact19x24.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print({k:v for k,v in result.items() if k not in ('side','upper_witness')},flush=True)
