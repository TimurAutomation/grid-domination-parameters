"""Exact two-sided tight strip grammar with literal edge verification.
Sparse native enumerator, independent vectorized geometry, checked condensation ranks.
No claim of period5 unless every recurrent SCC is a simple 5-cycle."""
from pathlib import Path
import json,hashlib,zlib,subprocess,struct
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
def pin(p,s):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==s;return p
rs=pin('programs/2026-12-09-rectangle-q3-tight-grammar.rs','888fe0632f04a1f20690c82f39e5838f04378938a44ad721733435ac1c9d43db')
raw=zlib.decompress(pin('evidence/rectangle-q3-perimeter-20261209/inputs/rectangle-q3-h7-potential.zlib','2a87d05544bbe4b9dafed6918d0bac132deb40480d9a0224b43adc87193f1f03').read_bytes())
assert hashlib.sha256(raw).hexdigest()=='865606183214e5cb921e44f98eceff4690bcc634850d743548dc89e476ef3241'
from itertools import combinations_with_replacement
codes=np.array([[[int((i+k*j)%5==a) for j in range(5)] for i in range(5)] for k in (2,-2) for a in range(5)],dtype=np.int16)
patterns=np.array([codes[list(t)].sum(axis=0) for t in combinations_with_replacement(range(10),3)])
assert len(patterns)==220 and len({p.tobytes() for p in patterns})==220
assert np.all(patterns+np.roll(patterns,1,1)+np.roll(patterns,-1,1)+np.roll(patterns,1,2)+np.roll(patterns,-1,2)==3)
def tag(a,b,c,g):return ((a*4+b)*4+c)*4+g
seqs=[tuple(tag(int(p[3,(j-1)%5]),int(p[3,j]),int(p[3,(j+1)%5]),int(p[4,j])) for j in range(5)) for p in patterns]
canon=lambda a:min(a[i:]+a[:i] for i in range(5))
reps=sorted(set(map(canon,seqs)))
tags=sorted(set(x for r in reps for x in r));Path('tight-tags.bin').write_bytes(bytes(int(i in tags) for i in range(256)))
Path('tight-D.bin').write_bytes(raw)
subprocess.run(['rustc','--edition=2021','-O',str(rs),'-o','tight-native.exe'],check=True,timeout=25)
subprocess.run([str(Path('tight-native.exe').resolve()),'tight-D.bin','tight-tags.bin','tight-edges.bin'],check=True,timeout=45)
K=4**7;S=K*K
dt=np.dtype([('src','<u4'),('dst','<u4'),('tag','u1')]);e=np.fromfile('tight-edges.bin',dtype=dt)
assert len(e)==585067 and len(reps)==44 and len(tags)==35
D=dict(struct.iter_unpack('<QB',raw));keys=np.array(sorted(D),dtype=np.int64);vals=np.array([D[int(k)] for k in keys],dtype=np.int16)
keys=np.append(keys,2**62);vals=np.append(vals,np.int16(0))
def lookup(x):
 j=np.searchsorted(keys,x);return np.where(keys[j]==x,vals[j],0).astype(np.int16)
def reverse(x):return (x%K)*K+x//K
# Independent literal full cross equation and both exact potential inequalities for every stored edge.
P=np.array([[(k//4**(6-i))%4 for i in range(7)] for k in range(K)],dtype=np.int16)
V=P.copy();V[:,1:]+=P[:,:-1];V[:,:-1]+=P[:,1:]
counts=Counter()
for i in range(0,len(e),200000):
 z=e[i:i+200000];u=z['src'].astype(np.int64);v=z['dst'].astype(np.int64);g=z['tag']%4
 a=u//K;b=u%K;c=v%K
 assert np.all(v//K==b) and np.all(u<S) and np.all(v<S)
 s=P[a]+V[b]+P[c];s[:,-1]+=g
 assert np.min(s)>=3
 w=P[b,0]+(s-3).sum(axis=1)
 du,dv=lookup(u),lookup(v);ru,rv=lookup(reverse(u)),lookup(reverse(v))
 assert np.all(w==1+du-dv) and np.all(w==1+rv-ru)
 t=((P[a,-1]*4+P[b,-1])*4+P[c,-1])*4+g
 assert np.all(t==z['tag']) and set(map(int,np.unique(t)))<=set(tags)
 counts['zero_H']+=int(np.sum(du+ru==0));counts['positive_H']+=int(np.sum(du+ru>0))
# Each source/target pair can be used with different ghost g, but unique within tag.
packed=(e['src'].astype(np.uint64)*np.uint64(S)+e['dst'].astype(np.uint64))*256+e['tag'].astype(np.uint64)
assert len(np.unique(packed))==len(e)
assert hashlib.sha256(np.sort(packed).astype('<u8').tobytes()).hexdigest()=='9d169242c88b644542a307fe97237c9ab041a406f293e10dfdc9fd61d3f5b85b'
assert counts=={'zero_H':139990,'positive_H':445077}
del packed
groups={t:np.flatnonzero(e['tag']==t) for t in tags}
reports=[];cyclic=[]
for seq in reps:
 us=[];vs=[]
 for phase,t in enumerate(seq):
  z=e[groups[t]]
  us.append(z['src'].astype(np.int64)+phase*S)
  vs.append(z['dst'].astype(np.int64)+((phase+1)%5)*S)
 u=np.concatenate(us);v=np.concatenate(vs); del us,vs
 nodes,inv=np.unique(np.concatenate([u,v]),return_inverse=True)
 uu=inv[:len(u)];vv=inv[len(u):];del u,v,inv
 graph=coo_matrix((np.ones(len(uu),dtype=np.int8),(uu,vv)),shape=(len(nodes),len(nodes))).tocsr()
 assert graph.nnz==len(uu)
 nc,lab=connected_components(graph,directed=True,connection='strong')
 sizes=np.bincount(lab,minlength=nc)
 same=lab[uu]==lab[vv]
 iu,iv=uu[same],vv[same]
 indeg=np.bincount(iv,minlength=len(nodes));outdeg=np.bincount(iu,minlength=len(nodes))
 cycs=np.unique(lab[iu]);cyclic_nodes=np.isin(lab,cycs)
 simple=bool(np.all(indeg[cyclic_nodes]==1) and np.all(outdeg[cyclic_nodes]==1))
 # Validate the condensation acyclic by an explicit integer rank. If no short rank
 # convergence, use exact topological label order as a conservative bound.
 cu=lab[uu[~same]];cv=lab[vv[~same]]
 rank=np.zeros(nc,dtype=np.int32);converged=False
 for _ in range(256):
  nxt=rank.copy();np.maximum.at(nxt,cu,rank[cv]+1)
  if np.array_equal(nxt,rank):converged=True;break
  rank=nxt
 if not converged:
  if np.all(cu>cv):rank=np.arange(nc,dtype=np.int32)
  elif np.all(cu<cv):rank=np.arange(nc-1,-1,-1,dtype=np.int32)
  else:raise AssertionError('no independent condensation rank')
 assert np.all(rank[cu]>rank[cv])
 # For simple SCCs, exact in/out degree plus strong-cycle check by successor walk.
 hist=Counter()
 if simple:
  successor={int(a):int(b) for a,b in zip(iu,iv)}
  seen=set()
  for a in successor:
   if a in seen:continue
   j=a;cnt=0;component=lab[a]
   while j not in seen:
    assert lab[j]==component;seen.add(j);cnt+=1;j=successor[j]
   assert j==a and cnt==sizes[component];hist[cnt]+=1
  assert len(seen)==int(cyclic_nodes.sum()) and sum(hist.values())==len(cycs)
 else:
  hist=Counter(map(int,sizes[cycs]))
 report=dict(sequence=list(seq),nodes=len(nodes),edges=len(uu),components=int(nc),cyclic_components=len(cycs),all_cyclic_simple=simple,cyclic_sizes=dict(sorted(hist.items())),max_condensation_rank=int(rank.max(initial=0)),rank_tight=converged,cyclic_nodes=int(cyclic_nodes.sum()))
 reports.append(report);print(json.dumps(report),flush=True)
 if simple:
  # Retain exact recurrent state IDs and successor edges, small enough to replay.
  cyclic.append({'sequence':list(seq),'edges':[[int(nodes[a]),int(nodes[b])] for a,b in zip(iu,iv)]})
 else:cyclic.append({'sequence':list(seq),'non_simple':True})
 del graph,nodes,uu,vv,lab,sizes,same,iu,iv,indeg,outdeg,cycs,cyclic_nodes,cu,cv,rank
all5=all(r['all_cyclic_simple'] and set(map(int,r['cyclic_sizes']))<={5} for r in reports)
from math import lcm
period=lcm(*(int(k) for r in reports for k in r['cyclic_sizes'])) if all(r['all_cyclic_simple'] for r in reports) else None
res=dict(status='PASS',patterns=len(patterns),phase_orbits=len(reps),allowed_tags=tags,edge_count=len(e),edge_classes=dict(counts),edge_sha256=hashlib.sha256(Path('tight-edges.bin').read_bytes()).hexdigest(),all_cyclic_simple_period5=all5,simple_cycle_common_period=period,max_rank=max(r['max_condensation_rank'] for r in reports),reports=reports,cyclic_edges=cyclic,boundary='Complete two-direction tight graph for actual periodic bulk patterns. No theorem for positive-cost transitions or unclassified bulk; universal bridge analytic. If non-simple cycles occur, no simple-cycle pumping claim.')

assert all5 and period==5 and res['max_rank']==11
cyc={tuple(r['sequence']) for r in reports if r['cyclic_components']}
assert len(cyc)==8 and all(r['cyclic_components']==1 for r in reports if r['cyclic_components'])
def seq(p,i,g):
 return canon(tuple(tag(int(p[i,(j-1)%5]),int(p[i,j]),int(p[i,(j+1)%5]),int(p[g,j])) for j in range(5)))
compat={}
for m in range(5):
 for n in range(5):
  k=sum(all(s in cyc for s in (seq(p,6%5,7%5),seq(p,(m-7)%5,(m-8)%5),seq(p.T,6%5,7%5),seq(p.T,(n-7)%5,(n-8)%5))) for p in patterns)
  if k:compat[f'{m},{n}']=k
assert compat=={'1,4':2,'2,4':2,'4,1':2,'4,2':2,'4,4':8}
res['compatibility']=compat
# Exact corner dual, all 63 constraints.
Y=[[189,118,111,105,110,170,85],[118,7,91,99,40,51,85],[111,91,57,90,125,79,85],[105,96,96,54,91,85,85],[113,37,122,94,70,85,85],[170,57,76,85,85,85,85],[85,85,85,85,85,85,85]]
R={(i,j) for i in range(7) for j in range(7)}
U=R|{(7,j) for j in range(7)}|{(i,7) for i in range(7)}
for i,j in U:
 N=[(a,b) for a,b in R if abs(a-i)+abs(b-j)<=1]
 c=len(N)+int((i,j) in R)*(int(i==0)+int(j==0))
 assert sum(Y[a][b] for a,b in N)<=85*c
assert sum(map(sum,Y))==4473 and min(map(min,Y))>=0
res['corner_dual']={'denominator':85,'numerators':Y,'constraints':len(U),'lower_num':3*(4473-49*85),'lower_den':85}
# Polynomial certificate over integers, ascending coefficients.
def add(a,b):
 z=[0]*max(len(a),len(b))
 for i,x in enumerate(a):z[i]+=x
 for i,x in enumerate(b):z[i]+=x
 while len(z)>1 and z[-1]==0:z.pop()
 return z
def mul(a,b):
 z=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):z[i+j]+=x*y
 return add(z,[])
def scale(a,k):return [k*x for x in a]
def compose(a,b):
 z=[0]
 for x in a[::-1]:z=add(mul(z,b),[x])
 return z
T=[[2],[0,1]]
for k in range(2,18):T.append(add(mul([0,1],T[-1]),scale(T[-2],-1)))
def Rpoly(p):return add([1],add(T[p],compose(T[p],[-1,-1])))
G=[0,2,-1,-5,0,3,1]
A=[-2,17,-5,-41,-10,21,21,12,3]
B=[1,0,-3,-6,-3]
assert add(scale(mul(A,Rpoly(13)),17),scale(mul(B,Rpoly(17)),13))==scale(G,221)
assert G==mul(mul(mul(mul([0,1],[-1,1]),[1,1]),[2,1]),[-1,1,1])
# S^6 G(S+S^-1), expand Laurent without symbolic engine.
from math import comb
L=[0]*13
for i,x in enumerate(G):
 for k in range(i+1):L[6+2*k-i]+=x*comb(i,k)
v=[0]*121;v[0]=1;v[60]=-2;v[120]=1
assert L[-1]==1
for i in range(120,11,-1):
 x=v[i]
 for j,y in enumerate(L):v[i-12+j]-=x*y
assert not any(v)
res['rigidity_polynomial']={'G':G,'A13':A,'B17':B,'L':L,'division_60_square':True}
res['boundaries']={'h':7,'local_radius':300,'good_run':1250,'min_side':615,'period_threshold':81328,'corner_lower':11}

Path('rectangle-q3-global-grammar.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(json.dumps({k:v for k,v in res.items() if k not in ('reports','cyclic_edges')}),flush=True)
