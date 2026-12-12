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
rs=pin('programs/2026-12-07-rectangle-tight-grammar.rs','e231e882e9d007ba6951b2dca181d66e7f88fcd5a2de23ed42ea780d371ebdb6')
raw=zlib.decompress(pin('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib','bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677').read_bytes())
core=json.loads(pin('evidence/rectangle-perfect-core-20261207/inputs/rectangle-perfect-core-certificate.json','3128f57906773eb10c680e2cefec1d72051f711f43d4f6c489fee074ce3546f2').read_text())
patterns=np.array(core['torus']['exact_patterns'],dtype=np.int8).reshape(55,5,5)
def tag(a,b,c,g):return ((a*3+b)*3+c)*3+g
seqs=[tuple(tag(int(p[3,(j-1)%5]),int(p[3,j]),int(p[3,(j+1)%5]),int(p[4,j])) for j in range(5)) for p in patterns]
canon=lambda a:min(a[i:]+a[:i] for i in range(5))
reps=sorted(set(map(canon,seqs)))
tags=sorted(set(x for r in reps for x in r));Path('tight-tags.bin').write_bytes(bytes(int(i in tags) for i in range(81)))
Path('tight-D.bin').write_bytes(raw)
subprocess.run(['rustc','--edition=2021','-O',str(rs),'-o','tight-native.exe'],check=True,timeout=25)
subprocess.run([str(Path('tight-native.exe').resolve()),'tight-D.bin','tight-tags.bin','tight-edges.bin'],check=True,timeout=45)
K=3**9;S=K*K
dt=np.dtype([('src','<u4'),('dst','<u4'),('tag','u1')]);e=np.fromfile('tight-edges.bin',dtype=dt)
assert len(e)>0
D=dict(struct.iter_unpack('<QB',raw));keys=np.array(sorted(D),dtype=np.int64);vals=np.array([D[int(k)] for k in keys],dtype=np.int16)
keys=np.append(keys,2**62);vals=np.append(vals,np.int16(0))
def lookup(x):
 j=np.searchsorted(keys,x);return np.where(keys[j]==x,vals[j],0).astype(np.int16)
def reverse(x):return (x%K)*K+x//K
# Independent literal full cross equation and both exact potential inequalities for every stored edge.
P=np.array([[(k//3**(8-i))%3 for i in range(9)] for k in range(K)],dtype=np.int16)
V=P.copy();V[:,1:]+=P[:,:-1];V[:,:-1]+=P[:,1:]
counts=Counter()
for i in range(0,len(e),200000):
 z=e[i:i+200000];u=z['src'].astype(np.int64);v=z['dst'].astype(np.int64);g=z['tag']%3
 a=u//K;b=u%K;c=v%K
 assert np.all(v//K==b) and np.all(u<S) and np.all(v<S)
 s=P[a]+V[b]+P[c];s[:,-1]+=g
 assert np.min(s)>=2
 w=P[b,0]+(s-2).sum(axis=1)
 du,dv=lookup(u),lookup(v);ru,rv=lookup(reverse(u)),lookup(reverse(v))
 assert np.all(w==1+du-dv) and np.all(w==1+rv-ru)
 t=((P[a,-1]*3+P[b,-1])*3+P[c,-1])*3+g
 assert np.all(t==z['tag']) and set(map(int,np.unique(t)))<=set(tags)
 counts['zero_H']+=int(np.sum(du+ru==0));counts['positive_H']+=int(np.sum(du+ru>0))
# Each source/target pair can be used with different ghost g, but unique within tag.
packed=(e['src'].astype(np.uint64)*np.uint64(S)+e['dst'].astype(np.uint64))*81+e['tag'].astype(np.uint64)
assert len(np.unique(packed))==len(e)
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
Path('rectangle-tight-grammar-certificate.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(json.dumps({k:v for k,v in res.items() if k not in ('reports','cyclic_edges')}),flush=True)
