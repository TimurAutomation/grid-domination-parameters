"""Exact recurrent subgraphs of complete frozen tight grammar.
Boolean power equality gives all future lengths, not merely observed cycles."""
from pathlib import Path
import json,hashlib
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
def pin(p,s):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==s;return p
base='evidence/rectangle-tight-grammar-20261207/inputs/'
cert=json.loads(pin(base+'rectangle-tight-grammar-certificate.json','103a310fc2e7d284226830e623c2c58d84e5614cfd0703a9cef5595fcd63ab7d').read_text())
e=np.fromfile(pin(base+'tight-edges.bin','85a5e4e994ee5851b0632c4ecc9a954cc54f3cea8b548b696cd11967036eaffd'),dtype=np.dtype([('src','<u4'),('dst','<u4'),('tag','u1')]))
assert len(e)==380021
S=3**18;groups={t:np.flatnonzero(e['tag']==t) for t in cert['allowed_tags']}
results=[]
for rr in cert['reports']:
 seq=rr['sequence'];u=[];v=[]
 for phase,t in enumerate(seq):
  z=e[groups[t]];u.append(z['src'].astype(np.int64)+phase*S);v.append(z['dst'].astype(np.int64)+((phase+1)%5)*S)
 u=np.concatenate(u);v=np.concatenate(v)
 nodes,inv=np.unique(np.concatenate([u,v]),return_inverse=True)
 uu,vv=inv[:len(u)],inv[len(u):];del u,v,inv
 graph=coo_matrix((np.ones(len(uu),dtype=np.int8),(uu,vv)),shape=(len(nodes),len(nodes))).tocsr()
 nc,lab=connected_components(graph,directed=True,connection='strong')
 same=lab[uu]==lab[vv];cu,cv=lab[uu[~same]],lab[vv[~same]]
 rank=np.zeros(nc,dtype=np.int32)
 for _ in range(rr['max_condensation_rank']+1):
  nxt=rank.copy();np.maximum.at(nxt,cu,rank[cv]+1);rank=nxt
 assert np.all(rank[cu]>rank[cv]) and int(rank.max(initial=0))==rr['max_condensation_rank']
 comp=np.unique(lab[uu[same]]);assert len(comp)==rr['cyclic_components']<=1
 result=dict(sequence=seq,rank=int(rank.max(initial=0)),recurrent=None)
 if len(comp):
  ids=np.flatnonzero(lab==comp[0]);k=len(ids);assert 5<=k<=12
  a=np.zeros((k,k),dtype=bool)
  for i,j in zip(uu[same],vv[same]):a[np.searchsorted(ids,i),np.searchsorted(ids,j)]=True
  # Independent exact Boolean multiplication, no numeric approximation.
  mat=[tuple(int(j) for j in np.flatnonzero(row)) for row in a]
  def step(rows):
   return tuple(sum(1<<j for j in set(x for b in range(k) if mask>>b&1 for x in mat[b])) for mask in rows)
  powers=[tuple(1<<i for i in range(k))]
  for _ in range(100):powers.append(step(powers[-1]))
  assert all(all(any(p[i]>>j&1 for p in powers) for j in range(k)) for i in range(k))
  t=next((i for i in range(96) if powers[i]==powers[i+5]),None)
  # Independent replay by literal Boolean matrix multiplication.
  z=np.eye(k,dtype=bool);npows=[z]
  for _ in range(100):z=np.any(z[:,:,None]&a[None,:,:],axis=1);npows.append(z)
  assert all(tuple(sum(1<<int(j) for j in np.flatnonzero(row)) for row in v)==p for v,p in zip(npows,powers))
  assert t is not None
  assert np.array_equal(npows[t],npows[t+5])
  # Reject actual mutant: a wrong equality at t-1 (where t>0).
  if t:assert powers[t-1]!=powers[t+4]
  result['recurrent']=dict(size=k,edges=int(a.sum()),threshold=t,nodes=list(map(int,nodes[ids])),adjacency=[list(x) for x in mat],power_at_threshold=list(powers[t]))
 results.append(result);print(json.dumps(result),flush=True)
 del graph,nodes,uu,vv,lab,same,cu,cv,rank
threshold=max(r['recurrent']['threshold'] for r in results if r['recurrent'])
res=dict(status='PASS',period=5,recurrent_threshold=threshold,max_rank=max(r['rank'] for r in results),all_recurrent_components=len([r for r in results if r['recurrent']]),rows=results,boundary='Boolean powers equality at t,t+5 implies equality for every length >=t by multiplication; complete frozen graph and strict condensation rank certify all long paths. Actual full-grid bridge analytic.')
Path('rectangle-tight-period-certificate.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(json.dumps({k:v for k,v in res.items() if k!='rows'}))
