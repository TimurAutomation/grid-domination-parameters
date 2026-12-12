"""Exact physical first-attainment of every signed 8x8 minimum.
All shortest multisets via certified residual potential. Numerical solver only proposes upper."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import numpy as np,json,hashlib,time
from scipy.optimize import milp,Bounds,LinearConstraint
root=Path('evidence/rectangle-hard-completion-20261209/inputs')
Q=json.loads((root/'rectangle-8x8-transfer-quotient.json').read_bytes());C=json.loads((root/'rectangle-hard-completion.json').read_bytes())
Dfile=root/'rectangle-8x8-potential.bin';assert hashlib.sha256(Dfile.read_bytes()).hexdigest()==C['8x8']['potential_sha256']
dist=np.fromfile(Dfile,dtype='<u2');mods=Q['mods'];assert len(dist)==Q['group_size'] and dist[0]==0
inv=json.loads(Path('evidence/rectangle-hard-residue-inverse-20261209/inputs/rectangle-hard-residue-inverse.json').read_bytes())['rows'][1]
X=np.array(inv['inverse'],dtype=np.int64);den=inv['inverse_den'];A=np.array([[int(abs(i//8-j//8)+abs(i%8-j%8)<=1) for j in range(64)] for i in range(64)],dtype=np.int64)
assert np.array_equal(X@A,den*np.eye(64,dtype=np.int64))
ray=np.array(Q['ray'],dtype=np.int64);assert min(ray)>0 and min(A@ray)==27 and sum(ray)==400 and np.array_equal(X.sum(axis=1)*27,den*ray)
weights=Q['weights'];R=Q['rows'];base=Q['base'];costs=C['8x8']['costs']
assert len(weights)==64 and all(w>0 for w in weights) and np.array_equal(np.array(weights,dtype=np.int64)@A,np.full(64,27))
def idx(z):return z[0]+mods[0]*(z[1]+mods[1]*(z[2]+mods[2]*z[3]))
def target(q):return tuple(q*b%h for b,h in zip(base,mods))
def lower(q):return (400*q+costs[q%27])//27
assert all((400*q+costs[q%27])%27==0 and dist[idx(target(q))]==costs[q%27] for q in range(27))
G=[tuple(-R[i][j]%mods[i] for i in range(4)) for j in range(64)]
order=sorted(range(64),key=lambda j:(-weights[j],j))
def sub(a,b):return tuple((x-y)%h for x,y,h in zip(a,b,mods))
def literal(q,f,k):
 a=np.array(f,dtype=np.int64);assert len(a)==64 and min(a)>=0 and min(A@a)>=q and sum(a)==k
def solve(q):
 B=costs[q%27];counts=np.zeros(64,dtype=np.int64);best=None;best_k=10**9;nodes=0;leaves=0;st=time.monotonic();complete=True
 def dfs(i,b,g):
  nonlocal nodes,leaves,best,best_k,complete
  nodes+=1
  if int(dist[idx(g)])!=b:return False
  if nodes%16384==0 and (nodes>3000000 or time.monotonic()-st>20):complete=False;return True
  if b==0:
   assert g==(0,0,0,0);leaves+=1
   num=X@(q+counts);assert np.all(num%den==0)
   f=num//den
   assert np.array_equal(A@f,q+counts) and sum(f)==lower(q)
   k=max(0,max(-int(v)//int(w)+(int(v)%int(w)!=0) for v,w in zip(f,ray))) if False else max(0,max((-int(v)+int(w)-1)//int(w) for v,w in zip(f,ray)))
   if k<best_k:
    best_k=k;best=(f+k*ray).tolist();literal(q+27*k,best,lower(q+27*k))
   return k==0
  for j in range(i,64):
   v=order[j];w=weights[v]
   if w>b:continue
   g2=sub(g,G[v])
   if int(dist[idx(g2)])!=b-w:continue
   counts[v]+=1
   stop=dfs(j,b-w,g2)
   counts[v]-=1
   if stop:return True
  return False
 dfs(0,B,target(q))
 return dict(q=q,lower=lower(q),budget=B,nodes=nodes,leaves=leaves,complete=complete,tail=None if best is None else q+27*best_k,witness=best)
old=json.loads(Path('evidence/rectangle-symmetric-face-20261209/inputs/rectangle-symmetric-face.json').read_bytes())['rows'][1]
seedbank={z['q']:z['f'] for z in old['seeds']};seedbank[27]=ray.tolist()
def propose(q,k):
 if q in seedbank and sum(seedbank[q])==k:return seedbank[q]
 for a in range(1,q):
  if a in seedbank and q-a in seedbank:
   f=[x+y for x,y in zip(seedbank[a],seedbank[q-a])]
   if sum(f)==k:return f
 s=milp(np.zeros(64),integrality=np.ones(64),bounds=Bounds(0,q),constraints=LinearConstraint(np.vstack((A,np.ones(64))),np.r_[np.full(64,q),k],np.r_[np.full(64,np.inf),k]),options={'time_limit':2.5})
 if s.x is None:return None
 f=np.rint(s.x).astype(np.int64)
 if max(abs(f-s.x))>1e-5 or min(f)<0 or min(A@f)<q or sum(f)!=k:return None
 return f.tolist()
out=[]
for q in range(3,30):
 r=solve(q)
 if r['tail']==q:seedbank[q]=r['witness'];r['exact']=True
 elif r['complete'] and r['tail'] is not None:
  f=propose(q,lower(q)+1)
  if f is not None:literal(q,f,lower(q)+1);r['prefix_upper']=f;r['exact']=True;seedbank[q]=f
 out.append(r)
 print({k:v for k,v in r.items() if k not in ('witness','prefix_upper')},flush=True)
 Path('rectangle-8x8-physical-close.json').write_text(json.dumps(dict(status='PASS',rows=out),indent=2),encoding='utf-8')
print('COMPLETE',sum(r.get('exact',False) for r in out),'/27',flush=True)
