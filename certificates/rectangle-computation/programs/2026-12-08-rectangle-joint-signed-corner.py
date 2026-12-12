"""Exact signed C9 corner by shared physical corner and both ghost profiles.
All low half-charge physical corner patches covered using exact residual-state lower.
"""
from pathlib import Path
import hashlib,json,struct,zlib,numpy as np
src=Path('programs/2026-12-08-rectangle-full-corner-exact19x24.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='b69ec24a1bba55a2ab47880f72857bdb3d39e89dc05a2cb921a07114b6e977f0'
exec(compile(src.read_text(encoding='utf-8').split('s19,t19=backward')[0],str(src),'exec'),globals())
raw=Path('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677'
d=dict(struct.iter_unpack('<QB',zlib.decompress(raw)));K=3**9;pw=3**np.arange(8,-1,-1)
keys=set(d)|{k%K*K+k//K for k in d}
ep=np.array([(k,d.get(k%K*K+k//K,0)-d.get(k,0)) for k in sorted(keys) if d.get(k%K*K+k//K,0)>d.get(k,0)],dtype=np.int64)
assert len(ep)==238457
bb=W[dd];rr=R[dd];ak=bb@pw;order=np.argsort(ak);counts=np.bincount(ak,minlength=K);off=np.r_[0,np.cumsum(counts)]
# Zero lower for nonpositive E; exact negative possibilities from every positive E.
end=np.zeros(N,dtype=np.int32);checks=0
for k in range(0,len(ep),2000):
 pair=ep[k:k+2000];A=pair[:,0]//K;B=pair[:,0]%K;cc=(B[:,None]//pw)%3
 lens=counts[A];idx0=np.repeat(np.arange(len(pair)),lens)
 within=np.arange(int(lens.sum()))-np.repeat(np.cumsum(lens)-lens,lens)
 st=order[off[A[idx0]]+within];c=cc[idx0];r=rr[st]
 ok=(c[:,:8]>=r[:,:8]).all(axis=1)
 z=np.maximum(0,c-r).sum(axis=1)-pair[idx0,1]
 np.minimum.at(end,st[ok],z[ok]);checks+=len(st)
assert checks==22438621
# Exact reverse half relaxation, all coefficients1 and artificial left0.
g=end.copy();tab={}
for j in range(8,-1,-1):
 tab[j,9]=g
 for i in range(8,-1,-1):
  size,oo=ops[i];out=np.full(size,1000000,dtype=np.int32)
  for c,(use,dst,co,oc,edge) in enumerate(oo):
   out[use]=np.minimum(out[use],g[dst]+co+int(j>0)*oc+edge)
  g=out;tab[j,i]=g
assert g[0]==12
# If C<=2k+1, at least one signed half <=k. Because both half relaxations
# lower the true oriented signed charges, enumerate that half and transpose.
# Use target C<=31 (k=15); outside bank C>=32.
bank,visits=enumerate_prefix(18,9,15,tab)
print('JOINT SIGNED BANK',len(bank),visits,flush=True)
B=(np.arange(K)[:,None]//pw)%3
# Dense potential rows only constructed on demand, cache actual A.
from functools import lru_cache
@lru_cache(maxsize=64)
def evec(A):
 return np.fromiter((d.get(int(b)*K+A,0)-d.get(A*K+int(b),0) for b in range(K)),dtype=np.int16,count=K)
def half(f):
 q=prefix(f,18)
 if q is None:return 1000000
 p,k=q
 return p+int(end[k])
def ghost_cost(f):
 z=cross(f)
 # Interior receivers must already be valid, no exterior ghost can help.
 if np.any(z[:8,:8]<2):return 1000000,None
 # Actual corner total C=2*(top+left+sum excess)-Eright-Ebottom.
 # Remove last row/column from fixed excess; optimize their ghost contributions
 # by last ghost digit, couple bottom-right receiver exactly.
 A=int(f[:,-1]@pw);D0=int(f[-1,:]@pw)
 def line(A,v):
  ok=(B[:,:8]+v[None,:8]>=2).all(axis=1)
  a=2*np.maximum(0,B[:,:8]+v[None,:8]-2).sum(axis=1)-evec(A)
  a=np.where(ok,a,1000000)
  return [int(a[B[:,-1]==i].min()) for i in range(3)]
 x=line(A,z[:,-1]);y=line(D0,z[-1,:])
 base=2*(int(f[0].sum())+int(f[:,0].sum())+int(np.maximum(0,z[:8,:8]-2).sum()))
 opts=[(base+x[i]+y[j]+2*max(0,int(z[-1,-1])+i+j-2),i,j) for i in range(3) for j in range(3) if z[-1,-1]+i+j>=2]
 return min(opts)[0],dict(base=base,right=x,bottom=y,corner=int(z[-1,-1]),chosen=min(opts)[1:])
best=32;hist={};witness=None;tested=0;skips=0
for f,c in bank:
 other=half(f.T)
 if c+other>=best:skips+=1;continue
 v,details=ghost_cost(f);tested+=1;hist[v]=hist.get(v,0)+1
 if v<best:
  best=v;witness=dict(patch=f.tolist(),details=details,half_lower=[c,other]);print('NEW MIN',best,'tested',tested,flush=True)
assert best>=24
result=dict(status='PASS',scope='all actual min>=18 signed 9x9 corners',lower=best,bank=len(bank),visits=visits,ghost_tests=tested,pruned=skips,endpoint_checks=checks,observed_costs=hist,witness=witness,boundary='Joint ghost relaxation is a necessary lower bound, not a realizable full rectangle; C<=31 all covered by cheap-half symmetry.')
Path('rectangle-joint-signed-corner.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print({k:v for k,v in result.items() if k!='witness'},flush=True)
