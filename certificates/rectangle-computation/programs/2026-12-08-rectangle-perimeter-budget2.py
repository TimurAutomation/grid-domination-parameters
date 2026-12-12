"""Exact necessary weighted perimeter for B<=2, plus three-minimal-corner branch.
All intermediate lengths relaxed to their mod-five classes only."""
from pathlib import Path
import numpy as np,json,hashlib,zlib,subprocess
from itertools import product
from collections import Counter
import struct
K=19683;rev=lambda k:(k%K)*K+k//K
f=Path('rectangle-triangle-cap33.json')
D=json.loads(f.read_bytes())
C={}
for r in D['banks']['4']:
 k=r['a'],r['b'];c=r['c']-2
 C[k]=min(C.get(k,2),c)
assert min(C.values())==0 and max(C.values())<=1
P=sorted(C)
q=np.array([C[k] for k in P],dtype=np.int16)
E=sorted(set(x for p in P for x in p));idx={x:i for i,x in enumerate(E)}
p0=np.array([idx[x[0]] for x in P]);p1=np.array([idx[x[1]] for x in P])
print('CAP33 PAIRS',len(P),dict(Counter(q.tolist())),'ENDS',len(E),flush=True)
Path('rectangle-perimeter-budget2-ends.bin').write_bytes(np.array(E,dtype='<u4').tobytes())
raw=Path('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677'
Path('rectangle-perimeter-budget2-D.bin').write_bytes(zlib.decompress(raw))
for kind,name in [('reverse','dist'),('forward','forward')]:
 exe=str(Path('rectangle-perimeter-budget2-'+kind+'.exe').resolve())
 subprocess.run(['rustc','--edition=2021','-O','programs/2026-12-08-rectangle-perimeter-budget-'+name+'.rs','-o',exe],check=True)
 subprocess.run([exe,'rectangle-perimeter-budget2-D.bin','rectangle-perimeter-budget2-ends.bin','rectangle-perimeter-budget2-'+kind+'.bin','2'],check=True)
r=Path('rectangle-perimeter-budget2-reverse.bin').read_bytes()
assert r==Path('rectangle-perimeter-budget2-forward.bin').read_bytes()
M=np.frombuffer(r,dtype=np.uint8).reshape(len(E),len(E),5).astype(np.int16)
assert np.array_equal(M,M.transpose(1,0,2))
# rows indexed by source/target endpoint of inward-oriented corners.
H=[M[np.ix_(p0,p0,[l])][:,:,0] for l in range(5)]
V=[M[np.ix_(p1,p1,[l])][:,:,0] for l in range(5)]
def multiply(A,B):
 out=np.full((len(P),len(P)),100,dtype=np.int16)
 for i,c in enumerate(q):np.minimum(out,A[:,i,None]+c+B[None,i,:],out=out)
 return out
rows=[]
for m,n in product(range(5),repeat=2):
 A=H[(n-26)%5];B=V[(m-26)%5]
 Q=multiply(A,B)+multiply(B,A)+q[:,None]+q[None,:]
 v=int(Q.min());a,d=np.unravel_index(Q.argmin(),Q.shape)
 b=int((A[a]+q+B[:,d]).argmin());c=int((B[a]+q+A[:,d]).argmin())
 rows.append(dict(m=m,n=n,lower=v,chosen=[P[i] for i in (a,b,c,d)],costs=[int(q[i]) for i in (a,b,c,d)],edges=list(map(int,(A[a,b],B[a,c],B[b,d],A[c,d])))))
print('LOWERS',[[rows[5*m+n]['lower'] for n in range(5)] for m in range(5)],flush=True)
# Missing any corner above33: in B2, exactly one T4=34, other three
# cost32 and all outside edges tight. Two-edge L of three minimal corners
# exists only when both dimensions are residue4 (proved by exact-length
# graph; independently verified here using mod5 relaxation).
cheap=np.flatnonzero(q==0)
L=[]
for m,n in product(range(5),repeat=2):
 A=H[(n-26)%5][np.ix_(cheap,cheap)];B=V[(m-26)%5][np.ix_(cheap,cheap)]
 count=int(((A==0).any(axis=1)&(B==0).any(axis=1)).sum())
 if count:L.append([m,n,count])
assert L==[[4,4,8]],L
closed=[(m,n) for m,n in ((0,1),(2,3)) if rows[5*m+n]['lower']>2 and rows[5*n+m]['lower']>2]
result=dict(status='PASS',scope='All min>=26 with B2 classes (0,1),(2,3), exact if closed, other residues diagnostic only',joint_pair_keys=len(P),corner_hist=dict(Counter(q.tolist())),endpoints=len(E),pair_matrix_sha256=hashlib.sha256(r).hexdigest(),forward_reverse_equal=True,three_minimum_L=L,rows=rows,closed=closed,corner_bank_sha256=hashlib.sha256(f.read_bytes()).hexdigest())
Path('rectangle-perimeter-budget2.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print('B2 CLOSED',closed,flush=True)
