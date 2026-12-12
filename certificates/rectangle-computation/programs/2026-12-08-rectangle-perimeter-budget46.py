"""Exact necessary weighted perimeter for B<=2, plus three-minimal-corner branch.
All intermediate lengths relaxed to their mod-five classes only."""
from pathlib import Path
import numpy as np,json,hashlib,zlib,subprocess,sys
from itertools import product
from collections import Counter
import struct
cap=int(sys.argv[1]) if len(sys.argv)>1 else 2
assert 2<=cap<=6
K=19683;rev=lambda k:(k%K)*K+k//K
f=Path('rectangle-triangle-cap35.json')
D=json.loads(f.read_bytes())
C={}
for r in D['banks']['4']:
 k=r['a'],r['b'];c=r['c']-2
 C[k]=min(C.get(k,2),c)
assert min(C.values())==0 and max(C.values())<=3
P=sorted(C)
q=np.array([C[k] for k in P],dtype=np.int16)
E=sorted(set(x for p in P for x in p));idx={x:i for i,x in enumerate(E)}
p0=np.array([idx[x[0]] for x in P]);p1=np.array([idx[x[1]] for x in P])
print('CAP35 PAIRS',len(P),dict(Counter(q.tolist())),'ENDS',len(E),flush=True)
Path('rectangle-perimeter-budget46-ends.bin').write_bytes(np.array(E,dtype='<u4').tobytes())
raw=Path('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677'
Path('rectangle-perimeter-budget46-D.bin').write_bytes(zlib.decompress(raw))
for kind,name in [('reverse','dist'),('forward','forward')]:
 exe=str(Path('rectangle-perimeter-budget46-'+kind+'.exe').resolve())
 subprocess.run(['rustc','--edition=2021','-O','programs/2026-12-08-rectangle-perimeter-budget-'+name+'.rs','-o',exe],check=True)
 subprocess.run([exe,'rectangle-perimeter-budget46-D.bin','rectangle-perimeter-budget46-ends.bin','rectangle-perimeter-budget46-'+kind+'.bin',str(cap)],check=True)
r=Path('rectangle-perimeter-budget46-reverse.bin').read_bytes()
assert r==Path('rectangle-perimeter-budget46-forward.bin').read_bytes()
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

L=[];closed=[];decisions=[]
for m,n in product(range(5),repeat=2):
 if m==4 or n==4:continue
 r0=(2*m*n+2*m+2*n)%5;budget=6-2*r0
 if budget not in (4,6):continue
 A=H[(n-26)%5];B=V[(m-26)%5]
 # If a corner has T4>=36, its excess>=4 and only one such corner
 # is possible under B<=6. Remaining three all in the cap35 bank.
 # Their L covers both physical directions, exact joint center.
 cheap=np.flatnonzero(q<=budget-4)
 a0=A[np.ix_(cheap,cheap)];b0=B[np.ix_(cheap,cheap)];qq=q[cheap]
 ell=int((qq+(a0+qq[None,:]).min(axis=1)+(b0+qq[None,:]).min(axis=1)).min())
 low=rows[5*m+n]['lower'];high=4+ell
 rec=dict(m=m,n=n,budget=budget,low_branch_lower=low,high_branch_lower=high,L=ell,excluded=min(low,high)>budget)
 decisions.append(rec)
 if rec['excluded']:closed.append([m,n])
 print('DECISION',rec,flush=True)
result=dict(status='PASS',scope='Necessary weighted four-corner join and one-high-corner branch for B4/B6; exact if both lower branches exceed budget',distance_cap=cap,joint_pair_keys=len(P),corner_hist=dict(Counter(q.tolist())),endpoints=len(E),pair_matrix_sha256=hashlib.sha256(r).hexdigest(),forward_reverse_equal=True,rows=rows,decisions=decisions,closed=closed,corner_bank_sha256=hashlib.sha256(f.read_bytes()).hexdigest())
Path('rectangle-perimeter-budget46.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print('B4/B6 CLOSED',closed,flush=True)
