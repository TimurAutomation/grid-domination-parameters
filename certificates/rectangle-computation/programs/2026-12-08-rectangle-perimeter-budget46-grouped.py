"""Exact grouped min-plus join of simultaneous physical corner endpoint pairs."""
from pathlib import Path
import numpy as np,json,hashlib,sys
from itertools import product
from collections import Counter
cap=int(sys.argv[1]) if len(sys.argv)>1 else 2
D=json.loads(Path('rectangle-triangle-cap35.json').read_bytes())
C={}
for r in D['banks']['4']:
 k=r['a'],r['b'];c=r['c']-2
 C[k]=min(C.get(k,4),c)
P=sorted(C);q=np.array([C[k] for k in P],dtype=np.int16)
E=sorted(set(x for p in P for x in p));idx={x:i for i,x in enumerate(E)}
p0=np.array([idx[x[0]] for x in P]);p1=np.array([idx[x[1]] for x in P])
assert np.array_equal(np.fromfile('rectangle-perimeter-budget46-ends.bin',dtype='<u4'),E)
raw=Path('rectangle-perimeter-budget46-reverse.bin').read_bytes()
assert raw==Path('rectangle-perimeter-budget46-forward.bin').read_bytes()
M=np.frombuffer(raw,dtype=np.uint8).reshape(len(E),len(E),5).astype(np.int16)
assert np.max(M)<=cap+1 and np.array_equal(M,M.transpose(1,0,2))
cheap=np.flatnonzero(q<=1)
assert len(cheap)==140
print('EXACT CORNER QUOTIENT',len(P),dict(Counter(q.tolist())),len(E),'cheap',len(cheap),flush=True)
rows=[]
for m,n in product(range(5),repeat=2):
 if m==4 or n==4:continue
 budget=6-2*((2*m*n+2*m+2*n)%5)
 if budget not in (4,6):continue
 H=M[:,:,(n-26)%5];V=M[:,:,(m-26)%5]
 # Any strict four-corner choice has at least one q<=1; reflect that
 # corner to TL. Both paths must end at the SAME opposite corner.
 def route(start,first,second,pa,pb):
  seed=np.full(len(E),100,dtype=np.int16)
  np.minimum.at(seed,pb,first[start,pa]+q)
  # Exact group: each intermediate corner represented by both endpoints.
  out=(seed[:,None]+second).min(axis=0)
  return out[pb]
 # route() returns vector indexed by opposite corner's second endpoint.
 R={a:route(a,H,V,p0,p1) for a in np.unique(p0[cheap])}
 S={a:route(a,V,H,p1,p0) for a in np.unique(p1[cheap])}
 low=100
 for i in cheap:
  z=q[i]+q+R[p0[i]]+S[p1[i]]
  low=min(low,int(z.min()))
 # High corner costs >=4, at most one; reflect it to BR. Other
 # three corners cost <=budget-4. Common TL and both adjacent routes.
 k=np.flatnonzero(q<=budget-4)
 high=100
 for i in k:
  z=q[i]+int((H[p0[i],p0[k]]+q[k]).min())+int((V[p1[i],p1[k]]+q[k]).min())+4
  high=min(high,z)
 rec=dict(m=m,n=n,budget=budget,low_branch_lower=low,high_branch_lower=int(high),excluded=bool(min(low,high)>budget))
 rows.append(rec);print('DECISION',rec,flush=True)
result=dict(status='PASS',scope='B4/B6 necessary two-branch perimeter lower; exact original U iff both branches excluded',cap=cap,corner_keys=len(P),hist=dict(Counter(q.tolist())),endpoints=len(E),rows=rows,closed=[[r['m'],r['n']] for r in rows if r['excluded']],matrix_sha256=hashlib.sha256(raw).hexdigest())
Path('rectangle-perimeter-budget46-grouped.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
