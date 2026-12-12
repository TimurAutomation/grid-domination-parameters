"""Independent literal certificate replay; no inverse search or solver."""
import json,sys,hashlib
from pathlib import Path
from math import gcd
p=Path(sys.argv[1]);raw=p.read_bytes()
a=json.loads(raw);m,n,D,d,S=(a[k] for k in ('m','n','D','d','S'))
N=m*n; W=a['ray'];X=a['inverse'];R=a['R'];H=a['minimum'];base=a['base']
adj=[[i for i in range(N) if abs(i//m-j//m)+abs(i%m-j%m)<=1] for j in range(N)]
def cross(f):return [sum(f[i] for i in row) for row in adj]
assert a['status']=='PASS' and min(W)>0 and cross(W)==[d]*N and sum(W)==S
assert all(sum(X[i][k] for i in adj[j])==D*(j==k) for j in range(N) for k in range(N))
assert all(sum(R[i] for i in row)%D==0 for row in adj)
assert base==sum(R)%D and d*base%D==0
assert len(H)==D and H[0]==0 and min(H)>=0
assert all(H[(z-R[i])%D]<=H[z]+W[i] for i in range(N) for z in range(D))
rows=a['base_results'];assert [r['q'] for r in rows]==list(range(3,d+3))
for r in rows:
 q=r['q'];f=r['f'];e=[v-q for v in cross(f)]
 assert len(f)==N and min(f)>=0 and min(e)>=0 and e==r['slack']
 B=d*sum(f)-S*q
 assert B==sum(x*y for x,y in zip(W,e))==r['cost']==H[q*base%D]
 assert a['corrections'][q%d]==sum(f)-(S*q+d-1)//d
assert a['all_residues_exact_from_q3'] and not a['tail_seeds']
print('PASS',m,n,'q>=3','D',D,'d',d,'S',S,'gcd(S,d)',gcd(S,d),'edges',D*N,'base',len(rows),'sha256',hashlib.sha256(raw).hexdigest())
print('CORRECTION',[(i,c) for i,c in enumerate(a['corrections']) if c])
