"""Exact local zero-excess rigidity: complete literal CNF, all 55 torus patterns forbidden.
A SAT witness is checked literally; only independently verified LRAT gives a radius."""
from pathlib import Path
import json,hashlib,sys
from itertools import product,combinations
sys.path.insert(0,str(Path.cwd()))
from lib.sat_certificate import mixed_batch,write_dimacs
base=Path('evidence/rectangle-perfect-core-20261207/inputs/rectangle-perfect-core-certificate.json')
assert hashlib.sha256(base.read_bytes()).hexdigest()=='3128f57906773eb10c680e2cefec1d72051f711f43d4f6c489fee074ce3546f2'
patterns={tuple(x) for x in json.loads(base.read_text())['torus']['exact_patterns']}
assert len(patterns)==55
def domain(k):
 R=list(product(range(k),repeat=2))
 X=R+[(i,j) for i in (-1,k) for j in range(k)]+[(i,j) for j in (-1,k) for i in range(k)]
 assert len(set(X))==k*k+4*k
 return R,X
def encoding(k):
 R,X=domain(k);v={x:(2*i+1,2*i+2) for i,x in enumerate(X)};rows=[]
 for a,b in v.values():rows.append([a,-b])
 for i,j in R:
  L=[a for x in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) for a in v[x]]
  assert len(L)==10
  # At most 2: every 3-subset contains a false; at least 2: every 9-subset contains a true.
  rows.extend([-x for x in c] for c in combinations(L,3))
  rows.extend(list(c) for c in combinations(L,9))
 s=(k-5)//2
 for pat in sorted(patterns):
  clause=[]
  for t,(i,j) in enumerate(product(range(s,s+5),repeat=2)):
   a,b=v[i,j]
   clause.extend([a] if pat[t]==0 else [-a,b] if pat[t]==1 else [-b])
  rows.append(clause)
 return rows,2*len(X),v
Path('cnfs').mkdir();manifest=[];meta=[]
for k in (7,11,15,19):
 rows,n,v=encoding(k);p=Path('cnfs')/f'k{k}.cnf';write_dimacs(p,rows,n)
 manifest.append({'path':p.as_posix(),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()})
 meta.append(dict(k=k,nvars=n,clauses=len(rows)))
mp=Path('local-manifest.json');mp.write_text(json.dumps({'inputs':manifest},indent=2),encoding='utf-8')
r=mixed_batch(Path.cwd(),mp,Path('mixed'),manifest_sha256=hashlib.sha256(mp.read_bytes()).hexdigest(),scope='Actual zero-excess k-by-k square plus one-cell cross halo, central 5x5 not any of 55 exact torus patterns',workers=3,timeout=18,conflicts=300000,proof_format='lrat')
results=[]
for z,rr in zip(meta,r['cases']):
 k=z['k'];R,X=domain(k);out=json.loads(Path(rr['outcome']['path']).read_text());rec={**z,'state':rr['state'],'outcome':rr['outcome'],'sha256':rr['sha256']}
 if rr['state']=='ENCODED_SAT_VERIFIED':
  model=set(x for x in out['model'] if x>0)
  f={x:sum(2*i+j in model for j in (1,2)) for i,x in enumerate(X)}
  assert all(f[i,j]+f[i-1,j]+f[i+1,j]+f[i,j-1]+f[i,j+1]==2 for i,j in R)
  s=(k-5)//2;assert tuple(f[i,j] for i,j in product(range(s,s+5),repeat=2)) not in patterns
  rec['witness']=[[i,j,f[i,j]] for i,j in X]
 results.append(rec);print(json.dumps({a:b for a,b in rec.items() if a!='witness'}),flush=True)
closed=[z['k'] for z in results if z['state']=='ENCODED_UNSAT_VERIFIED']
res=dict(status='PASS',certified_radius=(min(closed)-1)//2 if closed else None,smallest_certified_size=min(closed) if closed else None,results=results,boundary='Only verified UNSAT proves rigidity; SAT checked literally; UNKNOWN retained. Does not assert smallest possible radius unless all smaller cases excluded by witnesses.')
Path('rectangle-local-rigidity-results.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(json.dumps({a:b for a,b in res.items() if a!='results'}))
