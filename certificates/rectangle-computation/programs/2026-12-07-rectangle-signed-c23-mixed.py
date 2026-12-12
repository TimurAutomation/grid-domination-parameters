"""Exact antichain for C<=23; mixed native proof batch with compact signed predicates.
No inference from UNKNOWN. SAT is rechecked on literal corner and signed endpoint map."""
from pathlib import Path
import hashlib
p=Path('programs/2026-12-07-rectangle-signed-c21-r2.py')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='7449109037d04bc248449c3a4bba0c9e542d45992a3fd2639774fd5d3b062f27'
exec(compile(p.read_text(encoding='utf-8').split('\nresults=[]\nfor w,t1,t2')[0],str(p),'exec'),globals())
from lib.sat_certificate import mixed_batch, write_dimacs
# E>=t for t<=0 iff NOT (E(reversed pair)>=1-t).
def signed_require(c,profile,k):
 if k<=-4:return
 if k>0:return require(c,profile,k)
 root,nodes,order=preds[1-k];profile=profile[9:]+profile[:9];memo={}
 def clause(*xs):
  if any(x is True for x in xs):return
  c.add(*(x for x in xs if x is not False))
 def ge(t):
  if t<2:return not bool(t)
  if t in memo:return memo[t]
  l,*ch=nodes[t];cs=[ge(u) for u in ch]
  if all(type(u)==type(cs[0]) and u==cs[0] for u in cs):
   memo[t]=cs[0];return cs[0]
  a,b=profile[order[l]];z=c.new()
  for guard,u in zip(((a,),(-a,b),(-b,)),cs):clause(*guard,-z,u)
  memo[t]=z;return z
 clause(ge(root))
tests=[(12,4,-3),(12,3,-2),(12,2,-1),(12,1,0),(13,4,-1),(13,3,0),(13,2,1),(14,4,1),(14,3,2),(15,4,3)]
# Exhaustive symbolic coverage before solving, including negative values.
assert all(any(w<=u and a>=x and b>=y for u,x,y in tests) for w in range(12,16) for a in range(-4,5) for b in range(-4,a+1) if 2*w-a-b<=23)
assert 2*16-8>23
Path('cnfs').mkdir();manifest=[]; meta=[]
for w,t1,t2 in tests:
 c,v=encoding(w)
 A=[v[i,8] for i in range(h)]+[v[i,9] for i in range(h)]
 B=[v[8,i] for i in range(h)]+[v[9,i] for i in range(h)]
 signed_require(c,A,t1);signed_require(c,B,t2)
 tag=f'w{w}-e{t1}-{t2}';q=Path('cnfs')/(tag+'.cnf')
 write_dimacs(q,c.rows,c.n)
 manifest.append({'path':q.as_posix(),'sha256':hashlib.sha256(q.read_bytes()).hexdigest()})
 meta.append(dict(case=[w,t1,t2],tag=tag,nvars=c.n,clauses=len(c.rows)))
 del c
mp=Path('signed-manifest.json');mp.write_text(json.dumps({'inputs':manifest},indent=2),encoding='utf-8')
r=mixed_batch(Path.cwd(),mp,Path('mixed'),manifest_sha256=hashlib.sha256(mp.read_bytes()).hexdigest(),scope='Actual 9x9 integer corner, exact signed E1,E2 threshold antichain C<=23',workers=3,timeout=12,conflicts=280000,proof_format='lrat')
results=[]
for mm,rr in zip(meta,r['cases']):
 out=json.loads(Path(rr['outcome']['path']).read_text());rec={**mm,'state':rr['state'],'outcome':rr['outcome'],'sha256':rr['sha256']}
 if rr['state']=='ENCODED_SAT_VERIFIED':
  model=set(x for x in out['model'] if x>0)
  f={x:sum(2*i+j in model for j in (1,2)) for i,x in enumerate(X)}
  ww,z,es=ev(f);w,a,b=mm['case'];assert ww<=w and es[0]>=a and es[1]>=b and z<=23
  rec.update(waste=ww,objective=z,endpoints=es,witness=[[i,j,f[i,j]] for i,j in X])
 results.append(rec);print(json.dumps({k:v for k,v in rec.items() if k!='witness'}),flush=True)
unsat=[z['case'] for z in results if z['state']=='ENCODED_UNSAT_VERIFIED']
coverage=[]
for cap in (22,23):
 missing=[(w,a,b) for w in range(12,16) for a in range(-4,5) for b in range(-4,a+1) if 22<=2*w-a-b<=cap and not any(w<=u and a>=x and b>=y for u,x,y in unsat)]
 coverage.append(dict(cap=cap,missing=missing))
lb=max([22]+[z['cap']+1 for z in coverage if not z['missing']])
res=dict(status='PASS',certified_coupled_lower=lb,global_waste_lower=f'2(m+n)-{72-2*lb}',results=results,coverage=coverage,mixed_seconds=r['seconds'],workers=r['workers'],boundary='All cases complete as antichain; only checked UNSAT proves exclusion. A verified SAT corner caps this relaxation, not the global optimum.')
Path('rectangle-signed-c23-results.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(json.dumps({k:v for k,v in res.items() if k!='results'}),flush=True)
