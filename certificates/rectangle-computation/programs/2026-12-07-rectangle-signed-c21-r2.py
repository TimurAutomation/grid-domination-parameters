"""Exact residual C=21: reuse reordered signed predicate method, add threshold 1.
No repeated solved cases; only three previously unexcluded tuples."""
from pathlib import Path
import hashlib
p=Path('programs/2026-12-07-rectangle-reordered-endpoints.py')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='660d7b32b34ee86398853ba21f9257c27ddd322ead4d1db89e2d9f6ade8558e1'
src=p.read_text(encoding='utf-8')
init=src.split('\nresults=[]\ntests=')[0].replace('for t in (2,3,4):','for t in (1,2,3,4):').replace('candidates=[build(keys,o) for o in orders]','candidates=[build(keys,o) for o in orders] if t!=1 else [build(keys,orders[1])]').replace('root,nodes,transformed=candidates[best];order=orders[best]','root,nodes,transformed=candidates[best];order=orders[best if t!=1 else 1]').replace("'selected':best,","'selected':best if t!=1 else 1,").replace('range(len(orders)),key=lambda i:len(candidates[i][1])','range(len(candidates)),key=lambda i:len(candidates[i][1])')
exec(compile(init,str(p),'exec'),globals())
results=[]
for w,t1,t2 in [(12,2,1),(13,3,2),(13,4,1)]:
 c,v=encoding(w)
 A=[v[i,8] for i in range(h)]+[v[i,9] for i in range(h)]
 B=[v[8,i] for i in range(h)]+[v[9,i] for i in range(h)]
 require(c,A,t1);require(c,B,t2)
 tag=f'w{w}-e{t1}-{t2}'
 out=solve_checked(Path.cwd(),Path(tag),clauses=c.rows,nvars=c.n,scope=f'Exact 9x9 corner W<={w}, reordered signed E1>={t1}, E2>={t2}',conflicts=280000,timeout=22)
 rec={'case':[w,t1,t2],'state':out['state'],'nvars':c.n,'clauses':len(c.rows),'solver':out['solver']}
 if out['state']=='ENCODED_SAT_VERIFIED':
  model=set(x for x in out['model'] if x>0);f={x:sum(a in model for a in v[x]) for x in X}
  ww,z,es=ev(f);assert ww<=w and es[0]>=t1 and es[1]>=t2
  rec.update(waste=ww,objective=z,endpoints=es,witness=[[i,j,f[i,j]] for i,j in X])
 results.append(rec);print(json.dumps({k:v for k,v in rec.items() if k!='witness'}),flush=True)
 del c
lb=22 if all(r['state']=='ENCODED_UNSAT_VERIFIED' for r in results) else 21
res=dict(status='PASS',certified_coupled_lower=lb,results=results,metrics=metrics,global_waste_lower=f'2(m+n)-{72-2*lb}',boundary='Only three remaining C=21 tuples after previous exact exclusions. UNKNOWN not exclusion.')
Path('rectangle-signed-c21-results.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(json.dumps({k:v for k,v in res.items() if k!='results'}),flush=True)
