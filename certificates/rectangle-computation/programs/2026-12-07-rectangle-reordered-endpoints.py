"""Changed-premise signed predicates: exact reordered decision diagrams.
Select smallest of grouped/interleaved/reversed row orders; verify exact inverse key set.
Use prior exclusions to test only the three remaining C<=20 cases."""
from pathlib import Path
import ast,hashlib
p=Path('programs/2026-12-07-rectangle-signed-endpoints.py')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='c0bd82076511a643647d0b9f22fa5064b6af574663a9340ccb3cb27a45cf8782'
# Reuse pinned setup and mathematical functions, not earlier solver runs.
src=p.read_text(encoding='utf-8')
exec(compile(src.split('\npreds={t:predicate(t)')[0],str(p),'exec'),globals())
node=next(x for x in ast.parse(src).body if isinstance(x,ast.FunctionDef) and x.name=='ev')
exec(compile(ast.Module(body=[node],type_ignores=[]),str(p),'exec'),globals())
orders=[tuple(range(18)),tuple(i for j in range(9) for i in (j,j+9)),tuple(i for j in reversed(range(9)) for i in (j,j+9)),tuple(list(range(9,18))+list(range(9)))]
def trits(k):
 a=[0]*18
 for i in range(17,-1,-1):k,a[i]=divmod(k,3)
 return a
def code(a):
 v=0
 for x in a:v=3*v+x
 return v
def build(keys,order):
 transformed=sorted(code([a[i] for i in order]) for a in map(trits,keys))
 nodes={};intern={}
 def make(lo,hi,level,base):
  if lo==hi:return 0
  if level==18:
   assert hi==lo+1 and transformed[lo]==base;return 1
  step=powers[17-level];a=bisect_left(transformed,base+step,lo,hi);b=bisect_left(transformed,base+2*step,a,hi)
  ch=(make(lo,a,level+1,base),make(a,b,level+1,base+step),make(b,hi,level+1,base+2*step))
  if ch[0]==ch[1]==ch[2]:return ch[0]
  z=(level,*ch)
  if z not in intern:intern[z]=len(nodes)+2;nodes[intern[z]]=z
  return intern[z]
 root=make(0,len(transformed),0,0)
 return root,nodes,transformed
preds={};metrics={}
for t in (2,3,4):
 keys=sorted(k for k,v in E.items() if v>=t)
 candidates=[build(keys,o) for o in orders]
 best=min(range(len(orders)),key=lambda i:len(candidates[i][1]))
 root,nodes,transformed=candidates[best];order=orders[best]
 # Exact inverse reconstruction: compare original keys, not only transformed membership.
 found=[]
 def walk(u,level,base):
  if u<2:
   if u:
    for key in range(base,base+powers[18-level]):
     digits=trits(key);orig=[0]*18
     for i,j in enumerate(order):orig[j]=digits[i]
     found.append(code(orig))
   return
  l,*ch=nodes[u];assert l>=level
  for pref in range(powers[l-level]):
   b=base+pref*powers[18-l]
   for j,c in enumerate(ch):walk(c,l+1,b+j*powers[17-l])
 walk(root,0,0);assert sorted(found)==keys
 preds[t]=(root,nodes,order)
 metrics[t]={'nodes':[len(v[1]) for v in candidates],'selected':best,'keys':len(keys)}
print(json.dumps(metrics),flush=True)
def require(c,profile,k):
 root,nodes,order=preds[k];memo={}
 def clause(*xs):
  if any(x is True for x in xs):return
  c.add(*(x for x in xs if x is not False))
 def ge(t):
  if t<2:return bool(t)
  if t in memo:return memo[t]
  l,*ch=nodes[t];cs=[ge(u) for u in ch]
  if all(type(u)==type(cs[0]) and u==cs[0] for u in cs):
   memo[t]=cs[0];return cs[0]
  a,b=profile[order[l]];z=c.new()
  for guard,u in zip(((a,),(-a,b),(-b,)),cs):clause(*guard,-z,u)
  memo[t]=z;return z
 clause(ge(root))
results=[]
tests=[(12,2,2),(13,3,3),(13,4,2)]
for w,t1,t2 in tests:
 c,v=encoding(w)
 A=[v[i,8] for i in range(h)]+[v[i,9] for i in range(h)]
 B=[v[8,i] for i in range(h)]+[v[9,i] for i in range(h)]
 require(c,A,t1);require(c,B,t2)
 tag=f'w{w}-e{t1}-{t2}'
 out=solve_checked(Path.cwd(),Path(tag),clauses=c.rows,nvars=c.n,scope=f'Exact 9x9 corner W<={w}, reordered signed E1>={t1}, E2>={t2}',conflicts=220000,timeout=18)
 rec={'case':[w,t1,t2],'state':out['state'],'nvars':c.n,'clauses':len(c.rows),'solver':out['solver']}
 if out['state']=='ENCODED_SAT_VERIFIED':
  model=set(x for x in out['model'] if x>0);f={x:sum(a in model for a in v[x]) for x in X}
  ww,z,es=ev(f);assert ww<=w and es[0]>=t1 and es[1]>=t2
  rec.update(waste=ww,objective=z,endpoints=es,witness=[[i,j,f[i,j]] for i,j in X])
 results.append(rec);print(json.dumps({k:v for k,v in rec.items() if k!='witness'}),flush=True)
 del c
lb=21 if all(r['state']=='ENCODED_UNSAT_VERIFIED' for r in results) else 20
res=dict(status='PASS',certified_coupled_lower=lb,results=results,metrics=metrics,global_waste_lower=f'2(m+n)-{72-2*lb}',boundary='Only three remaining C<=20 tuples after prior signed exclusions. Exact reconstruction and verified outcomes; unknown not excluded.')
Path('rectangle-reordered-endpoints-results.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(json.dumps({k:v for k,v in res.items() if k!='results'}),flush=True)
