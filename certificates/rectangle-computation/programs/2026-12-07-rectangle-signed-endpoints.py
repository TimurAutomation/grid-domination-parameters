"""exact signed endpoint threshold batch, no monolithic objective.
E(A,B)=D(B,A)-D(A,B). Exact sparse predicate MDD, complete reconstruction.
Cases necessary for C<=20,21,22; preserve checked UNSAT/SAT/UNKNOWN."""
from pathlib import Path
from bisect import bisect_left
from itertools import product
import ast,sys,json,hashlib,struct,zlib,time
sys.path.insert(0,str(Path.cwd()))
from lib.sat_certificate import solve_checked
def pin(p,s):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==s;return p
prior=pin('programs/2026-12-07-rectangle-integer-corner.py','cf61d026921eee0a68c9d12c2ff96ddf5647e654319dfe896c9962fcb363a903')
P=pin('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib','bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677')
Y=json.loads(pin('evidence/rectangle-corner-waste-20261207/inputs/rectangle-corner-waste-certificate.json','5c18e513bd030d12bb5c3d8ab067fb50b294c5c828949d1f88a9644bd521b32e').read_text())['dual_numerators']
D=dict(struct.iter_unpack('<QB',zlib.decompress(P.read_bytes())))
h=9; K=3**h; R=list(product(range(h),repeat=2)); X=R+[(h,j) for j in range(h)]+[(i,h) for i in range(h)]
hood=lambda x:[u for u in X if abs(u[0]-x[0])+abs(u[1]-x[1])<=1]
tree=ast.parse(prior.read_text(encoding='utf-8'))
exec(compile(ast.Module(body=[x for x in tree.body if (isinstance(x,ast.ClassDef) and x.name=='CNF') or (isinstance(x,ast.FunctionDef) and x.name=='encoding')],type_ignores=[]),str(prior),'exec'),globals())
rev=lambda k:(k%K)*K+k//K
E={k:D.get(rev(k),0)-D.get(k,0) for k in set(D)|{rev(k) for k in D}}
E={k:v for k,v in E.items() if v}
assert all(E.get(rev(k),0)==-v for k,v in E.items())
powers=[3**i for i in range(19)]
def predicate(t):
 default=int(0>=t)
 keys=sorted(k for k,v in E.items() if int(v>=t)!=default)
 nodes={};intern={}
 def make(lo,hi,level,base):
  if lo==hi:return default
  if level==18:
   assert hi==lo+1 and keys[lo]==base;return 1-default
  step=powers[17-level];a=bisect_left(keys,base+step,lo,hi);b=bisect_left(keys,base+2*step,a,hi)
  ch=(make(lo,a,level+1,base),make(a,b,level+1,base+step),make(b,hi,level+1,base+2*step))
  if ch[0]==ch[1]==ch[2]:return ch[0]
  key=(level,*ch)
  if key not in intern:intern[key]=len(nodes)+2;nodes[intern[key]]=key
  return intern[key]
 root=make(0,len(keys),0,0)
 # Independent expansion of every exceptional leaf, including skipped trits.
 found=[]
 def walk(u,level,base):
  if u<2:
   if u!=default:found.extend(range(base,base+powers[18-level]))
   return
  l,*ch=nodes[u];assert l>=level
  for pref in range(powers[l-level]):
   b=base+pref*powers[18-l]
   for j,c in enumerate(ch):walk(c,l+1,b+j*powers[17-l])
 walk(root,0,0);assert found==keys
 return root,nodes,len(keys)
preds={t:predicate(t) for t in range(-2,5)}
print(json.dumps({'predicates':{k:[len(v[1]),v[2]] for k,v in preds.items()},'signed_nonzero':len(E)}),flush=True)
def require(c,profile,k):
 if k<=-4:return
 root,nodes,_=preds[k];memo={}
 def clause(*xs):
  if any(x is True for x in xs):return
  c.add(*(x for x in xs if x is not False))
 def ge(t):
  if t<2:return bool(t)
  if t in memo:return memo[t]
  l,*ch=nodes[t];cs=[ge(u) for u in ch]
  if all(type(u)==type(cs[0]) and u==cs[0] for u in cs):
   memo[t]=cs[0];return cs[0]
  a,b=profile[l];z=c.new()
  for guard,u in zip(((a,),(-a,b),(-b,)),cs):clause(*guard,-z,u)
  memo[t]=z;return z
 clause(ge(root))
def ev(f):
 assert all(sum(f[y] for y in hood(x))>=2 for x in R)
 w=sum(sum(f[y] for y in hood(x))-2+(int(x[0]==0)+int(x[1]==0))*f[x] for x in R)
 def code(a):
  z=0
  for x in a:z=3*z+x
  return z
 es=[]
 for A,B in [([f[i,8] for i in range(h)],[f[i,9] for i in range(h)]),([f[8,i] for i in range(h)],[f[9,i] for i in range(h)])]:
  es.append(E.get(code(A)*K+code(B),0))
 return w,2*w-sum(es),es
# For C<=21, W12 requires E sum>=3; W13 >=5; W14 >=7.
# Test all maximal adverse rectangles modulo corner transpose.
tests=[(12,4,-1),(12,3,0),(12,2,1),(13,4,1),(13,3,2),(14,4,3)]
results=[]
for w,t1,t2 in tests:
 c,v=encoding(w)
 A=[v[i,8] for i in range(h)]+[v[i,9] for i in range(h)]
 B=[v[8,i] for i in range(h)]+[v[9,i] for i in range(h)]
 require(c,A,t1);require(c,B,t2)
 tag=f'w{w}-e{t1}-{t2}'
 out=solve_checked(Path.cwd(),Path(tag),clauses=c.rows,nvars=c.n,scope=f'Exact 9x9 corner W<={w}, signed endpoint E1>={t1}, E2>={t2}',conflicts=160000,timeout=10)
 rec={'case':[w,t1,t2],'state':out['state'],'nvars':c.n,'clauses':len(c.rows),'solver':out['solver']}
 if out['state']=='ENCODED_SAT_VERIFIED':
  model=set(x for x in out['model'] if x>0);f={x:sum(a in model for a in v[x]) for x in X}
  ww,z,es=ev(f);assert ww<=w and es[0]>=t1 and es[1]>=t2
  rec.update(waste=ww,objective=z,endpoints=es,witness=[[i,j,f[i,j]] for i,j in X])
 results.append(rec);print(json.dumps({k:v for k,v in rec.items() if k!='witness'}),flush=True)
 del c
# Exhaustive proof coverage of W in 12..14 and E1,E2 in [-4,4].
unsat=[r['case'] for r in results if r['state']=='ENCODED_UNSAT_VERIFIED']
# Previously proven C>=20 (and W>=12) supplies baseline.
covered=[]
for cap in (20,21):
 missing=[(w,a,b) for w in range(12,15) for a in range(-4,5) for b in range(-4,a+1) if 20<=2*w-a-b<=cap and not any(w<=u and a>=x and b>=y for u,x,y in unsat)]
 covered.append({'cap':cap,'unexcluded_tuples':missing})
lb=max([20]+[z['cap']+1 for z in covered if not z['unexcluded_tuples']])
res=dict(status='PASS',certified_coupled_lower=lb,results=results,coverage=covered,global_waste_lower=f'2(m+n)-{72-2*lb}',predicate_sizes={k:[len(v[1]),v[2]] for k,v in preds.items()},boundary='Exact signed threshold predicates, actual witnesses; UNKNOWN not exclusion. W>=15 automatically C>=22.')
Path('rectangle-signed-endpoints-results.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(json.dumps({k:v for k,v in res.items() if k!='results'}),flush=True)
