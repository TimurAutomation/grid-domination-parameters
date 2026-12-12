"""Complete cap35 original wide proof; independently replay literal bank, triangles and weighted joins."""
from pathlib import Path
import hashlib,json,numpy as np,struct
from itertools import product
from collections import Counter
from functools import lru_cache
def pin(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h;return p
prevsource=pin('programs/2026-12-08-rectangle-perimeter-budget2-proof.py','2d6a900fa3f63bce990f05012e27367f38f6f138ea2b95656d4eb9e87fac9d52')
PVER=prevsource.read_text(encoding='utf-8')
src=pin('programs/2026-12-08-rectangle-joint-corner-cap35.py','ddff3cd125c12e0929d59acf034f952935805b227f49f4e86a12dc19ea788f7c')
# Track actual minimizing representative during exact grouping.
code=src.read_text(encoding='utf-8')
code=code.replace('groups={};prune=Counter();seen=set()','groups={};reps={};prune=Counter();seen=set()')
code=code.replace('groups[k]=min(base,old)','if base<old:reps[k]=(base,f)\n groups[k]=min(base,old)')
exec(compile(code,str(src),'exec'),globals())
assert len(groups)==len(reps)==32192 and len(C)==225069
assert Counter(C.values())=={30:6,31:174,32:1562,33:9194,34:44869,35:169264}
assert {k:v[0] for k,v in reps.items()}==groups
ref=C.copy()
# Independent uncompressed literal ghost costs on every minimizing patch.
part=PVER[PVER.index('ind={};literal_checks=0'):PVER.index("src=pin('programs/2026-12-08-rectangle-triangle-cap33.py'")]
part=part.replace('<=33','<=35').replace('del reps,groups,bank0,ref,ind','del reps,groups,ref,ind')
exec(compile(part,'independent-cap35-literal-bank','exec'),globals())
src=pin('programs/2026-12-08-rectangle-triangle-cap35.py','472268bf600dd4fdf7ebb76922656db6edd533fbe1ad94f81743669731bb8938')
exec(compile(src.read_text(encoding='utf-8'),str(src),'exec'),globals())
assert len(C)==225069 and len(banks[4])==5016
triangle=result.copy()
part=PVER[PVER.index('# Independent sparse mask enumeration borrowed'):PVER.index('# The prior exact cap32 frontier')]
part=part.replace('maxsize=12000','maxsize=40000').replace('cost+c>3','cost+c>5').replace('3-c-cost','5-c-cost').replace('v0>3','v0>5').replace('nfront.get(key,4)','nfront.get(key,6)')
exec(compile(part,'independent-cap35-triangle-masks','exec'),globals())
prev=json.loads(pin('evidence/rectangle-perimeter-budget2-proof-r2-20261208/inputs/rectangle-triangle-cap33.json','88feb3f93ea69cc043a91d2071418f5b78bba7c5273b08d83c489889d6749a47').read_bytes())
assert json.loads(json.dumps([r for r in banks[4] if r['c']<=3]))==prev['banks']['4']
import subprocess,zlib
K=19683
P=sorted(set((r['a'],r['b']) for r in banks[4]))
E=sorted(set(x for p in P for x in p))
assert len(P)==4950 and len(E)==1164
Path('rectangle-perimeter-budget46-ends.bin').write_bytes(np.array(E,dtype='<u4').tobytes())
raw=pin('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib','bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677').read_bytes()
Path('rectangle-perimeter-budget46-D.bin').write_bytes(zlib.decompress(raw))
for kind,name,h in [('reverse','dist','7c92a56cd3138c4ab79265cb5931c20decfe269eb378e1e60de38f602741514a'),('forward','forward','f122248c965de26266ca94f97da93dbe32c19a36c573a3c2cb02487548ae355d')]:
 p=pin('programs/2026-12-08-rectangle-perimeter-budget-'+name+'.rs',h)
 exe=str(Path('rectangle-perimeter-budget46-'+kind+'.exe').resolve())
 subprocess.run(['rustc','--edition=2021','-O',str(p),'-o',exe],check=True)
 subprocess.run([exe,'rectangle-perimeter-budget46-D.bin','rectangle-perimeter-budget46-ends.bin','rectangle-perimeter-budget46-'+kind+'.bin','2'],check=True)
src=pin('programs/2026-12-08-rectangle-perimeter-budget46-grouped.py','69c804dcc8efeed40c7ffad259e0c3b56fb78dd211c45afdbe3b4760feca6af5')
exec(compile(src.read_text(encoding='utf-8'),str(src),'exec'),globals())
perimeter=result.copy()
assert len(closed)==8 and all(x['excluded'] for x in rows)
# Independent cost-level propagation, not minimum-at endpoint grouping.
def direct_route(start,first,second,pa,pb):
 d=first[start,pa]+q
 out=np.full(len(E),100,dtype=np.int16)
 for level in sorted(set(map(int,d))):
  keys=np.unique(pb[d==level])
  val=second[keys].min(axis=0)+level
  np.minimum(out,val,out=out)
 return out[pb]
for rec in rows:
 m,n=rec['m'],rec['n'];H=M[:,:,(n-26)%5];V=M[:,:,(m-26)%5]
 RR={a:direct_route(a,H,V,p0,p1) for a in np.unique(p0[cheap])}
 SS={a:direct_route(a,V,H,p1,p0) for a in np.unique(p1[cheap])}
 low=min(int((q[i]+q+RR[p0[i]]+SS[p1[i]]).min()) for i in cheap)
 k=np.flatnonzero(q<=rec['budget']-4)
 high=4+int((q[k]+(H[np.ix_(p0[k],p0[k])]+q[k][None,:]).min(axis=1)+(V[np.ix_(p1[k],p1[k])]+q[k][None,:]).min(axis=1)).min())
 assert (low,high)==(rec['low_branch_lower'],rec['high_branch_lower'])
print('INDEPENDENT FULL GROUPED MINIMA',[(x['m'],x['n'],x['low_branch_lower'],x['high_branch_lower']) for x in rows],flush=True)
part=PVER[PVER.index('prior=json.loads'):PVER.index('oldB0=json.loads')]
part=part.replace('if m>=26 and (m%5==4 or n%5==4 or tuple(sorted((m%5,n%5))) in closed):','if m>=26:').replace('assert m%5!=n%5','assert not (m%5==n%5==4)').replace('if m>=26 and (m%5==4 or r==4 or tuple(sorted((m%5,r))) in closed):continue','if m>=26:continue')
exec(compile(part,'independent-wide-count','exec'),globals())
oldB0=json.loads(pin('evidence/rectangle-equality-perimeter-proof-20261208/inputs/rectangle-equality-perimeter-proof.json','7dd9f77f1fa3a13074ffaf8eb057353fec87218de1a13e68986c5b20c6a5c7dc').read_bytes())
oldB2=json.loads(pin('evidence/rectangle-perimeter-budget2-proof-r2-20261208/inputs/rectangle-perimeter-budget2-proof.json','3b79afcd1b7284b4959560e65f39fb2ee562b96a404f41bc8f281cc6d1c5ac52').read_bytes())
oldset=set(map(tuple,oldB0['exact_removed']))|set(map(tuple,oldB2['exact_removed']));newset=set(removed)
assert oldset<=newset
newly=newset-oldset
assert len(newly)+int(new.sum())==3572
result=dict(status='PASS',scope='All m,n>=26 exact U by complete B4/B6 and previous exact residue proofs; thin min18..25 remain',initial_joint_keys=225069,independent_literal_bank_checks=bank_checks,independent_triangle_rows=ind_rows,independent_edge_controls=edge_checks,independent_receiver_checks=receiver_checks,full_t4_state_equality=True,perimeter=perimeter,old_kernel=3572,new_kernel=int(new.sum()),newly_exact=len(newly),newly_reducible=0,counts=new.tolist(),exact_removed=sorted(newly),independent_arithmetic_count=True)
Path('rectangle-perimeter-wide-proof.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print({k:v for k,v in result.items() if k not in ('perimeter','exact_removed','counts')},flush=True)
