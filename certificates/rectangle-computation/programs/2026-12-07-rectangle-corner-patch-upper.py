"""exact feasible corner-patch upper constructions for all residue classes.
MILP only proposes witnesses; no numerical lower/optimality claim.
Pinned prior explicit bulk/side construction, period-five extension."""
import ast,hashlib,json,time
from pathlib import Path
from itertools import product
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
p=Path('programs/2026-12-07-rectangle-residue-upper.py')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='5f39bdd50173b85a8b1d855e37f36afe678ff5167c43561874b7e5f6911de11d'
src=ast.parse(p.read_text(encoding='utf-8'))
# Reuse original functions only; don't rerun previous batch.
exec(compile(ast.Module(body=[x for x in src.body if isinstance(x,ast.FunctionDef)],type_ignores=[]),str(p),'exec'),globals())
def oriented(a,corner):
    return a[::(-1 if corner&2 else 1),::(-1 if corner&1 else 1)]
def cross2(a):
    s=a.copy();s[:-1]+=a[1:];s[1:]+=a[:-1];s[:,:-1]+=a[:,1:];s[:,1:]+=a[:,:-1];return s
cache={}; counts={'solves':0,'hits':0,'better':0,'unknown_or_no_witness':0}
def patch(f,k):
    # All affected actual receivers, including two outside faces.
    cells=list(product(range(k),repeat=2))
    rec=cells+[(k,j) for j in range(k)]+[(i,k) for i in range(k)]
    A=np.array([[int(abs(i-u)+abs(j-v)<=1) for u,v in cells] for i,j in rec],dtype=np.int32)
    old=f[:k,:k].reshape(-1).copy()
    total=cross2(f)
    rhs=np.array([2-int(total[i,j]) for i,j in rec])+A@old
    key=(k,tuple(int(x) for x in rhs),int(old.sum()))
    if key in cache:
        counts['hits']+=1
        z=cache[key]
        return old.reshape(k,k) if z is None else z.copy()
    counts['solves']+=1
    # Candidate generation only. Add exact strict improvement constraint.
    rr=milp(np.ones(k*k),integrality=np.ones(k*k),bounds=Bounds(np.zeros(k*k),2*np.ones(k*k)),constraints=[LinearConstraint(A,rhs,np.inf),LinearConstraint(np.ones((1,k*k)), -np.inf,int(old.sum())-1)],options={'time_limit':0.65,'presolve':True})
    z=None
    if rr.x is not None:
        x=np.rint(rr.x).astype(np.int32)
        if np.max(np.abs(rr.x-x))<1e-6 and np.min(x)>=0 and np.max(x)<=2 and np.all(A@x>=rhs) and x.sum()<old.sum():
            z=x.reshape(k,k);counts['better']+=1
    if z is None:counts['unknown_or_no_witness']+=1
    cache[key]=None if z is None else z.copy()
    return old.reshape(k,k) if z is None else z
def base(m,n,phi,transpose):
    a,_=witness(n,m,2,phi) if transpose else witness(m,n,2,phi)
    return a.T.copy() if transpose else a.copy()
def changed(f,k):
    z=f.copy(); patches=[]
    for c in range(4):
        old=oriented(f,c)
        x=patch(old,k)
        oriented(z,c)[:k,:k]=x
        patches.append(x.tolist())
    assert np.min(cross2(z))>=2 and np.min(z)>=0 and np.max(z)<=2
    return z,patches
# Separate certificate of extension on every residue and both orientations.
# Donor interior side repair is one per five positions; corner patches <=8,
# min>=19 makes all four affected receiver sets disjoint.
def extended(m,n,record):
    f=base(m,n,record['phase'],record['transpose'])
    k=record['k']
    for c,a in enumerate(record['patches']):
        oriented(f,c)[:k,:k]=np.array(a,dtype=np.int32)
    return f
records=[]; arrays={}; checks=0
for m in range(19,24):
    for n in range(19,24):
        best=None
        for tr,phi in product((False,True),range(5)):
            f=base(m,n,phi,tr)
            for k in (5,8):
                z,ps=changed(f,k)
                w=int(z.sum())
                if best is None or w<best['weight']:
                    best=dict(m=m,n=n,phase=phi,transpose=tr,k=k,weight=w,patches=ps,base_weight=int(f.sum()))
        X=2*m*n+2*m+2*n
        best['offset']=5*best['weight']-X
        best['old_formula_upper']=(X+6)//5
        assert best['weight']<=best['old_formula_upper']
        assert best['weight']>=-((32-X)//5) # current certified lower
        # Independent literal adjacency at base and extended sizes. All checks
        # are diagnostics for the analytic local-patch/period extension, not its proof.
        for a,b in [(m,n),(m+5,n),(m,n+5),(m+5,n+5),(m+10,n+15)]:
            f=extended(a,b,best)
            literal_check(f,2)
            assert 5*int(f.sum())-(2*a*b+2*a+2*b)==best['offset']
            checks+=1
        records.append(best)
        arrays[f'm{m}n{n}']=extended(m,n,best).astype(np.uint8)
        print(json.dumps({k:v for k,v in best.items() if k!='patches'}),flush=True)
offsets=[[next(r['offset'] for r in records if r['m']%5==i and r['n']%5==j) for j in range(5)] for i in range(5)]
gaps=[r['weight']-(-((32-(2*r['m']*r['n']+2*r['m']+2*r['n']))//5)) for r in records]
assert max(gaps)<=7
res=dict(status='PASS',records=records,offsets=offsets,counts=counts,literal_extension_checks=checks,uniform_gap=max(gaps),minimum_gap=min(gaps),strict_improved_residue_classes=sum(r['weight']<r['old_formula_upper'] for r in records),boundary='Feasible witnesses only. Universal period-five extension proof separate, no MILP optimum claim.')
np.savez_compressed('rectangle-corner-patch-witnesses.npz',**arrays)
with np.load('rectangle-corner-patch-witnesses.npz',allow_pickle=False) as z:
    assert all(np.array_equal(z[k],v) for k,v in arrays.items())
res['archive_sha256']=hashlib.sha256(Path('rectangle-corner-patch-witnesses.npz').read_bytes()).hexdigest()
Path('rectangle-corner-patch-results.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(json.dumps({k:v for k,v in res.items() if k!='records'}),flush=True)
