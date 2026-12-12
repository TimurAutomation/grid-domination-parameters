"""Exact small-cost type-change interface screen, actual S and local slacks.
Uses no assumed mixed symmetry. All unknown selected bits remain free.
"""
from pathlib import Path
import ast,hashlib,json
from itertools import combinations,product
from functools import lru_cache
root=Path(__file__).resolve().parent
src=root/'2026-12-10-torus-winding-same-type.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='2b6cefe523836f61c3749d4a0dd4e0a63488e7c290af37fe9f659e790f3726dd'
# Reuse exact certificate definitions and conditional term evaluation, NOT prior census.
tree=ast.parse(src.read_text(encoding='utf-8-sig'))
body=[]
for node in tree.body:
    if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='stats' for t in node.targets):break
    body.append(node)
ns={'__file__':str(src)}
exec(compile(ast.Module(body=body,type_ignores=[]),str(src),'exec'),ns)
# inherited donor dictionary ns['ns'], exact star/square functions.
i=next(i for i,node in enumerate(tree.body) if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='SUP' for t in node.targets))
j=next(i for i,node in enumerate(tree.body) if isinstance(node,ast.FunctionDef) and node.name=='slack')
exec(compile(ast.Module(body=tree.body[i:j],type_ignores=[]),str(src),'exec'),ns)
N=ns['N'];D=ns['D'];SUP=ns['SUP'];minimum=ns['minimum']
m=22;allmask=(1<<m)-1
def rot(x,k):return ((x<<k)|(x>>(m-k)))&allmask
def h(x):return (x^rot(x,1)).bit_count()
def norm(rows):
    # even shifts preserve fixed checkerboard; odd shifts handled by other phase.
    return min(tuple(rot(v,k) for v in rows) for k in range(0,m,2))
# Partial rows have 2 or 4 horizontal transitions if total interface cost<=26.
# For p=1 the vertical charge is exactly 22.
# For p=2 both rows have H=2, vertical cost exactly22 implies nested sets.
rows2=set();rows4=set()
for k in (2,4):
    dest=rows2 if k==2 else rows4
    for changes in combinations(range(m),k):
        mask=0;bit=0
        for x in range(m):
            if x in changes:bit^=1
            if bit:mask|=1<<x
        assert h(mask)==k
        dest.update((mask,allmask^mask))
banks={1:{norm((v,)) for v in rows2|rows4},2:{norm((v,w)) for v in rows2 for w in rows2 if w&~v==0}}
print('bank sizes',len(rows2),len(rows4),{p:len(b) for p,b in banks.items()},flush=True)
def screen(rows):
    L=len(rows)
    def S(x,y):
        if y<=0:return True
        if y>L:return False
        return bool(rows[y-1]>>(x%m)&1)
    def pos(x,y):
        return S(x,y) if (x+y)%2==1 else not S(x,y)
    def allowed(x,y):
        return all(pos((x+dx)%m,y+dy) for dx,dy in N)
    # S is known in enough surrounding pure rows (at least 9 in the caller).
    # All term supports and forcing neighborhoods below lie inside those rows.
    zeros={(x,y) for x,y in product(range(m),range(-5,L+6)) if not allowed(x,y)}
    ones=set()
    for x,y in product(range(m),range(-4,L+5)):
        if not pos(x,y):continue
        A={((x+dx)%m,y+dy) for dx,dy in N}-zeros
        if not A:return None
        if len(A)==1:ones.update(A)
    if ones&zeros:return None
    # Positive signal edges X on this interface and guaranteed overlap units.
    # No count from outside the literal rows -1..L+2.
    X=0
    for x,y in product(range(m),range(0,L+2)):
        if y<=L:X+=pos(x,y) and pos(x,y+1)
        if 1<=y<=L:X+=pos(x,y) and pos(x+1,y)
    O=sum(max(0,sum(((x+dx)%m,y+dy) in ones for dx,dy in N)-1) for x,y in product(range(m),range(-1,L+3)))
    C=m+sum(h(v) for v in rows)
    # Terms centered strictly between nearest possible remote-anchor term centers.
    total=0
    for k in (0,1):
        for x in range(m):
            # star center y+.5, square y+1.5, both range -1.5..L+2.5.
            for y in range(-2-k,L+3-k):
                pp=[((x+u)%m,y+v) for u,v in SUP[k]]
                oo=sum(1<<i for i,p in enumerate(pp) if p in ones)
                zz=sum(1<<i for i,p in enumerate(pp) if p in zeros)
                v=minimum(k,oo,zz)
                if v is None:return None
                total+=v
    return C,total,4*O+2*X
out=[];best={};surv=[]
for p,bank in banks.items():
    for rows in sorted(bank):
        # y orientation is fixed full->empty; color swap/reflection preserves
        # feasibility but not assumed certificate invariance. Both x parity phases
        # already represented because normalization uses only even shifts.
        z=screen(rows)
        if z is None:continue
        C,t,c=z
        key=(p,C);old=best.get(key)
        if old is None or t<old[0]:best[key]=(t,c,rows)
        # Entire other interface costs>=24; anchor price720 separately.
        # If this term lower exceeds residual, impossible.
        if t<=40*(72-C-24)-720:
            surv.append(dict(rows=rows,C=C,slack=t,pair_charge=c))
    print('p',p,'best',best,'survivors',len(surv),flush=True)
result=dict(status='PASS',scope='complete low-cost <=26 interface patterns, actual fixed-bit independent local slack screen only',bank_sizes={str(p):len(b) for p,b in banks.items()},minima=[dict(p=p,C=c,slack=v[0],pair_charge=v[1],rows=v[2]) for (p,c),v in sorted(best.items())],survivors=surv)
Path('torus-winding-low-interface.json').write_text(json.dumps(result,indent=2))
print('PASS survivors',len(surv),flush=True)
