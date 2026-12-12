"""Exact width14 Delta=1/2 type-change screen, no assumption of long pure collars.
Frozen actual local slacks; known S rows only, all other bits unconstrained.
"""
from pathlib import Path
import ast,hashlib,json
from itertools import combinations
root=Path(__file__).resolve().parent
src=root/'2026-12-10-torus-winding-same-type.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='2b6cefe523836f61c3749d4a0dd4e0a63488e7c290af37fe9f659e790f3726dd'
tree=ast.parse(src.read_text(encoding='utf-8-sig'))
body=[]
for node in tree.body:
    if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='stats' for t in node.targets):break
    body.append(node)
ns={'__file__':str(src)}
exec(compile(ast.Module(body=body,type_ignores=[]),str(src),'exec'),ns)
i=next(i for i,node in enumerate(tree.body) if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='SUP' for t in node.targets))
j=next(i for i,node in enumerate(tree.body) if isinstance(node,ast.FunctionDef) and node.name=='slack')
exec(compile(ast.Module(body=tree.body[i:j],type_ignores=[]),str(src),'exec'),ns)
N=ns['N'];SUP=ns['SUP'];minimum=ns['minimum']
m=14;M=(1<<m)-1;A=sum(1<<x for x in range(m) if x%2)
def rot(v,d):return ((v<<d)|(v>>(m-d)))&M
def norm(R):return min(tuple(rot(v,d) for v in R) for d in range(0,m,2))
I={rot((1<<l)-1,x) for l in range(1,m) for x in range(m)}
J=set()
for x,y,z,w in combinations(range(m),4):
    b=((1<<(y-x))-1)<<x|((1<<(w-z))-1)<<z
    J.update((b,M^b))
banks={16:{norm((v,)) for v in I},18:{norm((v,)) for v in J}|{norm((v,w)) for v in I for w in I if w&~v==0}}
assert [len(banks[c]) for c in (16,18)]==[26,1196]
def screen(R,left,right):
    L=len(R);lo=1-left;hi=L+right
    S=lambda y:M if y<=0 else 0 if y>L else R[y-1]
    P=lambda y:S(y)^(A if y%2 else M^A)
    def nbr(v):
        x,y=v;return {((x+dx)%m,y+dy) for dx,dy in N}
    known={(x,y) for x in range(m) for y in range(lo,hi+1)}
    positive={v for v in known if P(v[1])>>v[0]&1}
    zeros=set().union(*(nbr(v) for v in known-positive))
    ones=set()
    for v in positive:
        cand=nbr(v)-zeros
        if not cand:return None
        if len(cand)==1:ones.update(cand)
    assert not zeros&ones
    total=0
    # Every physical translated factor meeting any fixed bit is included once.
    # All y origins here span <22, so they inject for every n>=22.
    for k in (0,1):
        for x in range(m):
            for y in range(lo-5,hi+6):
                pp=[((x+u)%m,y+v) for u,v in SUP[k]]
                oo=sum(1<<i for i,p in enumerate(pp) if p in ones)
                zz=sum(1<<i for i,p in enumerate(pp) if p in zeros)
                if not (oo|zz):continue
                v=minimum(k,oo,zz)
                if v is None:return None
                total+=v
    return total
out=[]
for c,bank in banks.items():
    for left,right in ((1,1),(1,4),(4,1),(2,2)):
        if left+right+max(map(len,bank))+10>=22:raise AssertionError
        best=None;surv=[];bad=0;limit=1440-40*(c+16)
        for R in sorted(bank):
            v=screen(R,left,right)
            if v is None:bad+=1;continue
            if best is None or v<best:best=v
            if v<=limit:surv.append(dict(rows=R,slack=v))
        row=dict(c=c,left=left,right=right,words=len(bank),mandatory_rejected=bad,min_slack=best,limit=limit,surviving=surv)
        out.append(row);print({k:v if k!='surviving' else len(v) for k,v in row.items()},flush=True)
        if not surv:break
Path('torus-small-first-winding.json').write_text(json.dumps(dict(status='PASS',scope='complete cheaper type-change interface screen with only specified actual pure collars',rows=out),indent=2))
