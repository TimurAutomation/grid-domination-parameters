"""Complete same-type component reduction for actual Delta=1 a=11 winding residual.
Finite local relaxation: no original infeasibility asserted for surviving cases.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
from collections import Counter
import ast, hashlib, json
root=Path(__file__).resolve().parent
src=root/'2026-12-10-torus-reflected-slack-check.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='2ba1e4d7679e79c67e0bf4df08309954108b6ad1c2bc9352cbf07a9c93d258a8'
tree=ast.parse(src.read_text(encoding='utf-8-sig'))
# Load only the frozen coefficient definitions; stop before old full symmetry sweep.
body=[]
for node in tree.body:
    if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='sym' for t in node.targets):break
    body.append(node)
ns={'__file__':str(src)}
exec(compile(ast.Module(body=body,type_ignores=[]),str(src),'exec'),ns)
N=((1,0),(-1,0),(0,1),(0,-1))
D=((2,0),(-2,0),(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1))
def nb(v,ds=N):return {(v[0]+x,v[1]+y) for x,y in ds}
def uni(B,ds=N):return set().union(*(nb(v,ds) for v in B))
def canon(B,H):
    choices=[]
    for sw,s,t in product((False,True),(-1,1),(-1,1)):
        def tr(v):
            x,y=v;return (s*(y if sw else x),t*(x if sw else y))
        X={tr(v) for v in B};Y={tr(v) for v in H};u=min(x for x,y in X);v=min(y for x,y in X)
        choices.append((tuple(sorted((x-u,y-v) for x,y in X)),tuple(sorted((x-u,y-v) for x,y in Y))))
    return min(choices)
def connected(S):
    todo=[next(iter(S))];seen=set(todo)
    while todo:
        for v in nb(todo.pop())&S-seen:seen.add(v);todo.append(v)
    return seen==S
stats=Counter();classes={}
for w in range(3,7):
    l=12-w
    for phase in range(2):
        I=[(x,y) for x in range(1,w-1) for y in range(1,l-1) if (x+y)%2==phase]
        V=set(product(range(w),range(l)))
        for mask in range(1,1<<len(I)):
            B={v for i,v in enumerate(I) if mask>>i&1};A=uni(B)
            U=(B|{z for z in uni(B,D) if len(nb(z,D)&B)>=2})&V
            S=A|U;c=sum(len(nb(v)-S) for v in S)
            stats['B_words']+=1
            if c>24:continue
            stats['cut24_relaxed_B']+=1
            P={a:nb(a)&U for a in A}
            options={z:[frozenset(X) for X in P.values() if z in X] for z in U}
            @lru_cache(None)
            def cov(H):
                if not H:return 0
                z=min(H,key=lambda z:(len(options[z]),z))
                return 1+min(cov(H-X) for X in options[z])
            if cov(frozenset(U))<=len(B):
                stats['all_H_convertible_B']+=1;continue
            stats['exceptional_B']+=1
            for bits in range(1<<len(U)):
                H={z for i,z in enumerate(sorted(U)) if bits>>i&1};S=A|H
                c=sum(len(nb(v)-S) for v in S)
                if c>24 or not connected(S|B) or cov(frozenset(H))<=len(B):continue
                stats['unconvertible_H_words']+=1
                F=uni(H)
                if any(not (nb(z)-F) for z in uni(A)-H) or any(len(nb(p,D)-F)<2 for p in F-A):
                    stats['literal_receiver_rejected']+=1;continue
                stats['local_surviving_words']+=1
                classes[canon(B,H)]=c
print('census',dict(stats),'canonical',len(classes),flush=True)
# Each actual star/4x4 square contributes a nonnegative slack. Sum individual
# conditional minima for DISTINCT translated terms, retaining only tractable windows.
# Any unknown bits are free, so this is a certified necessary lower, not a feasibility claim.
SUP={0:sorted(ns['star_support']),1:sorted(ns['square_support'])}
idx={k:{v:i for i,v in enumerate(P)} for k,P in SUP.items()}
central=[(0,0),(1,0),(0,1),(1,1)]
stars=[]
for v in central:
    stars.append(tuple(sum(1<<idx[0][p] for p in X) for X in ({v},nb(v),nb(v,D))))
squarecentral=[(1,1),(1,2),(2,1),(2,2)]
snear=[sum(1<<idx[1][p] for p in nb(v)) for v in squarecentral]
@lru_cache(None)
def val(k,m):
    if k==0 and any(not(m&s or m&n or (m&d).bit_count()>=2) for s,n,d in stars):return None
    f=lambda x,y:bool(m>>idx[k][(x,y)]&1)
    if k==0:return ns['star'](f)
    pos=[bool(m&n) for n in snear]
    return ns['sq'](f)-20*sum(pos[i]==pos[j] for i,j in [(0,1),(0,2),(1,3),(2,3)])
@lru_cache(None)
def minimum(k,ones,zeros):
    free=((1<<len(SUP[k]))-1)&~(ones|zeros)
    if free.bit_count()>12:return 0
    best=None;s=free
    while True:
        v=val(k,ones|s)
        if v is not None:
            assert v>=0,(k,ones,zeros,v)
            best=v if best is None else min(best,v)
            if best==0:return 0
        if not s:break
        s=(s-1)&free
    return best
def slack(B,H):
    # All selected B adjacent to NB or at distance <=2 from H would belong
    # to this same component. All A neighbors of H must be absent.
    A=uni(B);F=uni(H);Z=(uni(A)|uni(F))-B|F
    assert not B&Z
    lo=min(x for x,y in B|Z)-4;hi=max(x for x,y in B|Z)+4
    bo=min(y for x,y in B|Z)-4;to=max(y for x,y in B|Z)+4
    # only translations whose terms constrain fixed bits; use torus residues,
    # no duplicated translated term even if conservative anchor rectangle wraps.
    seen=set();total=0
    for k in (0,1):
        for x,y in product(range(lo,hi+1),range(bo,to+1)):
            key=(k,x%22,y%56)
            if key in seen:continue
            seen.add(key)
            pp=[((x+u)%22,(y+v)%56) for u,v in SUP[k]]
            BB={(x%22,y%56) for x,y in B};ZZ={(x%22,y%56) for x,y in Z}
            ones=sum(1<<i for i,p in enumerate(pp) if p in BB)
            zeros=sum(1<<i for i,p in enumerate(pp) if p in ZZ)
            if not (ones|zeros):continue
            v=minimum(k,ones,zeros)
            if v is None:return None
            total+=v
    return total
records=[]
for (B,H),c in sorted(classes.items()):
    # All actual dihedral placements, not a symmetry assumption on mixed slacks.
    vals=[]
    for sw,s,t in product((False,True),(-1,1),(-1,1)):
        def tr(v):
            x,y=v;return (s*(y if sw else x),t*(x if sw else y))
        vals.append(slack({tr(v) for v in B},{tr(v) for v in H}))
    finite=[v for v in vals if v is not None];low=min(finite) if finite else None
    records.append(dict(B=B,H=H,cut=c,conditional_slack=vals,lower=low,rejected=(low is None or low>40*(72-(48+c)))))
    print('shape',len(records),'k',len(B),'h',len(H),'cut',c,'min',low,'reject',records[-1]['rejected'],flush=True)
out=dict(status='PASS',scope='all same-type components cut<=24; exact conditional lower with actual torus residues; surviving patterns not witnesses',stats=dict(stats),classes=records,survivors=sum(not r['rejected'] for r in records))
Path('torus-winding-same-type.json').write_text(json.dumps(out,indent=2))
print(json.dumps(out),flush=True)
