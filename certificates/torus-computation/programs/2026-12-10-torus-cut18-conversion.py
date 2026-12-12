"""Exact local conversion census for actual cut <=18 and at most three B centers."""
from itertools import product,combinations
from functools import lru_cache
import json
N=((1,0),(-1,0),(0,1),(0,-1));D=((2,0),(-2,0),(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1))
def nb(v,ds=N):return {(v[0]+x,v[1]+y) for x,y in ds}
def uni(B,ds=N):return set().union(*(nb(v,ds) for v in B))
def canon(B):
    out=[]
    for sw,s,t in product((False,True),(-1,1),(-1,1)):
        z=[(s*(y if sw else x),t*(x if sw else y)) for x,y in B]
        u=min(x for x,y in z);v=min(y for x,y in z)
        out.append(tuple(sorted((x-u,y-v) for x,y in z)))
    return min(out)
shapes={((0,0),)};reports=[];total=0
for k in (1,2,3):
    if k>1:
        sh=set()
        for B in shapes:
            for x,y in B:
                for dx,dy in product(range(-4,5),repeat=2):
                    v=(x+dx,y+dy)
                    if 0<abs(dx)+abs(dy)<=4 and (dx+dy)%2==0 and v not in B:sh.add(canon(B+(v,)))
        shapes=sh
    cases=0;allsubsets=0;details=[]
    for C in sorted(shapes):
        B=set(C);U=B|{z for z in uni(B,D) if len(nb(z,D)&B)>=2}
        A=sorted(uni(U));P=[(a,frozenset(nb(a)&U)) for a in A]
        @lru_cache(None)
        def cover(H):
            if not H:return ()
            z=min(H)
            return min(((a,)+cover(H-X) for a,X in P if z in X),key=lambda t:(len(t),t))
        for h in range(len(U)+1):
            for X in combinations(sorted(U),h):
                allsubsets+=1;H=set(X);S=H|uni(B);c=sum(len(nb(v)-S) for v in S)
                if c>18:continue
                a=cover(frozenset(H));assert len(a)<=k
                assert H<=uni(a)
                cases+=1
                details.append(dict(B=C,H=X,cut=c,added=a))
    reports.append(dict(k=k,shapes=len(shapes),allsubsets=allsubsets,cut18_cases=cases,details=details));total+=cases
assert [r['shapes'] for r in reports]==[1,5,31]
assert [r['cut18_cases'] for r in reports]==[2,19,16]
print(json.dumps(dict(status='PASS',local_cases=total,reports=[{k:v for k,v in r.items() if k!='details'} for r in reports],scope='every actual cut<=18 component with k<=3 has a local same-or-lower mass conversion; no global endpoint claim'),indent=2))
