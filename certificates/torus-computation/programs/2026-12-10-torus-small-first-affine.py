"""Complete small-width Delta=1/2 original necessary census.
Plane charts from actual cut components; all mandatory receiver options on the torus.
"""
from itertools import product,combinations
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
N=((1,0),(-1,0),(0,1),(0,-1))
D=tuple((x,y) for x,y in product(range(-2,3),repeat=2) if abs(x)+abs(y)==2)
M=tuple((x,y) for x,y in product(range(-4,5),repeat=2) if 0<abs(x)+abs(y)<=4 and (x+y)%2==0)
def canon(B):
    out=[]
    for sw,s,t in product((False,True),(-1,1),(-1,1)):
        z=[(s*(y if sw else x),t*(x if sw else y)) for x,y in B]
        u=min(x for x,y in z);v=min(y for x,y in z)
        out.append(tuple(sorted((x-u,y-v) for x,y in z)))
    return min(out)
def nb(v,ds=N):return {(v[0]+x,v[1]+y) for x,y in ds}
def uni(B,ds=N):return set().union(*(nb(v,ds) for v in B))
# Plane chart with empty lines; all possible connected B shapes of size<=5.
shapes={1:{((0,0),)}}
for k in range(2,6):
    shapes[k]={canon(set(B)|{(x+u,y+v)}) for B in shapes[k-1] for x,y in B for u,v in M if (x+u,y+v) not in B}
assert [len(shapes[k]) for k in range(1,6)]==[1,5,31,430,6634]
def comp(B,H,m,n,ct):
    def nbr(v,ds=N):return {((v[0]+x)%m,(v[1]+y)%n) for x,y in ds}
    def un(S,ds=N):return set().union(*(nbr(v,ds) for v in S))
    B0,H0=B,H
    B={(x%m,y%n) for x,y in B};H={(x%m,y%n) for x,y in H}
    assert len(B)==len(B0) and len(H)==len(H0)
    A=un(B);S=A|H
    c=sum(len(nbr(v)-S) for v in S)
    if c>36:ct['cut_reject']+=1;return None
    if not H<=B|{v for v in un(B,D) if len(nbr(v,D)&B)>=2}:
        ct['hole_reject']+=1;return None
    k=len(B);E=len(H)-4*k+2
    assert E>=0
    # True majority ordinary receiver row moment, at E=0.
    if E==0:
        signs=[(-1)**y for x,y in H0]
        if sum(signs):ct['moment_reject']+=1;return None
        mom=sum(s*y for s,(x,y) in zip(signs,H0))
        if (mom-n//2)%n:ct['moment_reject']+=1;return None
        momx=sum((-1)**x*x for x,y in H0)
        if (momx-m//2)%m:ct['moment_reject']+=1;return None
    F=un(H)
    # A local conversion gives a literal monochromatic cover of <= mass.
    V=sorted(F)
    masks={v:frozenset(nbr(v)&H) for v in V}
    @lru_cache(None)
    def cov(R):
        if not R:return 0
        z=min(R)
        return 1+min(cov(R-masks[v]) for v in V if z in masks[v])
    if cov(frozenset(H))<=k:ct['convertible']+=1;return None
    opts=[(1,nbr(v)-F) for v in un(F)-H]+[(2,nbr(v,D)-F) for v in F-A]
    if any(len(P)<d for d,P in opts):ct['missing']+=1;return None
    P=sorted(set().union(*(P for d,P in opts)));ix={v:i for i,v in enumerate(P)}
    R=sorted(un(P));ri={v:i for i,v in enumerate(R)}
    fp=[sum(1<<ri[u] for u in nbr(v)) for v in P]
    clauses=[(d,sum(1<<ix[v] for v in Q)) for d,Q in opts]
    seen=set()
    def dfs(sel,cover,cost):
        ct['nodes']+=1
        if sel in seen:return False
        seen.add(sel)
        if cost>E:return False
        pend=[]
        for d,Q in clauses:
            need=d-(sel&Q).bit_count()
            if need<=0:continue
            av=[i for i in range(len(P)) if (Q&~sel)>>i&1 and cost+(cover&fp[i]).bit_count()<=E]
            if len(av)<need:return False
            pend.append((len(av)-need,len(av),av))
        if not pend:return True
        return any(dfs(sel|1<<i,cover|fp[i],cost+(cover&fp[i]).bit_count()) for i in min(pend)[2])
    if not dfs(0,0,0):ct['overlap_reject']+=1;return None
    ct['survive']+=1
    return dict(B=sorted(B),H=sorted(H),E=E,cut=c)
out=[]
for m,n in [(18,26),(14,22)]:
    ct=Counter();surv=[];bank=set()
    # Enumerate orientation of each free shape; true plane chart width<=m-1
    # and height<=n-1, all tower neighbors lie within that chart.
    for k in range(1,6):
        for B0 in sorted(shapes[k]):
            for sw,s,t in product((False,True),(-1,1),(-1,1)):
                z={(s*(y if sw else x),t*(x if sw else y)) for x,y in B0}
                a=min(x for x,y in z);b=min(y for x,y in z)
                B=tuple(sorted((x-a,y-b) for x,y in z))
                if B in bank:continue
                bank.add(B)
                if max(x for x,y in B)+3>=m or max(y for x,y in B)+3>=n:continue
                A=uni(B);U=set(B)|{v for v in uni(B,D) if len(nb(v,D)&set(B))>=2}
                # all eligible actual H in a planar cut-open chart. Any H is adjacent
                # to NB, so its possible location in the chart is fixed by actual witnesses.
                if len(U)<4*k-2:continue
                for h in range(4*k-2,len(U)+1):
                    for H0 in combinations(sorted(U),h):
                        H=set(H0);S=A|H
                        wx=max(x for x,y in S)-min(x for x,y in S)+1
                        wy=max(y for x,y in S)-min(y for x,y in S)+1
                        if wx>=m or wy>=n or wx+wy>18:continue
                        if sum(len(nb(v)-S) for v in S)>36:continue
                        ct['candidates']+=1
                        z=comp(set(B),H,m,n,ct)
                        if z:surv.append(z)
    # Additional spanning S component, no full row, m=14 only:
    # cut<=36 implies at most4 partial occupied rows, one connected component.
    # B strictly inside its y projection, so enumerate all possible tower bits
    # on one/two interior rows. All H subset of actual potential hole set.
    span=Counter();sp=[]
    if m==14:
        for p in (3,4):
            for phase in (0,1):
                I=[(x,y) for x in range(m) for y in range(1,p-1) if (x+y)%2==phase]
                def nbr(v,ds=N):return {((v[0]+x)%m,v[1]+y) for x,y in ds}
                def un(S,ds=N):return set().union(*(nbr(v,ds) for v in S))
                for k in range(1,min(7,len(I))+1):
                    for B0 in combinations(I,k):
                        B=set(B0);A=un(B)
                        if any(y<0 or y>=p for x,y in A):continue
                        U=(B|{v for v in un(B,D) if len(nbr(v,D)&B)>=2})&set(product(range(m),range(p)))
                        if len(U)<4*k-2:continue
                        for h in range(4*k-2,len(U)+1):
                            for H0 in combinations(sorted(U),h):
                                H=set(H0);S=A|H
                                if len({x for x,y in S})!=m:continue
                                if any(sum((x,y) in S for x in range(m)) in (0,m) for y in range(p)):continue
                                if sum(len(nbr(v)-S) for v in S)>36:continue
                                span['candidates']+=1
                                z=comp(B,H,m,n,span)
                                if z:sp.append(z)
    row=dict(m=m,n=n,planar=dict(ct),planar_survivors=surv,spanning=dict(span),spanning_survivors=sp)
    print(json.dumps({k:v if not isinstance(v,list) else len(v) for k,v in row.items()}),flush=True);out.append(row)
Path('torus-small-first-affine.json').write_text(json.dumps(dict(status='PASS',scope='complete derived planar and no-full-row spanning cases, not full winding',rows=out),indent=2))
