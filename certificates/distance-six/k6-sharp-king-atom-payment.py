"""Actual G1 (king) pieces, not whole G2. Full finite small-shape bank
and exact minimum raw credit for all three residual diagonal bar lengths and length4.
Analytic n>=6 proof in accompanying theorem. No optimizer.
"""
from pathlib import Path
from itertools import product
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Qf
from math import lcm
import json
F=frozenset((x,y) for x,y in product(range(-3,4),repeat=2) if max(abs(x),abs(y)) in (0,3))
def box(r):return frozenset(product(range(-r,r+1),repeat=2))
def add(A,B):return frozenset((x+u,y+v) for x,y in A for u,v in B)
def norm(A):
    a=min(x for x,y in A);b=min(y for x,y in A)
    return tuple(sorted((x-a,y-b) for x,y in A))
def canon(A):
    return min(norm({(s*(y if f else x),t*(x if f else y)) for x,y in A}) for s,t,f in product((-1,1),(-1,1),(0,1)))
def ax(A):return any((x+1,y) in A or (x,y+1) in A for x,y in A)
def verify(P):
    n=len(P);U=add(P,F);H=add(P,box(2))-U;B=add(P,box(1))-P
    if any(add({p},F)<=B for p in add(B,F)):return {'case':'impossible'}
    Nmax=(len(add(P,box(6)))-len(add(P,box(1))))//9 if ax(P) else 0
    sigma=Qf(101*n,5)-len(U)
    req=Qf(2*n,3)+Qf(13*Nmax,60)-sigma
    out={'P':sorted(P),'sigma':str(sigma),'assigned_cap':Nmax,'required_credit':str(req)}
    if req<=0:return dict(out,case='direct')
    if not H:return dict(out,case='clean')
    M=Counter(p for z in P for p in add({z},F));scale=lcm(*range(1,n+2));U=sorted(U);H=sorted(H)
    costs=[scale//(M[p]+1) for p in U];cs=[]
    for z in sorted(add(H,F)-B-P):
        f=add({z},F);h=sum(1<<j for j,p in enumerate(H) if p in f);o=sum(1<<j for j,p in enumerate(U) if p in f)
        assert h;cs.append((h,o,z))
    best=(req*scale).__ceil__();threshold=best
    @lru_cache(None)
    def price(mask):
        s=0
        while mask:
            b=mask&-mask;mask-=b;s+=costs[b.bit_length()-1]
        return s
    cs=[(h,o,z) for h,o,z in cs if not any((h&~hh)==0 and (oo&~o)==0 and (h!=hh or o!=oo or zz<z) for hh,oo,zz in cs)]
    rows=[[i for i,(h,o,z) in enumerate(cs) if h>>j&1] for j in range(len(H))]
    assert all(rows)
    seen=set();nodes=0;wit=None
    def dfs(rem,hit,S):
        nonlocal nodes,best,wit
        nodes+=1
        if price(hit)>=best:return
        if not rem:best=price(hit);wit=[cs[i][2] for i in S];return
        key=(rem,hit)
        if key in seen:return
        seen.add(key)
        r=min(([i for i in rows[j] if price(hit|cs[i][1])<best] for j in range(len(H)) if rem>>j&1),key=len)
        for i in sorted(r,key=lambda i:(price(cs[i][1]&~hit),-(rem&cs[i][0]).bit_count())):
            h,o,z=cs[i];dfs(rem&~h,hit|o,S+[i])
    dfs((1<<len(H))-1,0,[])
    if wit is not None:assert set(H)<=add(set(wit),F)
    return dict(out,case='paid' if wit is None else 'residual',nodes=nodes,threshold_scaled=threshold,scale=scale,
                relaxed_witness=None if wit is None else [str(Qf(best,scale)),wit])
S={((0,0),)};summary=[];rows=[]
for n in range(1,6):
    if n>1:S={canon(set(A)|{z}) for A in S for z in add(A,box(1))-set(A)}
    counts={True:Counter(),False:Counter()}
    for A in sorted(S):
        P=frozenset(A);r=verify(P);r.update(n=n,shape=A,axial=ax(P));rows.append(r)
        counts[ax(P)][r['case']]+=1
    summary.append({'n':n,'orbits':len(S),'axial':dict(counts[True]),'diagonal':dict(counts[False])})
assert [r['orbits'] for r in summary]==[1,2,5,22,94]
assert [r['axial'] for r in summary[1:]]==[{'paid':1},{'direct':2,'paid':1},{'direct':15,'paid':2},{'direct':80,'paid':2}]
assert [r['shape'] for r in rows if r['case']=='residual']==[tuple((i,i) for i in range(n)) for n in range(1,5)]
assert [r['shape'] for r in rows if r['case']=='clean']==[tuple((i,i) for i in range(5))]
Q=lcm(*range(1,26))
def exact_raw(P):
    U=sorted(add(P,F));H=sorted(add(P,box(2))-set(U));B=add(P,box(1))-P
    mul=[sum(p in add({z},F) for z in P) for p in U]
    cs=[]
    for z in sorted(add(H,F)-B-P):
        f=add({z},F);h=sum(1<<j for j,p in enumerate(H) if p in f)
        cs.append((z,h,tuple(i for i,p in enumerate(U) if p in f)))
    rows=[[i for i,c in enumerate(cs) if c[1]>>j&1] for j in range(len(H))]
    cnt=[0]*len(U);nodes=0;seen=set();best=1000*Q;wit=None
    def dfs(rem,cost,S):
        nonlocal nodes,best,wit
        nodes+=1
        if cost>=best:return
        if not rem:
            best=cost;wit=tuple(sorted(cs[i][0] for i in S));return
        if S in seen:return
        seen.add(S)
        def inc(i):return sum(Q*mul[j]//((mul[j]+cnt[j])*(mul[j]+cnt[j]+1)) for j in cs[i][2])
        r=min(([(i,inc(i)) for i in rows[j] if cost+inc(i)<best] for j in range(len(H)) if rem>>j&1),key=len)
        for i,v in sorted(r,key=lambda z:(z[1],-(rem&cs[z[0]][1]).bit_count())):
            for j in cs[i][2]:cnt[j]+=1
            dfs(rem&~cs[i][1],cost+v,S|{i})
            for j in cs[i][2]:cnt[j]-=1
    dfs((1<<len(H))-1,0,frozenset())
    assert wit is not None and set(H)<=add(set(wit),F)
    # Independent literal aggregate arithmetic for relaxed minimizer.
    b=Counter(p for z in wit for p in add({z},F))
    assert Qf(best,Q)==sum(Qf(b[p],a+b[p]) for p,a in zip(U,mul))
    return Qf(best,Q),nodes,wit
raw=[]
for n,expected in [(1,Qf(4)),(2,Qf(7)),(3,Qf(23,3)),(4,Qf(8))]:
    P=frozenset((i,i) for i in range(n));sigma=Qf(101*n,5)-len(add(P,F))
    low,nodes,wit=exact_raw(P);assert low==expected
    raw.append(dict(n=n,credit=str(low),raw_surplus=str(sigma+low),max_deficit=str(Qf(2*n,3)-sigma-low),nodes=nodes,witness=wit))
assert [r['max_deficit'] for r in raw]==['22/15','29/15','41/15','-2/15']
margin=lambda n:Qf(98*n,15)-30-Qf(13*(144+25*n),540)
assert margin(6)>0 and margin(7)-margin(6)>0
out=dict(status='PASS',summary=summary,rows=rows,diagonal_raw=raw)
Path('k6-sharp-king-atom-payment-recomputed.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
print('PASS',summary,raw,flush=True)
