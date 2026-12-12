"""Derived complete two-king-atom whole-G2 mixed domain (K6).
A short diagonal atom paired with a nonshort king atom. All large sizes
are handled by analytic bound; this finite kernel covers nonshort n<=5.
Includes the old assigned whole-G2 singleton debt, not a second budget.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
from collections import Counter
from fractions import Fraction as R
import runpy,hashlib,json
src=Path(__file__).with_name('atom-pairs.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='28a0e6568f2a3b7080852baf61e71c4d32e9da41fc485f5f25c10bcd54592c2d'
m=runpy.run_path(str(src))
F,K,add,dist,box,fp,alpha,Q,canon,norm=(m[x] for x in ('F','K','add','dist','box','fp','alpha','Q','canon','norm'))
O=(0,0)
def atoms(P):
    S=set(P);out=[]
    while S:
        A={S.pop()};todo=list(A)
        while todo:
            z=todo.pop()
            B={w for w in S if dist(w,z)<=1}
            S-=B;A|=B;todo+=sorted(B)
        out.append(frozenset(A))
    return out
def short(P):return len(P)<=3 and canon(P)==tuple((i,i) for i in range(len(P)))
def axsites(P):
    return frozenset(z for z in P if any((z[0]+x,z[1]+y) in P for x,y in ((1,0),(-1,0),(0,1),(0,-1))))
def deficit_cap(P,A):
    X=axsites(A)
    if not X:return 0
    # Assigned roots are actual whole-G2 singletons, hence separated>=3
    # from each other AND every selected site of P.
    Z=add(X,box(5))-add(P,box(2))
    # Bound using their disjoint closed radius1 squares, and every shifted
    # partition into 3x3 cells (at most one root per cell).
    b=len(add(Z,box(1)))//9
    for i,j in product(range(3),repeat=2):
        b=min(b,len({((x-i)//3,(y-j)//3) for x,y in Z}))
    return b
def charge_cap(P,A):
    return (16 if canon(A)==tuple((i,i) for i in range(5)) else 4*len(A))+4*(len(P)-len(A))
def check(P,A):
    U=sorted(add(P,F));H=sorted(add(P,box(2))-set(U));B=add(P,box(1))-P
    sig=alpha*len(P)-len(U);N=deficit_cap(P,A);c=charge_cap(P,A)
    req=R(c,6)+R(13*N,60)-sig
    row=dict(P=sorted(P),A=sorted(A),N=N,cap=c,intrinsic=str(sig),req=str(req))
    if req<=0:return dict(row,paid=True,method='intrinsic')
    if any(fp(p)<=B for p in add(B,F)):return dict(row,paid=True,method='impossible')
    a=[sum(p in fp(z) for z in P) for p in U]
    cs=[]
    for z in sorted(add(H,F)-B-P):
        f=fp(z);cs.append((z,sum(1<<j for j,p in enumerate(H) if p in f),tuple(i for i,p in enumerate(U) if p in f)))
    rows=[[i for i,c in enumerate(cs) if c[1]>>j&1] for j in range(len(H))]
    cnt=[0]*len(U);nodes=0;seen=set();lim=(Q*req).__ceil__()
    def dfs(rem,cost,S):
        nonlocal nodes
        nodes+=1
        if cost>=lim or S in seen:return None
        if not rem:return S,cost
        seen.add(S)
        def opts(j):
            out=[]
            for i in rows[j]:
                d=sum(Q*a[k]//((a[k]+cnt[k])*(a[k]+cnt[k]+1)) for k in cs[i][2])
                if cost+d<lim:out.append((d,i))
            return out
        rr=min((opts(j) for j in range(len(H)) if rem>>j&1),key=len)
        for d,i in sorted(rr):
            for j in cs[i][2]:cnt[j]+=1
            ans=dfs(rem&~cs[i][1],cost+d,S|1<<i)
            for j in cs[i][2]:cnt[j]-=1
            if ans is not None:return ans
        return None
    ans=dfs((1<<len(H))-1,0,0)
    if ans is None:return dict(row,paid=True,method='holes',nodes=nodes)
    S,cost=ans;X=[cs[i][0] for i in range(len(cs)) if S>>i&1]
    b=Counter(p for z in X for p in fp(z))
    assert set(H)<=add(X,F) and R(cost,Q)==sum(R(b[p],a[i]+b[p]) for i,p in enumerate(U))
    return dict(row,paid=False,method='relaxed',nodes=nodes,witness=X,surplus=str(sig+R(cost,Q)))
S={((0,0),)};out=[]
for n in range(2,6):
    S={canon(set(A)|{z}) for A in S for z in add(A,box(1))-set(A)}
    bank=set()
    for A0 in S:
        A=frozenset(A0)
        if short(A):continue
        for l in range(1,4):
            for sign in (-1,1):
                B=frozenset((i,sign*i) for i in range(l))
                shifts={(a[0]-b[0]+x,a[1]-b[1]+y) for a in A for b in B for x,y in box(2) if max(abs(x),abs(y))==2}
                for z in shifts:
                    D=add(B,{z})
                    if min(dist(a,b) for a in A for b in D)!=2:continue
                    bank.add(canon(A|D))
    counts=Counter()
    for P0 in sorted(bank):
        P=frozenset(P0);T=atoms(P);assert len(T)==2
        A=next(a for a in T if not short(a));assert len(A)==n
        row=check(P,A);counts[row['method']]+=1;out.append(row)
    print(n,len(S),len(bank),dict(counts),flush=True)
summary=Counter(r['method'] for r in out)
assert len(out)==14719 and all(r['paid'] for r in out)
assert summary=={'intrinsic':14692,'holes':27}
compact=dict(status='PASS',scope='any actual pair of whole king atoms, one short and one nonshort <=5',total=len(out),summary=dict(summary),full_bank_sha256=hashlib.sha256(json.dumps(out,sort_keys=True,separators=(',',':')).encode()).hexdigest(),nonintrinsic=[r for r in out if r['method']!='intrinsic'])
Path('k6-mixed-two-atoms-recomputed.json').write_text(json.dumps(compact,indent=2)+'\n')
print('TOTAL',summary,flush=True)
