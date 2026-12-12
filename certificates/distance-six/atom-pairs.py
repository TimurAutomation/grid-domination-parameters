"""K6 exact two-short-king-atom composition, including whole-G2 refinements.
Reuse the frozen original leaf bank and physical compatibility theorem.
No numerical optimizer, no cap on ambient selected components.
"""
from itertools import product,combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction as R
from math import lcm
from pathlib import Path
import runpy,hashlib,json
src=Path(__file__).with_name('leaf-capacity.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='b0b2b592333ed9763b9cb9c5629931c46fbb10c634d688e20e13c5501805f8dc'
m=runpy.run_path(str(src))
F,K,b0,b1,add,dist,sep=(m[k] for k in ('F','K','b0','b1','add','dist','sep'))
O=(0,0);Q=lcm(*range(1,26));alpha=R(101,5)
assert all(Q%(a*(a+1))==0 for a in range(1,25))
@lru_cache(None)
def box(r):return frozenset(product(range(-r,r+1),repeat=2))
@lru_cache(None)
def fp(z):return add({z},F)
def norm(A):
    a=min(x for x,y in A);b=min(y for x,y in A)
    return tuple(sorted((x-a,y-b) for x,y in A))
def canon(A):
    return min(norm({(s*(y if f else x),t*(x if f else y)) for x,y in A}) for f,s,t in product((0,1),(-1,1),(-1,1)))
def shapes():
    out={}
    for n in range(1,4):
        A=frozenset((i,i) for i in range(n))
        for j in range(n,4):
            for sign in (-1,1):
                B=frozenset((i,sign*i) for i in range(j))
                shifts={(a[0]-b[0]+x,a[1]-b[1]+y) for a in A for b in B for x,y in box(2) if max(abs(x),abs(y))==2}
                for z in shifts:
                    C=add(B,{z})
                    if min(dist(a,b) for a in A for b in C)!=2:continue
                    key=canon(A|C)
                    assert key not in out or out[key]==(n,j)
                    out[key]=(n,j)
    assert Counter(out.values())=={(1,1):3,(1,2):6,(1,3):7,(2,2):11,(2,3):16,(3,3):14}
    return out
def local(P,cap,membership):
    U=sorted(add(P,F));H=sorted(add(P,box(2))-set(U));B=add(P,box(membership))-P
    sig=alpha*len(P)-len(U);req=R(cap*len(P),6)-sig
    if req<=0:return None,0,'intrinsic'
    if any(fp(p)<=B for p in add(B,F)):return None,0,'impossible'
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
        if not rem:return S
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
    if ans is None:return None,nodes,'search'
    X=[cs[i][0] for i in range(len(cs)) if ans>>i&1]
    assert set(H)<=add(X,F) and not set(X)&B
    b=Counter(p for z in X for p in fp(z))
    assert sig+sum(R(b[p],a[i]+b[p]) for i,p in enumerate(U))<R(cap*len(P),6)
    return X,nodes,'search'

# Same physical pair compatibility as frozen leaf capacity; no independent
# per-site orbit canonicalization. Every actual charge family is a clique.
W=121;MIN=-60
def bit(p):
    x,y=p;assert -54<=x<=54 and -54<=y<=54
    return 1<<((y-MIN)*W+x-MIN)
def bits(A):return sum(bit(p) for p in A)
def erosion(B):
    e=B
    for x,y in F:
        s=x+W*y;e&=(B>>s) if s>=0 else (B<<-s)
        if not e:return 0
    return e
@lru_cache(None)
def ban(g,p=None,isolated=False):
    v=add(g,F)
    return bits(z for z in add(v,F)-g if isolated or len(fp(z)&v)>1 or (p is not None and fp(z)&v!={p}))
def setup(P):
    E0=Counter(add(g,{z}) for z in P for g in b0);E1=Counter(add(g,{z}) for z in P for g in b1)
    Broot=bits(add(P,box(2))-P);pbits=bits(P)
    G=[g for g in sorted(E0.keys()|E1.keys(),key=lambda g:sorted(g)) if sep(P,g,7)]
    G=[g for g in G if not (bits(g)&Broot) and not erosion(Broot|ban(g,isolated=not E1[g]))]
    V=[add(g,F) for g in G];A=[bits(g) for g in G];B=[ban(g,isolated=not E1[g]) for g in G]
    w=[max(min(6,E0[g]),min(3,E1[g])) for g in G];adj=[0]*len(G)
    for i,j in combinations(range(len(G)),2):
        hit=V[i]&V[j]
        if not sep(G[i],G[j],6) or len(hit)>1:continue
        if hit:
            if not (E1[G[i]] and E1[G[j]]):continue
            p=next(iter(hit));bb=ban(G[i],p)|ban(G[j],p)
        else:bb=B[i]|B[j]
        if bb&(A[i]|A[j]|pbits) or erosion(Broot|bb):continue
        adj[i]|=1<<j;adj[j]|=1<<i
    @lru_cache(None)
    def clique(M):
        best=0
        while M:
            b=M&-M;M-=b;i=b.bit_length()-1
            best=max(best,w[i]+clique(M&adj[i]))
        return best
    return Broot,pbits,G,V,A,B,w,adj,clique
def adaptive(P):
    # This is ONLY a whole G2 of big G5; no-charge case has nonnegative
    # raw surplus by frozen whole-G2 theorem, not by arbitrary subset.
    P=frozenset(P);n=len(P);sigma=alpha*n-len(add(P,F))
    Broot,pbits,G,V,A,B,w,adj,clique=setup(P);full=(1<<len(G))-1
    U=sorted(add(P,F));H=sorted(add(P,box(2))-set(U));Z=sorted(add(P,box(5))-add(P,box(2)))
    a=[sum(p in fp(z) for z in P) for p in U];om=[tuple(i for i,p in enumerate(U) if p in fp(z)) for z in Z]
    hits=[sum(1<<j for j,p in enumerate(H) if p in fp(z)) for z in Z]
    rows=[[i for i in range(len(Z)) if hits[i]>>j&1] for j in range(len(H))]
    compat=[sum(1<<i for i,g in enumerate(G) if sep({z},g,7) and not (B[i]&bit(z))) for z in Z]
    cnt=[0]*len(U);nodes=0;seen=set()
    def inc(i):return sum(Q*a[k]//((a[k]+cnt[k])*(a[k]+cnt[k]+1)) for k in om[i])
    def dfs(rem,cost,S,M):
        nonlocal nodes
        nodes+=1
        if not M or sigma+R(cost,Q)>=R(min(4*n,clique(M)),6):return None
        if S in seen:return None
        seen.add(S)
        # At least one outside site because P has <=5 and actual C >5.
        if not rem and S:return S,M,cost
        rr=min((rows[j] for j in range(len(H)) if rem>>j&1),key=len) if rem else list(range(len(Z)))
        for i in sorted(rr,key=inc):
            if S>>i&1 or not M&compat[i]:continue
            d=inc(i)
            for j in om[i]:cnt[j]+=1
            ans=dfs(rem&~hits[i],cost+d,S|1<<i,M&compat[i])
            for j in om[i]:cnt[j]-=1
            if ans is not None:return ans
        return None
    ans=dfs((1<<len(H))-1,0,0,full)
    out=dict(P=sorted(P),bank=len(G),edges=sum(x.bit_count() for x in adj)//2,cap=clique(full),nodes=nodes,paid=ans is None)
    if ans is not None:
        S,M,cost=ans;X=[Z[i] for i in range(len(Z)) if S>>i&1]
        assert set(H)<=add(X,F)
        b=Counter(p for z in X for p in fp(z))
        assert R(cost,Q)==sum(R(b[p],a[i]+b[p]) for i,p in enumerate(U))
        out.update(witness=X,relaxed_cap=clique(M),raw_surplus=str(sigma+R(cost,Q)))
    return out

def pair_refine():
    P=frozenset({O,(1,2)});sigma=alpha*2-len(add(P,F))
    # Charge <=6 paid by local cap3 result on this exact whole G2.
    assert local(P,3,2)[0] is None
    Broot,pbits,G,V,A,B,w,adj,clique=setup(P);full=(1<<len(G))-1
    U=sorted(add(P,F));Z=sorted(add(P,box(5))-add(P,box(2)));zb=bits(Z);zs=[bit(z) for z in Z]
    a=[sum(p in fp(z) for z in P) for p in U];om=[tuple(i for i,p in enumerate(U) if p in fp(z)) for z in Z];rec={}
    for i,z in enumerate(Z):
        for p in fp(z):rec[bit(p)]=rec.get(bit(p),0)|(1<<i)
    near=[bits(z for z in Z if not sep({z},g,7)) for g in G]
    stats=Counter();left=[]
    def family(S,c):
        stats['families']+=1;bb=Broot;ss=pbits;contact={}
        for i,j in combinations(S,2):
            hit=V[i]&V[j]
            if hit:
                assert len(hit)==1;p=next(iter(hit))
                for k in (i,j):
                    if k in contact and contact[k]!=p:stats['inconsistent']+=1;return
                    contact[k]=p
        for i in S:ss|=A[i];bb|=(ban(G[i],contact[i]) if i in contact else B[i])|near[i]
        if ss&bb or erosion(bb):stats['impossible']+=1;return
        allow=sum(1<<i for i,z in enumerate(zs) if not z&bb);clauses={allow};e=erosion(bb|zb)
        while e:
            b=e&-e;e-=b;clauses.add(rec.get(b,0)&allow)
        if 0 in clauses:stats['impossible']+=1;return
        kept=[]
        for m in sorted(clauses,key=lambda m:(m.bit_count(),m)):
            if not any(k&m==k for k in kept):kept.append(m)
        cnt=[0]*len(U);limit=(Q*(R(c,6)-sigma)).__ceil__();seen=set()
        def dfs(rem,cost,M):
            stats['nodes']+=1
            if cost>=limit or M in seen:return None
            if not rem:return M
            seen.add(M)
            def opts(mask):
                out=[]
                while mask:
                    b=mask&-mask;mask-=b;i=b.bit_length()-1
                    d=sum(Q*a[j]//((a[j]+cnt[j])*(a[j]+cnt[j]+1)) for j in om[i])
                    if cost+d<limit:out.append((d,b,i))
                return out
            rr=min((opts(v) for v in rem),key=len)
            for d,b,i in sorted(rr):
                for j in om[i]:cnt[j]+=1
                ans=dfs(tuple(v for v in rem if not v&b),cost+d,M|b)
                for j in om[i]:cnt[j]-=1
                if ans is not None:return ans
            return None
        ans=dfs(tuple(kept),0,0)
        if ans is None:stats['paid']+=1
        else:stats['residual']+=1;left.append((S,c,[Z[i] for i in range(len(Z)) if ans>>i&1]))
    def walk(M,S,c):
        # Frozen pair theorem: actual combined charge >=6 implies <=4
        # actual labels; >=7 on two sites forces exactly4, each <=2.
        if c+2*(4-len(S))<7 or c+clique(M)<7:return
        if len(S)==4:
            if c>=7:family(S,min(c,8))
            return
        while M:
            b=M&-M;M-=b;i=b.bit_length()-1;walk(M&adj[i],S+(i,),c+w[i])
    walk(full,(),0)
    assert not left and stats['families']==1867 and stats['paid']==37 and stats['impossible']==1830
    return dict(bank=len(G),edges=sum(x.bit_count() for x in adj)//2,**stats)

if __name__=='__main__':
    S=shapes();out={};left={}
    for membership,cap in product((1,2),(3,4)):
        rows=[]
        for P,nm in sorted(S.items()):
            w,ns,kind=local(frozenset(P),cap,membership)
            rows.append(dict(P=P,sizes=nm,paid=w is None,nodes=ns,case=kind,relaxed_witness=w))
        key=f'G{membership}-cap{cap}'
        left[key]=[r['P'] for r in rows if not r['paid']]
        out[key]=rows
        print(key,57-len(left[key]),flush=True)
    assert [len(left[f'G{j}-cap{c}']) for j,c in product((1,2),(3,4))]==[8,10,1,4]
    weak=canon(K);assert left['G2-cap3']==[weak]
    pair=((0,0),(1,2));out['pair_refine']=pair_refine()
    out['adaptive']=[adaptive(P) for P in left['G2-cap4'] if P!=pair]
    assert [tuple(tuple(z) for z in r['P']) for r in out['adaptive'] if not r['paid']]==[weak]
    out['whole_G2_paid']=56;out['unresolved_whole_G2']=[weak]
    Path('k6-short-atom-pairs.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    print('PASS 56/57 whole G2; K unresolved',flush=True)
