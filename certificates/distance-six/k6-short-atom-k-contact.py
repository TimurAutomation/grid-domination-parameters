"""K6: close contact classes of the sole residual two-atom whole G2.
Reuse exact frozen pair bank; known actual contact and its actual inner holes.
Independent finite arithmetic for half-integral composition is analytic.
"""
from pathlib import Path
from fractions import Fraction as R
from functools import lru_cache
from collections import Counter
import runpy,hashlib,json
src=Path(__file__).with_name('atom-pairs.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='28a0e6568f2a3b7080852baf61e71c4d32e9da41fc485f5f25c10bcd54592c2d'
m=runpy.run_path(str(src))
F,K,add,dist,sep,box,fp,alpha,Q,setup,bit=(m[x] for x in ('F','K','add','dist','sep','box','fp','alpha','Q','setup','bit'))
P=frozenset(K);U=sorted(add(P,F));sigma=alpha*len(P)-len(U)
assert sigma==-1
Broot,pbits,G,V,A,B,w,adj,clique=setup(P)
assert len(G)==327 and sum(x.bit_count() for x in adj)//2==25153 and clique((1<<len(G))-1)==15
a=[sum(p in fp(z) for z in P) for p in U]
@lru_cache(None)
def cm(z):
    return sum(1<<i for i,g in enumerate(G) if sep({z},g,7) and not (B[i]&bit(z)))
rows=[]
for z in sorted(add(P,box(5))-add(P,box(2))):
    d=min(dist(z,p) for p in P);M=cm(z);cap=clique(M)
    b=[int(p in fp(z)) for p in U]
    credit=sigma+sum(R(v,a[i]+v) for i,v in enumerate(b))
    row=dict(z=z,distance=d,one_site_surplus=str(credit),charge_cap=cap)
    if credit>=R(cap,6):
        rows.append(dict(row,paid=True,method='direct'));continue
    # z and all witnesses of its radius-two interior belong to the same C.
    # Whole-G2 membership forbids any exterior selected site within2 of P.
    H=sorted(add({z},box(2))-add(P|{z},F))
    Z=sorted(add(H,F)-add(P,box(2))-P-{z})
    hits=[sum(1<<i for i,p in enumerate(H) if p in fp(y)) for y in Z]
    om=[tuple(i for i,p in enumerate(U) if p in fp(y)) for y in Z]
    rr0=[[i for i,h in enumerate(hits) if h>>j&1] for j in range(len(H))]
    compat=[cm(y) for y in Z]
    cnt=b[:];cost=sum(Q*v//(a[i]+v) for i,v in enumerate(b));seen=set();nodes=0
    def inc(i):return sum(Q*a[k]//((a[k]+cnt[k])*(a[k]+cnt[k]+1)) for k in om[i])
    def dfs(rem,c,S,mask):
        global nodes
        nodes+=1
        # The old whole-G2 theorem pays the c(P)=0 case.
        if not mask or sigma+R(c,Q)>=R(clique(mask),6):return None
        if S in seen:return None
        seen.add(S)
        if not rem:return S,mask,c
        rr=min(([i for i in rr0[j] if mask&compat[i]] for j in range(len(H)) if rem>>j&1),key=len)
        for i in sorted(rr,key=inc):
            v=inc(i)
            for k in om[i]:cnt[k]+=1
            ans=dfs(rem&~hits[i],c+v,S|1<<i,mask&compat[i])
            for k in om[i]:cnt[k]-=1
            if ans is not None:return ans
        return None
    ans=dfs((1<<len(H))-1,cost,0,M)
    if ans is None:
        rows.append(dict(row,paid=True,method='neighbor_holes',nodes=nodes))
    else:
        S,mask,c=ans;X=[Z[i] for i in range(len(Z)) if S>>i&1]
        assert set(H)<=add(X,F)
        b0=Counter(p for y in X+[z] for p in fp(y))
        assert R(c,Q)==sum(R(b0[p],a[i]+b0[p]) for i,p in enumerate(U))
        assert sigma+R(c,Q)<R(clique(mask),6)
        rows.append(dict(row,paid=False,method='relaxed_only',nodes=nodes,witness=X,relaxed_cap=clique(mask),relaxed_surplus=str(sigma+R(c,Q))))
summary=Counter((r['distance'],r['method']) for r in rows)
assert summary=={(3,'direct'):40,(4,'direct'):37,(5,'direct'):16,(4,'neighbor_holes'):4,(5,'neighbor_holes'):8,(4,'relaxed_only'):7,(5,'relaxed_only'):32}
out=dict(status='PASS',scope='whole G2 K inside big G5, sufficient contact condition',rows=rows,paid=105,unresolved=39,summary={str(k):v for k,v in summary.items()})
Path('k6-short-atom-k-contact-recomputed.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
print('PASS 105/144 contact cases, 39 relaxed only',flush=True)
