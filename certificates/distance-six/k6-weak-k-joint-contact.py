"""K6: exact whole-K contact exhaustion, strengthened pair incompatibility.
All actual underpaying K must use an enumerated contact mask.
Whole-group and same-G5 membership are literal. Relaxed survivors only.
"""
import json,runpy,hashlib
from pathlib import Path
from fractions import Fraction as R
from functools import lru_cache
from collections import Counter
from itertools import combinations
src=Path(__file__).with_name('atom-pairs.py')
data=Path(__file__).with_name('k6-short-atom-k-contact.json')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='28a0e6568f2a3b7080852baf61e71c4d32e9da41fc485f5f25c10bcd54592c2d'
assert hashlib.sha256(data.read_bytes()).hexdigest()=='c73874a39048f54266587bc0bff2285a628ebfda687a32fc06bc5723670a40de'
m=runpy.run_path(str(src))
F,K,add,dist,sep,box,fp,alpha,Q,setup,bit,bits,erosion,ban=(m[x] for x in ('F','K','add','dist','sep','box','fp','alpha','Q','setup','bit','bits','erosion','ban'))
P=frozenset(K);U=sorted(add(P,F));sigma=alpha*len(P)-len(U)
Broot,pbits,G,V,A,B,w,adj,clique=setup(P)
W=sorted(tuple(r['z']) for r in json.loads(data.read_bytes())['rows'] if not r['paid'])
assert len(W)==39
Z0=add(P,box(5))-P
a=[sum(p in fp(z) for z in P) for p in U]
@lru_cache(None)
def cm(z):
    return sum(1<<i for i,g in enumerate(G) if sep({z},g,7) and not (B[i]&bit(z)))
@lru_cache(None)
def credit(S):
    b=Counter(p for z in S for p in fp(z))
    return sigma+sum(R(b[p],a[i]+b[p]) for i,p in enumerate(U))
full=(1<<len(G))-1
stats=Counter();contexts=[]
def grow(start,S,M):
    if S:
        cap=clique(M)
        if not cap or credit(S)>=R(cap,6):
            stats['paid_prefix']+=1;return
        ban0=bits(Z0-S)
        if erosion(ban0):
            stats['impossible_membership']+=1
        else:contexts.append((S,M,ban0,cap))
    for j in range(start,len(W)):
        g=W[j];N=M&cm(g)
        if N:grow(j+1,S|{g},N)
grow(0,frozenset(),full)
assert len(contexts)==43 and Counter(len(S) for S,*_ in contexts)=={1:39,2:4}
def swap(S):return frozenset((y,x) for x,y in S)
assert swap(P)==P and swap(W)==frozenset(W)
assert {swap(S) for S,*_ in contexts}=={S for S,*_ in contexts}
ix={g:i for i,g in enumerate(G)}
perm=[ix[swap(g)] for g in G]
assert all(w[i]==w[j] for i,j in enumerate(perm))
assert all(bool(adj[i]>>j&1)==bool(adj[perm[i]]>>perm[j]&1) for i in range(len(G)) for j in range(len(G)))
def ids(M):
    while M:
        b=M&-M;M-=b;yield b.bit_length()-1
def test(S,M,ban0,cap):
    known=P|S;sel=bits(known)
    near=add(known,box(5))
    # Every selected site here belongs to the same G5, not to any charged K leaf.
    nb={i:bits(z for z in near if not sep({z},G[i],7)) for i in ids(M)}
    bad={i:nb[i]|B[i] for i in nb}
    M=sum(1<<i for i in nb if not ((bad[i]|ban0)&(sel|A[i])) and not erosion(bad[i]|ban0))
    jadj=[0]*len(G);pairb={}
    for i in ids(M):
        for j in ids(adj[i]&M&((1<<i)-1)):
            hit=V[i]&V[j]
            if hit:
                assert len(hit)==1;p=next(iter(hit));b=nb[i]|nb[j]|ban(G[i],p)|ban(G[j],p)
            else:b=bad[i]|bad[j]
            b|=ban0
            if b&(sel|A[i]|A[j]) or erosion(b):continue
            jadj[i]|=1<<j;jadj[j]|=1<<i;pairb[i,j]=b
    @lru_cache(None)
    def maxcl(M):
        best=0
        while M:
            b=M&-M;M-=b;i=b.bit_length()-1
            best=max(best,w[i]+maxcl(M&jadj[i]))
        return best
    raw=credit(S);cap1=maxcl(M)
    row=dict(contacts=sorted(S),cap0=cap,cap1=cap1,bank=M.bit_count(),edges=sum(v.bit_count() for v in jadj)//2,raw=str(raw))
    if raw>=R(cap1,6):return dict(row,result='paid_pair_graph')
    H=add(known,box(2))-add(known,F)
    # All actual witnesses of H belong to C; no radius ladder.
    Z=sorted(add(H,F)-Z0-known)
    assert all(z in near for z in Z)
    hits=[sum(1<<j for j,p in enumerate(sorted(H)) if p in fp(z)) for z in Z]
    om=[tuple(i for i,p in enumerate(U) if p in fp(z)) for z in Z]
    rows=[[i for i in range(len(Z)) if hits[i]>>j&1] for j in range(len(H))]
    compat=[sum(1<<i for i in ids(M) if not(bad[i]&bit(z))) for z in Z]
    cnt=[sum(p in fp(z) for z in S) for p in U]
    cost0=sum(Q*v//(a[i]+v) for i,v in enumerate(cnt));seen=set();nodes=0
    def dfs(rem,cost,J,N):
        nonlocal nodes
        nodes+=1
        if sigma+R(cost,Q)>=R(maxcl(N),6):return None
        if J in seen:return None
        seen.add(J)
        if not rem:return J,N,cost
        def opts(j):
            out=[]
            for i in rows[j]:
                n=N&compat[i]
                if not n:continue
                d=sum(Q*a[k]//((a[k]+cnt[k])*(a[k]+cnt[k]+1)) for k in om[i])
                if sigma+R(cost+d,Q)<R(maxcl(n),6):out.append((d,i,n))
            return out
        rr=min((opts(j) for j in range(len(H)) if rem>>j&1),key=len)
        for d,i,n in sorted(rr):
            for k in om[i]:cnt[k]+=1
            ans=dfs(rem&~hits[i],cost+d,J|1<<i,n)
            for k in om[i]:cnt[k]-=1
            if ans is not None:return ans
        return None
    ans=dfs((1<<len(H))-1,cost0,0,M)
    if ans is None:return dict(row,result='paid_holes',nodes=nodes)
    # Complete typed physical families: a large possible per-leaf charge
    # requires the isolated status, not the weaker one-contact prohibition.
    E0=Counter(add(g,{z}) for z in P for g in m['b0'])
    E1=Counter(add(g,{z}) for z in P for g in m['b1'])
    Z=sorted(near-known-Z0);zb=bits(Z)
    zs=[bit(z) for z in Z];om=[tuple(i for i,p in enumerate(U) if p in fp(z)) for z in Z]
    rec={}
    for i,z in enumerate(Z):
        for p in fp(z):rec[bit(p)]=rec.get(bit(p),0)|(1<<i)
    stat=Counter();left=[]
    def typed(ids0,ty,weight,contact):
        stat['typed_families']+=1
        bb=ban0;selected=sel
        for i,k in zip(ids0,ty):
            selected|=A[i]
            bb|=nb[i]|(ban(G[i],isolated=True) if k==0 else ban(G[i],contact.get(i)))
        if bb&selected or erosion(bb):
            stat['impossible']+=1;return
        allow=sum(1<<i for i,z in enumerate(zs) if not z&bb)
        clauses={rec.get(bit(p),0)&allow for p in H}
        er=erosion(bb|zb)
        for k in ids(er):clauses.add(rec.get(1<<k,0)&allow)
        if 0 in clauses:stat['impossible_projection']+=1;return
        kept=[]
        for c in sorted(clauses,key=lambda c:(c.bit_count(),c)):
            if not any(k&c==k for k in kept):kept.append(c)
        cnt=[sum(p in fp(z) for z in S) for p in U]
        limit=(Q*(R(weight,6)-sigma)).__ceil__();seen=set()
        def dfs2(rem,cost,J):
            stat['typed_nodes']+=1
            if cost>=limit or J in seen:return None
            if not rem:return J,cost
            seen.add(J)
            def opts(v):
                out=[]
                for i in ids(v):
                    d=sum(Q*a[j]//((a[j]+cnt[j])*(a[j]+cnt[j]+1)) for j in om[i])
                    if cost+d<limit:out.append((d,i))
                return out
            rr=min((opts(v) for v in rem),key=len)
            for d,i in sorted(rr):
                b=1<<i
                for j in om[i]:cnt[j]+=1
                ans=dfs2(tuple(v for v in rem if not v&b),cost+d,J|b)
                for j in om[i]:cnt[j]-=1
                if ans is not None:return ans
            return None
        ans=dfs2(tuple(kept),cost0,0)
        if ans is None:stat['paid']+=1
        else:
            J,cost=ans
            X=[Z[i] for i in ids(J)]
            actual_b=Counter(p for z in set(S)|set(X) for p in fp(z))
            assert R(cost,Q)==sum(R(actual_b[p],a[i]+actual_b[p]) for i,p in enumerate(U))
            stat['residual']+=1
            left.append(dict(leaves=[sorted(G[i]) for i in ids0],types=list(ty),cap=weight,surplus=str(sigma+R(cost,Q)),witness=X))
    def family(ids0):
        contact={}
        for i,j in combinations(ids0,2):
            h=V[i]&V[j]
            if h:
                p=next(iter(h))
                for k in (i,j):
                    if k in contact and contact[k]!=p:return
                    contact[k]=p
        typ=[]
        for i in ids0:
            opts=[]
            if E0[G[i]] and i not in contact:opts.append((0,min(6,E0[G[i]])))
            if E1[G[i]]:opts.append((1,min(3,E1[G[i]])))
            if not opts:return
            typ.append(opts)
        from itertools import product
        for choices in product(*typ):
            weight=sum(v for _,v in choices)
            if R(weight,6)>raw:typed(ids0,[k for k,_ in choices],weight,contact)
    def walk(N,chosen,weight):
        if R(weight,6)>raw:family(chosen)
        if R(weight+maxcl(N),6)<=raw:return
        while N:
            b=N&-N;N-=b;i=b.bit_length()-1
            walk(N&jadj[i],chosen+(i,),weight+w[i])
    walk(M,(),0)
    return dict(row,result='relaxed_only' if left else 'paid_typed',nodes=nodes,typed_stats=dict(stat),residuals=left)

out=[]
for S,M,b,cap in sorted(contexts,key=lambda x:(-len(x[0]),sorted(x[0]))):
    if sorted(S)>sorted(swap(S)):continue
    row=test(S,M,b,cap);row['orbit']=1 if swap(S)==S else 2
    if row['result']=='relaxed_only':
        E=[Counter(add(g,{z}) for z in P for g in m[b]) for b in ('b0','b1')]
        families=[]
        for f in row['residuals']:
            weights=[min((6,3)[t],E[t][frozenset(map(tuple,g))]) for t,g in zip(f['types'],f['leaves'])]
            assert sum(weights)==f['cap']
            families.append(weights)
        limit=(6*R(row['raw'])).__floor__()
        assert max(map(len,families))<=3<=limit
        row['adaptive_cap']=max(q for q in range(1,7) if all(sum(min(q,x) for x in f)<=limit for f in families))
    print({k:v for k,v in row.items() if k!='residuals'},flush=True);out.append(row)
assert sum(r['orbit'] for r in out)==43
total=Counter({k:sum(r['orbit'] for r in out if r['result']==k) for k in {r['result'] for r in out}})
assert total=={'paid_pair_graph':8,'paid_typed':3,'relaxed_only':32}
assert all(len(r['contacts'])==1 for r in out if r['result']=='relaxed_only')
print('TOTAL',total,flush=True)
Path('k6-weak-k-joint-contact-recomputed.json').write_text(json.dumps(dict(status='PASS',rows=out,prefix=dict(stats),total=dict(total)),indent=2)+'\n')
