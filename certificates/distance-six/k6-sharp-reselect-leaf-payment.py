"""Exact K6 sharp B5 payment, after changing the global leaf-charge choice.
Reuse pinned original leaf banks. No bound on size or period of a real cover.
"""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
import hashlib,runpy,json
src=Path(__file__).with_name('leaf-capacity.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='b0b2b592333ed9763b9cb9c5629931c46fbb10c634d688e20e13c5501805f8dc'
m=runpy.run_path(str(src))
F,K,BAR,L0,b0,b1,add,dist,sep,orient,bits,bit,point,erosion=(m[k] for k in ('F','K','BAR','L0','b0','b1','add','dist','sep','orient','bits','bit','point','erosion'))
def box(r):return frozenset(product(range(-r,r+1),repeat=2))
UK=add(K,F)
eligible={z for z in add(L0,F) if sep({z},K,7)}
bars={add(A,{(z[0]-a[0],z[1]-a[1])}) for A in orient(BAR) for a in A for z in eligible}
bars=sorted((P for P in bars if sep(P,K,7) and len(P&eligible)>=4),key=lambda p:sorted(p))
assert len(bars)==9
def selection_test(P):
    H=sorted(L0-add(P,F))
    small=set()
    for shape in orient(BAR)|orient(K):
        for p in add(H,F):
            for a in shape:
                G=add(shape,{(p[0]-a[0],p[1]-a[1])})
                if sep(G,K,7) and sep(G,P,6) and not add(G,F)&UK:small.add(G)
    # sep>=7 follows from each genuine small G5's full square footprint and isolated K.
    # Allow all singleton witnesses of actual >5 components.
    objects=sorted(small,key=lambda a:sorted(a));n=len(objects)
    objects += [frozenset({z}) for z in sorted(eligible&add(H,F)-P)]
    N=len(objects);fixed=bits(K|P);Broot=bits(add(UK,F)-K)
    assert not fixed&Broot
    A=[bits(g) for g in objects]
    bans=[bits(add(g,box(5))-g) if i<n else 0 for i,g in enumerate(objects)]
    covered=[sum(1<<j for j,h in enumerate(H) if h in add(g,F)) for g in objects]
    hits=[sum(1<<i for i,c in enumerate(covered) if c>>j&1) for j in range(len(H))]
    avail=sum(1<<i for i in range(N) if not A[i]&Broot and not fixed&bans[i] and not erosion(Broot|bans[i]))
    conflict=[1<<i for i in range(N)]
    for i,j in combinations(range(N),2):
        if not (avail>>i&1 and avail>>j&1):continue
        if bans[i]&A[j] or bans[j]&A[i] or (i<n and j<n and erosion(Broot|bans[i]|bans[j])):
            conflict[i]|=1<<j;conflict[j]|=1<<i
    sm=(1<<n)-1;seen=set();nodes=0
    def dfs(M,R,b,B):
        nonlocal nodes
        nodes+=1
        if not R:return True
        if not b:M&=sm
        key=(M,R,b,B)
        if key in seen:return False
        seen.add(key)
        c=min((M&hits[j] for j in range(len(H)) if R>>j&1),key=int.bit_count)
        while c:
            v=c&-c;c-=v;i=v.bit_length()-1;BB=B|bans[i]
            if not erosion(BB) and dfs(M&~conflict[i],R&~covered[i],b-(i>=n),BB):return True
        return False
    ans=dfs(avail,(1<<len(H))-1,2,Broot)
    assert not ans,(P,H)
    return dict(P=sorted(P),eligible=len(P&eligible),remaining_receivers=len(H),small=n,objects=N,nodes=nodes,budget2_feasible=ans)
selection=[selection_test(P) for P in bars]
print('SELECTION',[(r['eligible'],r['nodes']) for r in selection],flush=True)

# Whole actual king-connected B5 (not assumed whole G2) in a big G5.
P=BAR;U=add(P,F);pb=bits(P);Bp=bits(add(P,box(1))-P)
mul=Counter(p for z in P for p in add({z},F))
E0=Counter(add(g,{z}) for z in P for g in b0);E1=Counter(add(g,{z}) for z in P for g in b1)
G=sorted((g for g in E0.keys()|E1.keys() if sep(P,g,7)),key=lambda g:sorted(g))
V=[add(g,F) for g in G];A=[bits(g) for g in G]
# Reselection lemma above: at most3 from every whole king B5 per leaf.
weight=[max(min(3,E0[g]),min(3,E1[g])) for g in G]
@lru_cache(None)
def ban(i,p=None,iso=False):
    g=G[i];v=V[i]
    return bits(z for z in add(v,F)-g if iso or len(add({z},F)&v)>1 or (p is not None and add({z},F)&v!={p}))
B=[ban(i,iso=not E1[g]) for i,g in enumerate(G)]
adj=[0]*len(G)
for i,j in combinations(range(len(G)),2):
    hit=V[i]&V[j]
    if not sep(G[i],G[j],6) or len(hit)>1:continue
    if hit:
        if not(E1[G[i]] and E1[G[j]]):continue
        p=next(iter(hit));bb=ban(i,p)|ban(j,p)
    else:bb=B[i]|B[j]
    if bb&(A[i]|A[j]|pb) or erosion(Bp|bb):continue
    adj[i]|=1<<j;adj[j]|=1<<i
assert len(G)==416 and sum(x.bit_count() for x in adj)//2==37926
@lru_cache(None)
def clique(M):
    best=0
    while M:
        b=M&-M;M-=b;i=b.bit_length()-1
        best=max(best,weight[i]+clique(M&adj[i]))
    return best
rows=[];left=[];stats=Counter()
for z in sorted(add(P,box(5))-add(P,box(1))):
    credit=sum(Q(1,mul[p]+1) for p in add({z},F)&U)
    M=sum(1<<i for i,g in enumerate(G) if sep({z},g,7) and not B[i]&bit(z))
    cap=clique(M);floor=(6*credit).__floor__();d=min(dist(z,p) for p in P)
    r=dict(z=z,distance=d,credit=str(credit),cap=cap)
    stats[d,'total']+=1
    if cap<=floor:stats[d,'direct']+=1;r['case']='direct';rows.append(r);continue
    # Every variable center within5 of P or z would belong to same actual G5.
    Z=add(P|{z},box(5))-add(P,box(1))-{z}
    sepban=[bits(v for v in Z if not sep({v},g,7)) for g in G]
    fam=[]
    def test(S):
        selected=pb|bit(z);bb=Bp;contact={}
        for i,j in combinations(S,2):
            hit=V[i]&V[j]
            if hit:
                p=next(iter(hit))
                for k in (i,j):
                    if k in contact and contact[k]!=p:
                        fam.append(dict(S=S,reason='inconsistent_contact'));return
                    contact[k]=p
        for i in S:
            selected|=A[i];bb|=(ban(i,contact[i]) if i in contact else B[i])|sepban[i]
        if selected&bb:
            fam.append(dict(S=S,reason='selected_forbidden',point=point((selected&bb)&-(selected&bb))));return
        e=erosion(bb)
        assert e,(z,S)
        p=point(e&-e)
        # Receiver-first check of the actual literal forbidden witnesses.
        assert all(bit(w)&bb for w in add({p},F))
        fam.append(dict(S=S,weight=sum(weight[i] for i in S),reason='uncovered_receiver',point=p,
                        leaves=[sorted(G[i]) for i in S],all25_witnesses=sorted(add({p},F))))
    def walk(M,S,w):
        if w>floor:test(S)
        if w+clique(M)<=floor:return
        while M:
            b=M&-M;M-=b;i=b.bit_length()-1
            walk(M&adj[i],S+(i,),w+weight[i])
    walk(M,(),0);assert len(fam)==1 and cap==10 and credit==Q(3,2)
    r.update(case='joint_paid',families=fam);rows.append(r);left.append(z);stats[d,'joint_paid']+=1
assert left==[(-5,-5),(9,9)]
assert len(rows)==176
assert sum(r['case']=='direct' for r in rows)==174
out=dict(status='PASS',selection=selection,leaf_placements=len(G),leaf_edges=sum(x.bit_count() for x in adj)//2,contacts=rows,unpaid=0)
Path('k6-sharp-reselect-leaf-payment-recomputed.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
print('B5',dict(stats),'all176 paid',flush=True)
