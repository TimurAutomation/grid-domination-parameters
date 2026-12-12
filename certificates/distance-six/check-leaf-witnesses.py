"""Distance-six leaf witnesses: exact finite replay, no third-party dependencies."""
from itertools import product
from collections import defaultdict
from pathlib import Path
import json
F=frozenset((x,y) for x,y in product(range(-3,4),repeat=2) if max(abs(x),abs(y)) in (0,3))
I=frozenset(product(range(-2,3),repeat=2))
K=frozenset(((0,0),(1,1),(2,2),(3,4),(4,3)))
BAR=frozenset((i,i) for i in range(5))
L1=frozenset(((-1,7),(4,9),(4,10),(5,8),(7,-1),(7,7),(8,5),(9,4),(9,10),(10,4),(10,9)))
L0=frozenset(((-1,7),(3,10),(4,8),(4,9),(7,-1),(7,7),(8,3),(8,10),(9,4),(9,6),(9,9),(10,2),(10,5),(10,6)))
def add(A,B):return frozenset((x+u,y+v) for x,y in A for u,v in B)
def dist(a,b):return max(abs(a[0]-b[0]),abs(a[1]-b[1]))
def sep(A,B):return all(dist(a,b)>=6 for a in A for b in B)
def transform(A,f,s,t):return frozenset((s*(y if f else x),t*(x if f else y)) for x,y in A)
def normalize(A):
    a=min(x for x,y in A);b=min(y for x,y in A)
    return tuple(sorted((x-a,y-b) for x,y in A))
def orients(A):return {normalize(transform(A,f,s,t)) for f,s,t in product((False,True),(-1,1),(-1,1))}
def canonical(A):return min(orients(A))
U=add(K,F)
SHAPES=orients(K)|orients(BAR)
K_SHAPES=orients(K)
def shape_census():
    seen=set();ok=defaultdict(set);G5=frozenset(product(range(-5,6),repeat=2))
    def visit(A):
        key=canonical(A)
        if key in seen:return
        seen.add(key);A=frozenset(key)
        holes=add(A,I)-add(A,F)
        if not holes:
            ok[len(A)].add(key)
            if len(A)<5:
                for q in add(A,G5)-A:visit(A|{q})
            return
        if len(A)==5:return
        p=max(holes,key=lambda p:(min(dist(p,c) for c in A),p))
        for q in add({p},F)-A:visit(A|{q})
    visit({(0,0)})
    assert set(ok)=={5} and ok[5]=={canonical(K),canonical(BAR)}
    assert len(add(BAR,F))==101 and len(U)==102
    return {'visited':len(seen),'types':[[list(q) for q in A] for A in sorted(ok[5])]}
def candidates(L,limit):
    assert not L&U
    groups={}
    for p in L:
        for q in add({p},F):
            for shape in SHAPES:
                for a in shape:
                    G=frozenset((x+q[0]-a[0],y+q[1]-a[1]) for x,y in shape)
                    if G in groups or not sep(G,K):continue
                    contact=add(G,F)&U
                    if len(contact)>limit or (contact and shape not in K_SHAPES):continue
                    groups[G]=contact
    objects=sorted(groups,key=lambda g:sorted(g));n=len(objects)
    singles=sorted(q for q in add(L,F) if sep({q},K) and not add({q},F)&U)
    objects += [frozenset({q}) for q in singles]
    ct=[groups[g] if i<n else frozenset() for i,g in enumerate(objects)]
    return objects,ct,n
def exact_leaf(L,limit,budget):
    obj,ct,n=candidates(L,limit);N=len(obj);P=sorted(L);full=(1<<len(P))-1
    fp=[add(g,F) for g in obj]
    cover=[sum(1<<j for j,p in enumerate(P) if p in u) for u in fp]
    hits=[sum(1<<i for i,u in enumerate(fp) if p in u) for p in P]
    conflict=[0]*N
    for i in range(N):
        conflict[i]|=1<<i
        for j in range(i):
            bad=(i<n or j<n) and not sep(obj[i],obj[j])
            bad=bad or bool(ct[i] and ct[j] and ct[i]!=ct[j])
            if bad:conflict[i]|=1<<j;conflict[j]|=1<<i
    small=(1<<n)-1;seen=set()
    def dfs(A,W,b):
        if not W:return ()
        if not b:A&=small
        key=(A,W,b)
        if key in seen:return None
        seen.add(key);options=None
        for j in range(len(P)):
            if W>>j&1:
                q=A&hits[j]
                if not q:return None
                if options is None or q.bit_count()<options.bit_count():options=q
        while options:
            v=options&-options;options-=v;i=v.bit_length()-1
            r=dfs(A&~conflict[i],W&~cover[i],b-(i>=n))
            if r is not None:return (i,)+r
        return None
    a=dfs((1<<N)-1,full,budget)
    if a is not None:
        assert sum(i>=n for i in a)<=budget and L<=set().union(*(fp[i] for i in a))
        assert all(not(conflict[i]>>j&1) for i in a for j in a if i!=j)
    return {'required':len(P),'small_placements':n,'large_sites':N-n,'budget':budget,'feasible_relaxation':a is not None,'visited':len(seen),'witness':None if a is None else [sorted(obj[i]) for i in a]}
def charge_bank(L):
    Z={q for q in add(L,F) if sep({q},K) and not add({q},F)&U};out=set()
    for x,y in Z:
        G=frozenset((u-x,v-y) for u,v in K)
        for f,s,t in product((False,True),(-1,1),(-1,1)):out.add(transform(G,f,s,t))
    return out
def clique_certificate(bank):
    G=sorted(bank,key=lambda g:sorted(g));n=len(G);adj=[0]*n
    for i in range(n):
        for j in range(i):
            if sep(G[i],G[j]):adj[i]|=1<<j;adj[j]|=1<<i
    nodes=0
    def search(P,chosen,target):
        nonlocal nodes
        nodes+=1
        if len(chosen)>=target:return tuple(chosen)
        if P.bit_count()+len(chosen)<target:return None
        order=[];colors=[];color=0;Q=P
        while Q:
            color+=1;avail=Q
            while avail:
                v=(avail&-avail).bit_length()-1
                Q&=~(1<<v);avail&=~((1<<v)|adj[v]);order.append(v);colors.append(color)
        for v,c in reversed(list(zip(order,colors))):
            if len(chosen)+c<target:return None
            a=search(P&adj[v],chosen+[v],target)
            if a is not None:return a
            P&=~(1<<v)
        return None
    a=search((1<<n)-1,[],8);assert a is not None and len(a)==8
    assert all(sep(G[i],G[j]) for i in a for j in a if i!=j)
    assert search((1<<n)-1,[],9) is None
    return {'placements':n,'maximum':8,'nodes':nodes,'witness':[sorted(G[i]) for i in a]}
if __name__=='__main__':
    shapes=shape_census();print('SHAPES',shapes,flush=True)
    leaves=[exact_leaf(L1,1,2),exact_leaf(L0,0,5),exact_leaf(L1,1,3),exact_leaf(L0,0,6)]
    assert [r['feasible_relaxation'] for r in leaves]==[False,False,True,True]
    print('LEAF',[(r['required'],r['budget'],r['small_placements'],r['large_sites'],r['visited'],r['feasible_relaxation']) for r in leaves],flush=True)
    cl=clique_certificate(charge_bank(L1)|charge_bank(L0));print('CLIQUE',cl['placements'],cl['maximum'],cl['nodes'],flush=True)
    result={'status':'PASS','small_components':shapes,'leaf_budget':leaves,'charge_capacity':cl,'unrestricted_endpoint':'OPEN'}
    Path('k6-g5-leaf-witness-replay.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
