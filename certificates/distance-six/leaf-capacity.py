"""K6 exact joint leaf capacities, no optimizer or size-bounded global cover.
Rebuild actual leaf witness banks and literal physical conflicts. Every omitted
edge has a direct geometric contradiction; independent-set coloring only
bounds weighted clique search. Replay the derived finite certificates.
"""
from collections import Counter
from itertools import product,combinations
from fractions import Fraction as Q
from pathlib import Path
import json

F=frozenset((x,y) for x,y in product(range(-3,4),repeat=2) if max(abs(x),abs(y)) in (0,3))
K=frozenset(((0,0),(1,1),(2,2),(3,4),(4,3)))
BAR=frozenset((i,i) for i in range(5))
L1=frozenset(((-1,7),(4,9),(4,10),(5,8),(7,-1),(7,7),(8,5),(9,4),(9,10),(10,4),(10,9)))
L0=frozenset(((-1,7),(3,10),(4,8),(4,9),(7,-1),(7,7),(8,3),(8,10),(9,4),(9,6),(9,9),(10,2),(10,5),(10,6)))

def add(A,B):return frozenset((a+c,b+d) for a,b in A for c,d in B)
def dist(a,b):return max(abs(a[0]-b[0]),abs(a[1]-b[1]))
def sep(A,B,d=6):return all(dist(a,b)>=d for a in A for b in B)
def orient(A):return {frozenset((s*(y if f else x),t*(x if f else y)) for x,y in A) for f,s,t in product((False,True),(-1,1),(-1,1))}
def trans(A,z):return add(A,{z})
U=add(K,F)

def bank(L):
    # Literal receiver-first candidates, with no arbitrary bound on the paying component.
    q={z for p in L for z in add({p},F) if sep({z},K,7)}
    # All actual G5 footprints equal the union of closed radius3 squares; hence
    # a large-component witness outside a K-only tree has distance>=7.
    return {G for z in q for G in orient(trans(K,(-z[0],-z[1])))}
b0,b1=bank(L0),bank(L1)
assert (len(b0),len(b1),len(b0|b1))==(332,272,340)
# Check equivalence with the older direct shell test used in the charge bank.
for L in (L0,L1):
    for z in add(L,F):
        assert (sep({z},K,7))==(sep({z},K) and not add({z},F)&U)

WIDTH=81;MIN=-40
def bit(p):
    x,y=p
    assert MIN+4<=x<=MIN+WIDTH-5 and MIN+4<=y<=MIN+WIDTH-5,p
    return 1<<((y-MIN)*WIDTH+x-MIN)
def bits(A):return sum(bit(p) for p in A)
def point(q):
    i=q.bit_length()-1
    return (i%WIDTH+MIN,i//WIDTH+MIN)
def erosion(B):
    e=B
    for x,y in F:
        d=x+WIDTH*y
        e&=(B>>d) if d>=0 else (B<<-d)
        if not e:return 0
    return e

def forbid(G,V,contact=None,isolated=False):
    # Exterior non-group centers of an actual leaf can hit only one common
    # receiver. If that receiver is unknown, allow every one-point possibility,
    # even mutually inconsistent ones. This is a safe relaxation.
    A=set()
    for z in add(V,F)-G:
        hit=add({z},F)&V
        if isolated or len(hit)>1 or (contact is not None and hit!={contact}):
            A.add(z)
    return frozenset(A)

def capacity(C):
    E0=Counter(trans(g,z) for z in C for g in b0)
    E1=Counter(trans(g,z) for z in C for g in b1)
    H=sorted((g for g in E0.keys()|E1.keys() if sep(C,g,7)),key=lambda g:sorted(g))
    V=[add(g,F) for g in H]
    w=[max(min(6,E0[g]),min(3,E1[g])) for g in H]
    N=len(H); cb=bits(C); gb=[bits(g) for g in H]
    bans=[forbid(g,v,isolated=not E1[g]) for g,v in zip(H,V)]
    bb=[bits(x) for x in bans];fixed={}
    def fban(i,p):
        key=(i,p)
        if key not in fixed:
            b=forbid(H[i],V[i],contact=p)
            fixed[key]=(b,bits(b))
        return fixed[key]
    adj=[0]*N;reasons=Counter()
    for i,j in combinations(range(N),2):
        hit=V[i]&V[j]
        if not sep(H[i],H[j]) or len(hit)>1:
            reasons['separation_or_two_contacts']+=1;continue
        if hit:
            if not (E1[H[i]] and E1[H[j]]):
                reasons['isolated_contact']+=1;continue
            p=next(iter(hit));a,ab=fban(i,p);b,bb0=fban(j,p)
        else:
            a,ab=bans[i],bb[i];b,bb0=bans[j],bb[j]
        ban=ab|bb0
        if ban&(cb|gb[i]|gb[j]):
            z=point((ban&(cb|gb[i]|gb[j]))&-(ban&(cb|gb[i]|gb[j])))
            assert z in a|b and z in C|H[i]|H[j]
            reasons['selected_forbidden']+=1;continue
        e=erosion(ban)
        if e:
            p=point(e&-e)
            # Every rejected erosion edge has a directly checked literal witness.
            assert all((p[0]+x,p[1]+y) in a or (p[0]+x,p[1]+y) in b for x,y in F)
            reasons['uncovered_receiver']+=1;continue
        adj[i]|=1<<j;adj[j]|=1<<i
    edges=sum(a.bit_count() for a in adj)//2
    assert edges+sum(reasons.values())==N*(N-1)//2
    best=0;bestS=[];nodes=0
    def dfs(P,S,score):
        nonlocal best,bestS,nodes
        nodes+=1
        if score>best:best=score;bestS=S
        order=[];bounds=[];B=0;remaining=P
        while remaining:
            avail=remaining;group=[];mx=0
            while avail:
                i=max((j for j in range(N) if avail>>j&1),key=lambda j:w[j])
                b=1<<i;group.append(i);mx=max(mx,w[i])
                remaining^=b;avail&=~(adj[i]|b)
            assert all(not(adj[i]>>j&1) for i,j in combinations(group,2))
            assert w[group[0]]==mx
            B+=mx;order+=group;bounds += [B]*len(group)
        for i,b in reversed(list(zip(order,bounds))):
            if score+b<=best:return
            dfs(P&adj[i],S+[i],score+w[i])
            P^=1<<i
    dfs((1<<N)-1,[],0)
    assert sum(w[i] for i in bestS)==best and all(adj[i]>>j&1 for i,j in combinations(bestS,2))
    return {'placements':N,'edges':edges,'rejected':dict(reasons),'maximum_relaxed_weight':best,'nodes':nodes,
            'witness':[{'K':sorted(H[i]),'weight':w[i]} for i in bestS]}

def join_min(A,B):
    V=add(A,F);seen=set();m=999;arg=None
    for D in orient(B):
        # Align any literal pair of centers with displacement in [-5,5]^2.
        for a,b,d in product(A,D,product(range(-5,6),repeat=2)):
            g=trans(D,(a[0]-b[0]+d[0],a[1]-b[1]+d[1]))
            if g in seen or A&g:continue
            seen.add(g)
            n=len(V&add(g,F))
            if n<m:m=n;arg=g
    assert arg is not None
    return {'placements':len(seen),'min_overlap':m,'witness':sorted(arg)}

if __name__=='__main__':
    out={}
    for name,C,expected in [('single',frozenset({(0,0)}),4),('B5',BAR,16),('K',K,16)]:
        r=capacity(C)
        assert r['maximum_relaxed_weight']==expected
        out[name]=r;print(name,{k:v for k,v in r.items() if k!='witness'},flush=True)
    joins={}
    for n,A,B in [('B5-B5',BAR,BAR),('B5-K',BAR,K),('K-K',K,K)]:
        r=join_min(A,B);assert r['min_overlap']==4
        joins[n]=r;print(n,r,flush=True)
    # Exact reference phase upper for every actual K isometry/translation.
    R={19*i%101 for i in range(5)}
    phase=[max(sum((x+18*y-h)%101 in R for x,y in A) for h in range(101)) for A in orient(K)]
    assert sorted(phase)==[2,2,3,3]
    assert Q(101,5)*6-(36+13*6)>=Q(2,3)*6
    assert Q(101,5)-13>Q(2,3)
    for m in range(2,101):
        for q in range(m+1):
            if 4*m-3*q>=12:assert 4*(m-1)-q>=Q(8,3)*m
    prev=Q(83810,1704521)
    lower=1/(Q(101,5)+Q(4,29)*(1-Q(6,4*8670)))
    assert lower==Q(8381,170452)>prev
    out.update(status='PASS',joins=joins,reference_K_maxima=sorted(phase),unrestricted_lower=str(lower),
        gain_one_min_trees=21,gain_one_min_active_tiles=22,gain_one_min_additions=43,gain_one_min_deletions=44)
    Path('k6-joint-leaf-capacity.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
