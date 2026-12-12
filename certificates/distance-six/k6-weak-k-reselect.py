"""K6: existential charge selection with all vulnerable-K and B5 caps at once.
Exact necessary object-cover search: a surviving relaxation is not a cover.
"""
from pathlib import Path
import runpy,hashlib,json
from itertools import product
from functools import lru_cache
from collections import Counter
src=Path(__file__).with_name('leaf-capacity.py')
data=Path(__file__).with_name('k6-weak-k-joint-contact.json')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='b0b2b592333ed9763b9cb9c5629931c46fbb10c634d688e20e13c5501805f8dc'
assert hashlib.sha256(data.read_bytes()).hexdigest()=='d2ba6ad0807ecb2e9573e4ade86018c5be975b2dccd485f6faf57362c0446bc0'
m=runpy.run_path(str(src))
F,K,BAR,L0,L1,add,dist,sep,orient=(m[k] for k in ('F','K','BAR','L0','L1','add','dist','sep','orient'))
def box(r):return frozenset(product(range(-r,r+1),repeat=2))
def trans(A,z):return add(A,{z})
def tr(p,f,s,t):
    x,y=p
    return (s*(y if f else x),t*(x if f else y))
# Exact wide physical bit geometry; avoid boundary wrap in shifts.
WIDTH=161;MIN=-80
def bit(p):
    x,y=p;assert MIN+5<=x<=MIN+WIDTH-6 and MIN+5<=y<=MIN+WIDTH-6,p
    return 1<<((y-MIN)*WIDTH+x-MIN)
def bits(A):return sum(bit(z) for z in A)
def erosion(B):
    e=B
    for x,y in F:
        d=x+WIDTH*y;e&=(B>>d) if d>=0 else (B<<-d)
        if not e:return 0
    return e
@lru_cache(None)
def fp(A):return add(A,F)
@lru_cache(None)
def bn(A,r):return add(A,box(r))-A
def rootban(contact=None,isolated=False):
    return bits(z for z in add(UK,F)-K if isolated or len(fp(frozenset({z}))&UK)>1 or (contact is not None and fp(frozenset({z}))&UK!={contact}))
UK=fp(K)
rows=json.loads(data.read_bytes())['rows']
bank=set()
for r in rows:
    if r['result']!='relaxed_only':continue
    z=tuple(r['contacts'][0]);q=r['adaptive_cap']
    for f,s,t in product((0,1),(-1,1),(-1,1)):
        G=frozenset(tr(a,f,s,t) for a in K);v=tr(z,f,s,t)
        # Normalize full physical group and its actual unique contact together.
        x=min(a[0] for a in G);y=min(a[1] for a in G)
        bank.add((trans(G,(-x,-y)),(v[0]-x,v[1]-y),q))
assert len(bank)==128
def solve(L,iso,d):
    L=sorted(L);eligible=frozenset(z for z in add(L,F) if sep({z},K,7))
    B0=rootban(isolated=iso);root=bits(K)
    objects={}
    # (covered group, mandatory selected set, forbidden set, cost, root contact, type)
    def put(A,P,B,c,tag,contact=None):
        h=sum(1<<j for j,p in enumerate(L) if p in fp(A))
        if not h:return
        pb=bits(P);bb=bits(B)
        rban=rootban(contact,iso)
        if pb&(rban|bb) or root&bb or erosion(rban|bb):return
        objects[(A,P,tag)]=(A,P,pb,bb,c,h,contact,tag)
    # Whole actual small G5 shapes; contact with root only if K and at most one.
    for T in orient(BAR)|orient(K):
        for z in add(L,F):
            for a in T:
                G=trans(T,(z[0]-a[0],z[1]-a[1]))
                if not sep(G,K,6):continue
                h=fp(G)&UK
                if len(h)>1 or (h and (iso or T in orient(BAR))):continue
                put(G,G,bn(G,5),0,'small',next(iter(h),None))
    # Every eligible actual ordinary center; actual special groups may be
    # represented as singleton too, at higher cost, a harmless relaxation.
    for z in eligible:put(frozenset({z}),frozenset({z}),frozenset(),1,'site')
    # B5 cap3 applies for every actual whole king B5 in a big G5.
    # Only groups with >=4 eligible sites need a discounted object.
    if iso:
        for T in orient(BAR):
            for z in eligible:
                for a in T:
                    G=trans(T,(z[0]-a[0],z[1]-a[1]))
                    if len(G&eligible)<=3 or not sep(G,K,7):continue
                    put(G,G,bn(G,1),3,'B5')
    # Vulnerable K: full group, known unique exterior contact v.
    # Discount only when the actual eligible cardinality exceeds cap q.
    seen=set()
    for T,z,q in sorted(bank,key=lambda t:(sorted(t[0]),t[1],t[2])):
        for e in eligible:
            for a in T:
                shift=(e[0]-a[0],e[1]-a[1]);G=trans(T,shift)
                if len(G&eligible)<=q:continue
                v=(z[0]+shift[0],z[1]+shift[1])
                key=G,v,q
                if key in seen:continue
                seen.add(key)
                if not sep(G|{v},K,7):continue
                put(G,G|{v},bn(G,5)-{v},q,'weakK')
    O=sorted(objects.values(),key=lambda o:(o[4],o[7],sorted(o[0]),sorted(o[1])))
    N=len(O);counts=Counter(o[7] for o in O)
    print('BANK',iso,counts,flush=True)
    # Every selected object's actual known sites and actual bans compatible.
    # Root one-contact status must be consistent across selected objects.
    hits=[sum(1<<i for i,o in enumerate(O) if o[5]>>j&1) for j in range(len(L))]
    forbid=[0]*N
    for i,(_,_,pb,bb,c,h,ct,tag) in enumerate(O):
        forbid[i]|=1<<i
        for j in range(i):
            _,_,pb1,bb1,c1,h1,ct1,tag1=O[j]
            if bb&pb1 or bb1&pb or (ct is not None and ct1 is not None and ct!=ct1):
                forbid[i]|=1<<j;forbid[j]|=1<<i
    afford=[sum(1<<i for i,o in enumerate(O) if o[4]<=b) for b in range(d)]
    seen=set();nodes=0
    def dfs(M,R,b,B,S,ct):
        nonlocal nodes
        nodes+=1
        if not R:return ()
        M&=afford[b]
        key=(M,R,b,B,S,ct)
        if key in seen:return None
        seen.add(key)
        rr=min((M&hits[j] for j in range(len(L)) if R>>j&1),key=int.bit_count)
        while rr:
            v=rr&-rr;rr-=v;i=v.bit_length()-1
            A,P,pb,bb,c,h,p,tag=O[i]
            nct=p if p is not None else ct
            if ct is not None and p is not None and ct!=p:continue
            BB=B|bb|rootban(nct,iso);SS=S|pb
            if BB&SS or erosion(BB):continue
            ans=dfs(M&~forbid[i],R&~h,b-c,BB,SS,nct)
            if ans is not None:return (i,)+ans
        return None
    ans=dfs((1<<N)-1,(1<<len(L))-1,d-1,B0,root,None)
    witness=None if ans is None else [dict(group=sorted(O[i][0]),selected=sorted(O[i][1]),cost=O[i][4],tag=O[i][7],contact=O[i][6]) for i in ans]
    if ans is not None:
        assert sum(O[i][4] for i in ans)<=d-1
        assert set(L)<=set().union(*(fp(O[i][0]) for i in ans))
    print('RESULT',iso,'nodes',nodes,'relaxed feasible',ans is not None,witness,flush=True)
    return dict(isolated=iso,demand=d,objects=dict(counts),nodes=nodes,feasible=ans is not None,witness=witness)
out=[solve(L1,False,3),solve(L0,True,6)]
assert all(not r['feasible'] for r in out)
assert [r['objects'] for r in out]==[{'small':19,'site':68,'weakK':84},{'small':11,'site':74,'B5':4,'weakK':68}]
assert [r['nodes'] for r in out]==[394,14684]
Path('k6-weak-k-reselect-recomputed.json').write_text(json.dumps(dict(status='PASS',rows=out),indent=2)+'\n')
