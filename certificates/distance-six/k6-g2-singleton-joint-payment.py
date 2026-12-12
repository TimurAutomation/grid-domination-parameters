"""Exact G2 singleton payment: actual joint leaf families and local connectivity.
Replays the geometric proof using integer rational costs, no solver.
"""
from pathlib import Path
import runpy,hashlib,json
from itertools import product,combinations
from math import lcm
from functools import lru_cache
from collections import Counter,defaultdict

src=Path(__file__).with_name('leaf-capacity.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='b0b2b592333ed9763b9cb9c5629931c46fbb10c634d688e20e13c5501805f8dc'
m=runpy.run_path(str(src))
F,K,L0,L1,b0,b1,add,dist,sep,orient=(m[k] for k in ('F','K','L0','L1','b0','b1','add','dist','sep','orient'))
O=(0,0)
def box(r):return frozenset(product(range(-r,r+1),repeat=2))
G=sorted(b0|b1,key=lambda A:sorted(A))
V=[add(g,F) for g in G]
W=81;MIN=-40
def bit(p):
    x,y=p
    assert -36<=x<=36 and -36<=y<=36
    return 1<<((y-MIN)*W+x-MIN)
def bits(A):return sum(bit(p) for p in A)
def erode(B):
    e=B
    for x,y in F:
        s=x+W*y;e&=(B>>s) if s>=0 else (B<<-s)
        if not e:return 0
    return e
@lru_cache(None)
def ban(g,p=None,isolated=False):
    v=add(g,F)
    return bits(z for z in add(v,F)-g if isolated or len(add({z},F)&v)>1 or (p is not None and add({z},F)&v!={p}))
B=[ban(g,isolated=g not in b1) for g in G]
P=[bits(g) for g in G]
adj=[0]*len(G)
root=bit(O)
for i,j in combinations(range(len(G)),2):
    hit=V[i]&V[j]
    if not sep(G[i],G[j],6) or len(hit)>1:continue
    if hit:
        if G[i] not in b1 or G[j] not in b1:continue
        p=next(iter(hit));bb=ban(G[i],p)|ban(G[j],p)
    else:bb=B[i]|B[j]
    if bb&(P[i]|P[j]|root) or erode(bb):continue
    adj[i]|=1<<j;adj[j]|=1<<i
assert len(G)==340 and sum(x.bit_count() for x in adj)//2==22226
Q=lcm(*range(1,26));incs=[Q//((j+1)*(j+2)) for j in range(24)]
assert all(Q%((j+1)*(j+2))==0 for j in range(24))
U=sorted(F);Z5=sorted(box(5)-box(2));Z6=sorted(box(6)-box(2))
def projection_data(Z):
    zb=bits(Z);zs=[bit(z) for z in Z]
    om=[tuple(i for i,p in enumerate(U) if p in add({z},F)) for z in Z]
    rec={}
    for i,z in enumerate(Z):
        for x,y in add({z},F):
            p=(y-MIN)*W+x-MIN;rec[p]=rec.get(p,0)|(1<<i)
    return zb,zs,om,rec
zb5,zs5,om5,rec5=projection_data(Z5)
zb6,zs6,om6,rec6=projection_data(Z6)
Broot=bits(box(2)-{O})
# Actual same-G5 sites at distance<=5 from the root must avoid all K-only blocks.
sep5=[bits(z for z in Z5 if not sep({z},g,7)) for g in G]
sep6=[sum(1<<i for i,z in enumerate(Z6) if not sep({z},g,7)) for g in G]
def projected(bb,zb,zs,rec):
    if erode(bb):return None
    allow=sum(1<<i for i,z in enumerate(zs) if not z&bb)
    C=set();e=erode(bb|zb)
    while e:
        b=e&-e;e-=b
        a=rec.get(b.bit_length()-1,0)&allow
        if not a:return None
        C.add(a)
    out=[]
    for a in sorted(C,key=lambda a:(a.bit_count(),a)):
        if not any(c&a==c for c in out):out.append(a)
    return tuple(out)
@lru_cache(None)
def test5(clauses,n):
    limit=Q*(144+5*n)//30
    assert 30*limit==Q*(144+5*n)
    counts=[0]*25;nodes=0
    def dfs(rem,score,S):
        nonlocal nodes
        nodes+=1
        if score>=limit:return None
        if not rem:return S
        c=min(rem,key=int.bit_count);opts=[]
        while c:
            b=c&-c;c-=b;i=b.bit_length()-1
            v=sum(incs[counts[t]] for t in om5[i])
            if score+v<limit:opts.append((v,i))
        for v,i in sorted(opts):
            b=1<<i
            for t in om5[i]:counts[t]+=1
            ans=dfs(tuple(c for c in rem if not c&b),score+v,S|b)
            for t in om5[i]:counts[t]-=1
            if ans is not None:return ans
        return None
    return dfs(clauses,0,0),nodes
def family(S):
    fixed={};selected=root;bb=Broot
    for i,j in combinations(S,2):
        hit=V[i]&V[j]
        if hit:
            assert len(hit)==1;p=next(iter(hit))
            for k in (i,j):
                if k in fixed and fixed[k]!=p:return None,'inconsistent_contact'
                fixed[k]=p
    for i in S:
        selected|=P[i];bb|=ban(G[i],fixed[i]) if i in fixed else B[i]
    if selected&bb:return None,'selected_ban'
    if erode(bb):return None,'uncovered'
    for i in S:bb|=sep5[i]
    if erode(bb):return None,'uncovered_cost_ban'
    return bb,'ok'
stats=defaultdict(Counter);residual=[]
def walk(mask,S):
    if S:
        n=len(S);st=stats[n];st['families']+=1
        bb,reason=family(S)
        if bb is None:st[reason]+=1
        else:
            clauses=projected(bb,zb5,zs5,rec5)
            if clauses is None:st['uncovered_projection']+=1
            else:
                ans,nodes=test5(clauses,n);st['nodes']+=nodes
                if ans is None:st['paid']+=1
                else:st['residual']+=1;residual.append(S)
    if len(S)==4:return
    while mask:
        b=mask&-mask;mask-=b;i=b.bit_length()-1
        walk(mask&adj[i],S+(i,))
walk((1<<len(G))-1,())
assert [stats[n]['families'] for n in range(1,5)]==[340,22226,116644,28738]
assert [stats[n]['residual'] for n in range(1,5)]==[68,218,0,0]
print('FAMILY',dict(stats),flush=True)
# Refine only the actual remaining candidates: all root overlap sites
# within radius6; count sites connected locally to root in actual G5.
inner=sum(1<<i for i,z in enumerate(Z6) if dist(z,O)<=5)
conn=[sum(1<<j for j,w in enumerate(Z6) if i!=j and dist(z,w)<=5) for i,z in enumerate(Z6)]
@lru_cache(None)
def closure(S):
    C=S&inner;new=C
    while new:
        b=new&-new;new-=b;i=b.bit_length()-1
        a=conn[i]&S&~C;C|=a;new|=a
    return C
@lru_cache(None)
def score(S):
    mm=[0]*25
    while S:
        b=S&-S;S-=b;i=b.bit_length()-1
        for j in om6[i]:mm[j]+=1
    return sum(Q*v//(v+1) for v in mm)
@lru_cache(None)
def test6(clauses,n,sepban):
    lim=Q*(144+5*n)//30;seen=set();nodes=0
    def dfs(rem,S):
        nonlocal nodes
        nodes+=1;C=closure(S)
        if C&sepban or score(C)>=lim:return None
        if not rem:return S
        if S in seen:return None
        seen.add(S);opts=None
        for c in rem:
            aa=[]
            while c:
                b=c&-c;c-=b;K=closure(S|b)
                if not K&sepban and score(K)<lim:aa.append((score(K),b))
            if not aa:return None
            if opts is None or len(aa)<len(opts):opts=aa
            if len(opts)==1:break
        for _,b in sorted(opts):
            ans=dfs(tuple(c for c in rem if not c&b),S|b)
            if ans is not None:return ans
        return None
    return dfs(clauses,0),nodes
ref=defaultdict(Counter);left=[]
for S in residual:
    n=len(S);r=ref[n];r['families']+=1
    bb,_=family(S);assert bb is not None
    sp=0
    for i in S:sp|=sep6[i]
    clauses=projected(bb,zb6,zs6,rec6)
    if clauses is None:r['impossible']+=1;continue
    ans,nodes=test6(clauses,n,sp);r['nodes']+=nodes
    if ans is None:r['paid']+=1
    else:
        r['residual']+=1
        left.append({'leaf_ids':S,'leaves':[sorted(G[i]) for i in S],
            'sites':[z for i,z in enumerate(Z6) if ans>>i&1],
            'connected':[z for i,z in enumerate(Z6) if closure(ans)>>i&1],
            'raw_scaled':score(closure(ans))})
assert [ref[n]['residual'] for n in (1,2)]==[36,58]
print('RADIUS6',dict(ref),flush=True)
# Separate direct exact necessary local receiver cover for singleton.
# A deficient singleton c<=2 must contain a nearby axial pair.
H=sorted(box(2)-{O})
cs=[]
for i,z in enumerate(Z5):
    h=sum(1<<j for j,p in enumerate(H) if p in add({z},F))
    if h:cs.append((z,h,om5[i]))
rows=[[i for i,c in enumerate(cs) if c[1]>>j&1] for j in range(len(H))]
assert len(cs)==96
def root_min(threshold,no_axis):
    lim=Q*threshold[0]//threshold[1]
    assert lim*threshold[1]==Q*threshold[0]
    best=lim;counts=[0]*25;nodes=0;seen=set();wit=None
    def dfs(rem,score,S):
        nonlocal best,nodes,wit
        nodes+=1
        if score>=best:return
        if not rem:best=score;wit=sorted(cs[i][0] for i in S);return
        if S in seen:return
        seen.add(S)
        def options(j):
            out=[]
            for i in rows[j]:
                z=cs[i][0]
                if no_axis and any(abs(z[0]-cs[k][0][0])+abs(z[1]-cs[k][0][1])==1 for k in S):continue
                v=sum(incs[counts[t]] for t in cs[i][2])
                if score+v<best:out.append((v,i))
            return out
        rr=min((options(j) for j in range(len(H)) if rem>>j&1),key=len)
        for v,i in sorted(rr):
            for t in cs[i][2]:counts[t]+=1
            dfs(rem&~cs[i][1],score+v,S|{i})
            for t in cs[i][2]:counts[t]-=1
    dfs((1<<len(H))-1,0,frozenset())
    return best,nodes,wit
lo,nn,wit=root_min((59,12),False)
assert lo==Q*59//12 and wit is None
# Literal equality witness.
A={(-5,-1),(5,-1),(-3,-1),(4,-1),(-4,-1)}
assert set(H)<=add(A,F)
assert sum(Q*sum(p in add({z},F) for z in A)//(1+sum(p in add({z},F) for z in A)) for p in U)==lo
la,na,wa=root_min((77,15),True)
assert la==Q*77//15 and wa is None
out={'status':'PASS','scale':Q,'families':dict(stats),'radius6':dict(ref),
     'residuals':left,'singleton_lower':'59/12','minimum_deficit_bound':'13/60',
     'no_axial_pair_lower':'77/15','local_nodes':[nn,na],'equality_witness':sorted(A)}
Path('k6-g2-singleton-joint-payment-recomputed.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
print('PASS',nn,na,flush=True)
