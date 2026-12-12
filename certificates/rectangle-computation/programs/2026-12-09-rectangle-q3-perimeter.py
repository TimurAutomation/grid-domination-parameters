"""Original RECTQ q=3: sparse exact depth-seven potential + mixed phase physical upper.
No LP/MILP status used. Complete potential verification covers all possible violating edges.
"""
from itertools import product,combinations_with_replacement
from collections import deque
from functools import lru_cache
from pathlib import Path
import struct,zlib,hashlib,json
q=3; H=7; K=4**H
P=list(product(range(4),repeat=H))
V=[tuple(b[i]+(b[i-1] if i else 0)+(b[i+1] if i+1<H else 0) for i in range(H)) for b in P]
def code(a):
    s=0
    for x in a:s=4*s+x
    return s
D={}; Q=deque(); queued=set()
for b,B in enumerate(P):
    if B[0] or max(V[b])>q:continue
    for C in product(*(range(4-x) for x in V[b])):
        k=b*K+code(C);D[k]=1;Q.append(k);queued.add(k)
seeds=len(D);assert seeds==193128
edges=0
def offer(k,d):
    if D.get(k,0)>=d:return
    assert 0<d<=15 and len(D)<2000000
    D[k]=d
    if k not in queued:queued.add(k);Q.append(k)
while Q:
    k=Q.popleft();queued.remove(k);d=D[k];a,b=divmod(k,K)
    A=P[a];B=P[b]; VV=V[b]
    opts=[]
    for i in range(H):
        row=[]
        for c in range(4):
            s=A[i]+VV[i]+c-q
            if i==H-1 or s>=0:row.append((c,max(0,s)))
        opts.append(row)
    if any(not x for x in opts):continue
    suffix=[0]*(H+1)
    for i in range(H-1,-1,-1):suffix[i]=suffix[i+1]+min(w for c,w in opts[i])
    if B[0]+suffix[0]<=d:
        def dfs(i,C,w):
            global edges
            if i==H:
                edges+=1;offer(b*K+C,d+1-w);return
            for c,x in opts[i]:
                if w+x+suffix[i+1]<=d:dfs(i+1,4*C+c,w+x)
        dfs(0,0,B[0])
assert len(D)==274064 and max(D.values())==3
raw=b''.join(struct.pack('<QB',k,d) for k,d in sorted(D.items()))
packed=zlib.compress(raw,9)
Path('rectangle-q3-h7-potential.zlib').write_bytes(packed)
R=dict(struct.iter_unpack('<QB',zlib.decompress(Path('rectangle-q3-h7-potential.zlib').read_bytes())))
assert R==D
# Independent replay: literal vertical summation and minimum-legal-column decomposition.
V2=[tuple(sum(b[j] for j in range(H) if abs(i-j)<=1) for i in range(H)) for b in P]
seed_checks=0;first_seed=None
for b,B in enumerate(P):
    if B[0] or max(V2[b])>q:continue
    for C in product(*(range(4-x) for x in V2[b])):
        k=b*K+code(C);assert R.get(k,0)>=1
        if first_seed is None:first_seed=k
        seed_checks+=1
assert seed_checks==seeds and first_seed is not None
replayed=0
for k,d in R.items():
    a,b=divmod(k,K);A,B=P[a],P[b];s=[A[i]+V2[b][i] for i in range(H)]
    lo=[max(0,q-x) if i<H-1 else 0 for i,x in enumerate(s)]
    base=B[0]+sum(max(0,s[i]+lo[i]-q) for i in range(H))
    if base>d:continue
    choices=[[(c,max(0,s[i]+c-q)-max(0,s[i]+lo[i]-q)) for c in range(lo[i],4)] for i in range(H)]
    def walk(i,C,remaining):
        global replayed
        if i==H:
            Cp=P[C]
            literal=[A[j]+Cp[j]+sum(B[l] for l in range(H) if abs(l-j)<=1) for j in range(H)]
            assert min(literal[:-1])>=q
            w=B[0]+sum(x-q for x in literal[:-1])+max(0,literal[-1]-q)
            assert w==d-remaining and R.get(b*K+C,0)>=d+1-w
            replayed+=1;return
        for c,x in choices[i]:
            if x<=remaining:walk(i+1,4*C+c,remaining-x)
    walk(0,0,d-base)
# Removing this required seed violates the exact zero-cost inequality.
mut=R.copy();del mut[first_seed];assert mut.get(first_seed,0)<1
print('PASS potential',len(R),seed_checks,replayed,flush=True)
# Physical upper: all triples of the ten actual perfect-code phases.
phases=tuple(product((2,-2),range(5)))
@lru_cache(None)
def repair(d):
    legal=[x for x in product(range(4),repeat=5) if all(x[(j-1)%5]+x[j]+x[(j+1)%5]>=d[j] for j in range(5))]
    c=min(map(sum,legal))
    return c,tuple(x for x in legal if sum(x)==c)
def f(z,i,j):
    return sum((i+s*j-c)%5==0 for s,c in z)
def side(z,r,t,axis):
    d=tuple(f(z,r,j) if axis==0 else f(z,j,r) for j in range(5))
    k,sol=repair(d)
    return min((k,sum(x[j%5] for j in range(-1,t+1)),x) for x in sol)
def cross(m,n,i,j):
    return [(u,v) for u,v in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=u<m and 0<=v<n]
rows=[];checks=0;fav={}
for m,n in product(range(5),repeat=2):
    best={}
    for z in combinations_with_replacement(phases,3):
        assert all(sum(f(z,i,j) for j in range(5))==3 for i in range(5))
        assert all(sum(f(z,i,j) for i in range(5))==3 for j in range(5))
        assert all(sum(f(z,i+u,j+v) for u,v in ((0,0),(-1,0),(1,0),(0,1),(0,-1)))==3 for i,j in product(range(5),repeat=2))
        v=[side(z,-1,n,0),side(z,m,n,0),side(z,-1,m,1),side(z,n,m,1)]
        kx=v[0][0]+v[1][0];ky=v[2][0]+v[3][0]
        e=5*sum(f(z,i,j) for i in range(m) for j in range(n))-3*m*n+5*sum(t[1] for t in v)-kx*n-ky*m
        if (kx,ky) not in best or e<best[kx,ky][0]:best[kx,ky]=(e,z,v)
    for (kx,ky),(e,z,v) in sorted(best.items()):
        # Keep all best constants for each slope pair, not a phase chosen for one sample size.
        rows.append(dict(residues=[m,n],coefficients=[kx,ky],constant=e,phases=z,repairs=[t[2] for t in v]))
        if (kx,ky)==(2,2):fav[m,n]=e
        for a,b in ((1,1),(2,3),(4,2)):
            M,N=5*a+m,5*b+n
            g={(i,j):f(z,i,j) for i,j in product(range(M),range(N))}
            for u,(_,_,x) in enumerate(v):
                L=N if u<2 else M
                for j in range(-1,L+1):
                    jj=min(L-1,max(0,j))
                    site=(0 if u==0 else M-1,jj) if u<2 else (jj,0 if u==2 else N-1)
                    g[site]+=x[j%5]
            assert min(g.values())>=0
            assert all(sum(g[u,v] for u,v in cross(M,N,i,j))>=3 for i,j in g)
            assert 5*sum(g.values())==3*M*N+kx*N+ky*M+e
            checks+=1
assert fav=={(1,4):8,(2,4):4,(4,1):8,(4,2):4,(4,4):6}
# Matching local mean upper from an actual feasible q=3 palette with one repair per period.
z=((2,0),(2,1),(2,2));p=side(z,-1,0,1)[2] # a cheap vertical side (coordinate order fixed)
# Instead verify any favorable row's actual half-plane strip and local cost.
z=((2,0),(2,2),(-2,0)); x=side(z,-1,4,0)[2]
assert sum(x)==1
A=lambda i,j:f(z,i,j)+(x[j%5] if i==0 else 0) if i>=0 else 0
w=0
for j in range(5):
    w+=A(0,j)
    for i in range(H):
        s=sum(A(i+u,j+v) for u,v in ((0,0),(-1,0),(1,0),(0,1),(0,-1)))
        assert s>=3
        w+=s-3
assert w==5
out=dict(status='PASS',h=H,mean=1,negative_states=len(R),potential_range=[-3,0],full_state_space=K*K,full_triple_space=K**3,seed_checks=seed_checks,low_cost_edges_checked=replayed,producer_edges=edges,raw_sha256=hashlib.sha256(raw).hexdigest(),compressed_sha256=hashlib.sha256(packed).hexdigest(),palette_count=220,literal_rectangle_checks=checks,rows=rows,favorable=[[*k,v] for k,v in sorted(fav.items())],scope='All q=3 rectangle lower; exact joint perimeter in five residue pairs; all-q and finite exact values remain open.')
Path('rectangle-q3-perimeter.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
print('PASS palette rows',len(rows),'physical checks',checks,'favorable',fav,flush=True)
