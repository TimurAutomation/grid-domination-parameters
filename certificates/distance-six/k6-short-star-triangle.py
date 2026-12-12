"""Complete short-atom matching-star/triangle domain.
No ambient G2 size cap: maximum matching decomposition into stars/triangles.
Only whole king atom membership is used, not whole G2 membership.
"""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import runpy,hashlib,json
src=Path('atom-pairs.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='28a0e6568f2a3b7080852baf61e71c4d32e9da41fc485f5f25c10bcd54592c2d'
m=runpy.run_path(str(src))
F,add,dist,box,canon,local=(m[k] for k in ('F','add','dist','box','canon','local'))
def md(A,B):return min(dist(a,b) for a in A for b in B)
def bits(A):
    assert all(-12<=x<=12 and -12<=y<=12 for x,y in A)
    return sum(1<<((y+12)*25+x+12) for x,y in A)
def ids(M):
    while M:
        b=M&-M;M-=b;yield b.bit_length()-1
banks={};stats=[]
for n in range(1,4):
    A=frozenset((i,i) for i in range(n));P=set()
    for l,s in product(range(1,4),(-1,1)):
        B=frozenset((i,s*i) for i in range(l))
        for dx,dy in {(a[0]-b[0]+x,a[1]-b[1]+y) for a in A for b in B for x,y in box(2) if max(abs(x),abs(y))==2}:
            C=add(B,{(dx,dy)})
            if md(A,C)==2:P.add(C)
    B=sorted(P,key=lambda C:sorted(C))
    V=[bits(add(C,F)) for C in B]
    N=len(B);adj=[0]*N;tri=[]
    for i,j in combinations(range(N),2):
        d=md(B[i],B[j])
        if d>=3:adj[i]|=1<<j
        if d==2:tri.append((i,j))
    st=Counter();weak=Counter()
    def record(S,V,ns,kind):
        st[kind]+=1
        if 15*V.bit_count()>293*ns:
            weak[kind]+=1
            P=frozenset().union(A,*(B[i] for i in S))
            key=canon(P)
            banks.setdefault(key,set()).add(kind)
    def walk(M,S,V,ns):
        if len(S)>=2:record(S,V,ns,'star'+str(len(S)))
        for i in ids(M):walk(M&adj[i],S+(i,),V|Bv[i],ns+len(B[i]))
    Bv=V;v0=bits(add(A,F))
    walk((1<<N)-1,(),v0,n)
    for i,j in tri:record((i,j),v0|V[i]|V[j],n+len(B[i])+len(B[j]),'triangle')
    stats.append(dict(center=n,placements=N,counts=dict(st),weak=dict(weak)))
    print(stats[-1],flush=True)
rows=[]
for j,(P,kinds) in enumerate(sorted(banks.items())):
    w,nodes,method=local(frozenset(P),4,1)
    rows.append(dict(P=P,kinds=sorted(kinds),nodes=nodes,method=method,paid=w is None,witness=w))
    if j%100==0:print('weak orbit',j,'/',len(banks),'remaining',sum(not r['paid'] for r in rows),flush=True)
out=dict(status='COMPLETE',scope='all short stars with >=2 independent leaves and all short triangles',stats=stats,weak_orbits=len(banks),paid=sum(r['paid'] for r in rows),residuals=[r for r in rows if not r['paid']],checked=rows)
assert len(banks)==218 and out['paid']==207 and len(out['residuals'])==11
assert sum(sum(s['counts'].values()) for s in stats)==1173323
out['status']='PASS'
Path('k6-short-star-triangle-recomputed.json').write_text(json.dumps(out,indent=2)+'\n')
print('TOTAL',len(banks),out['paid'],len(out['residuals']),flush=True)
