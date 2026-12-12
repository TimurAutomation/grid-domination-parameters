"""Complete mixed-star proof: closed center footprint pays all large centers
and all but the analytically derived finite small-center complement.
Every actual short leaf contributes at most 15/30/46 new receivers
outside the closed square of a contacting center.
"""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as R
from collections import Counter
import runpy,hashlib,json
src=Path('atom-pairs.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='28a0e6568f2a3b7080852baf61e71c4d32e9da41fc485f5f25c10bcd54592c2d'
m=runpy.run_path(str(src))
F,add,dist,box,canon,local,alpha=(m[k] for k in ('F','add','dist','box','canon','local','alpha'))
def md(A,B):return min(dist(a,b) for a in A for b in B)
def short(P):return len(P)<=3 and canon(P)==tuple((i,i) for i in range(len(P)))
def placements(A):
    out=set()
    for l,s in product(range(1,4),(-1,1)):
        B=frozenset((i,s*i) for i in range(l))
        for dx,dy in {(a[0]-b[0]+x,a[1]-b[1]+y) for a in A for b in B for x,y in box(2) if max(abs(x),abs(y))==2}:
            C=add(B,{(dx,dy)})
            if md(A,C)==2:out.add(C)
    return sorted(out,key=lambda C:sorted(C))
S=frozenset({(0,0)})
p0=placements(S)
margins={}
for l in range(1,4):
    v=max(len(add(B,F)-box(3)) for B in p0 if len(B)==l)
    margins[l]=R(293*l,15)-v
assert margins=={1:R(68,15),2:R(136,15),3:R(189,15)}
def ax(A):return frozenset(z for z in A if any((z[0]+x,z[1]+y) in A for x,y in ((1,0),(-1,0),(0,1),(0,-1))))
def count(A,P):
    Z=add(ax(A),box(5))-add(P,box(2))
    N=len(add(Z,box(1)))//9
    for i,j in product(range(3),repeat=2):
        N=min(N,len({((x-i)//3,(y-j)//3) for x,y in Z}))
    return N
def ccap(A):
    return 16 if len(A)==5 and canon(A)==tuple((i,i) for i in range(5)) else 4*len(A)
# Canonicalize actual full subset and marked payer atom together, since N
# and B5 charge cap are conditioned on which atom receives singleton debts.
def canon_marked(P,A):
    rows=[]
    for f,s,t in product((0,1),(-1,1),(-1,1)):
        def tr(z):
            x,y=z
            return s*(y if f else x),t*(x if f else y)
        Q={tr(z) for z in P};H={tr(z) for z in A}
        x=min(z[0] for z in Q);y=min(z[1] for z in Q)
        rows.append((tuple(sorted((u-x,v-y) for u,v in Q)),tuple(sorted((u-x,v-y) for u,v in H))))
    return min(rows)
shapes={((0,0),)};res=set();meta=[]
for n in range(2,6):
    shapes={canon(set(A)|{z}) for A in shapes for z in add(A,box(1))-set(A)}
    for A0 in sorted(shapes):
        A=frozenset(A0)
        if short(A):continue
        base=alpha*n-len(add(A,box(3)))-R(ccap(A),6)-R(13*count(A,A),60)
        if base+2*margins[1]>=0:continue
        B=placements(A);N=len(B);adj=[0]*N;tri=[]
        for i,j in combinations(range(N),2):
            d=md(B[i],B[j])
            if d>=3:adj[i]|=1<<j
            if d==2:tri.append((i,j))
        def ids(M):
            while M:
                b=M&-M;M-=b;yield b.bit_length()-1
        st=Counter()
        def record(I,score,kind):
            if score>=0:return
            P=frozenset().union(A,*(B[i] for i in I))
            res.add(canon_marked(P,A));st[kind]+=1
        def walk(M,I,score):
            if score>=0:return
            if len(I)>=2:record(I,score,'star'+str(len(I)))
            for i in ids(M):walk(M&adj[i],I+(i,),score+margins[len(B[i])])
        walk((1<<N)-1,(),base)
        for i,j in tri:record((i,j),base+margins[len(B[i])]+margins[len(B[j])],'triangle')
        meta.append(dict(A=A0,base=str(base),placements=N,weak=dict(st)))
        print(meta[-1],flush=True)
rows=[]
for P0,A0 in sorted(res):
    P=frozenset(P0);A=frozenset(A0);N=count(A,P);cap=ccap(A)+4*(len(P)-len(A))
    cap=R(cap)+R(13*N,10)
    X,nodes,method=local(P,cap/len(P),1)
    rows.append(dict(P=P0,A=A0,paid=X is None,method=method,nodes=nodes,N=N,cap=str(cap),witness=X))
out=dict(status='COMPLETE',scope='all mixed stars and triangles with nonshort center, analytically derived finite small complement',margin={str(k):str(v) for k,v in margins.items()},meta=meta,finite_types=len(rows),summary=dict(Counter(r['method'] for r in rows)),paid=sum(r['paid'] for r in rows),residuals=[r for r in rows if not r['paid']],checked=rows)
assert len(rows)==1411 and out['paid']==1411 and out['summary']=={'intrinsic':1399,'search':12}
out['status']='PASS'
Path('k6-mixed-star-recomputed.json').write_text(json.dumps(out,indent=2)+'\n')
print('TOTAL',len(rows),out['paid'],out['summary'],flush=True)
