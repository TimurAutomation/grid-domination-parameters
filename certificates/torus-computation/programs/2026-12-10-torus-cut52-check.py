"""exact targeted perimeter-52 component replay, no numerical optimizer."""
from itertools import product,combinations
from functools import lru_cache
from collections import Counter
from pathlib import Path
import subprocess,tempfile,json
ROOT=Path(__file__).resolve().parent
N=((1,0),(-1,0),(0,1),(0,-1))
D=((2,0),(-2,0),(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1))
def nb(v,ds=N):return {(v[0]+x,v[1]+y) for x,y in ds}
def union(B,ds=N):return set().union(*(nb(v,ds) for v in B))
def canon(B,H=None):
    out=[]
    for sw,s,t in product((False,True),(-1,1),(-1,1)):
        def xf(v):
            x,y=v;return s*(y if sw else x),t*(x if sw else y)
        A=set(map(xf,B));u=min(x for x,y in A);v=min(y for x,y in A)
        b=tuple(sorted((x-u,y-v) for x,y in A))
        out.append(b if H is None else (b,tuple(sorted((x-u,y-v) for x,y in map(xf,H)))))
    return min(out)
def solve(B,H,E):
    NB=union(B);F=union(H)
    # Mandatory nonholes in N(N(B)) outside actual component; forbidden A receivers.
    R=[[frozenset([a]) for a in nb(z)-F] for z in union(NB)-H]
    R += [[frozenset(a) for a in combinations(sorted(nb(z,D)-F),2)] for z in F-NB]
    if any(not opts for opts in R):return False,0
    A=sorted(set().union(*(set().union(*o) for o in R)))
    ix={a:i for i,a in enumerate(A)}
    Z=sorted(union(A));zi={z:i for i,z in enumerate(Z)}
    bs=[sum(1<<zi[z] for z in nb(a)) for a in A]
    rows=sorted(set(tuple(sorted(sum(1<<ix[a] for a in o) for o in row)) for row in R))
    nodes=0
    @lru_cache(None)
    def visit(x,seen,cost):
        nonlocal nodes
        nodes+=1
        best=None
        for row in rows:
            if any(x&o==o for o in row):continue
            cand=set()
            for o in row:
                add=o&~x;new=seen;kk=cost
                while add:
                    t=add&-add;add-=t;i=t.bit_length()-1
                    kk+=(new&bs[i]).bit_count();new|=bs[i]
                if kk<=E:cand.add((x|o,new,kk))
            if not cand:return False
            if best is None or len(cand)<len(best):best=cand
            if len(best)==1:break
        return best is None or any(visit(*z) for z in sorted(best,key=lambda y:(y[2],y[0])))
    ans=visit(0,0,0)
    return ans,nodes
def eligible(B,w=None,l=None):
    return B|{z for z in union(B,D) if (w is None or 0<=z[0]<w and 0<=z[1]<l) and len(nb(z,D)&B)>=2}
def cut(B,H):
    S=H|union(B)
    return sum(len(nb(v)-S) for v in S)
with tempfile.TemporaryDirectory(prefix='torus-cut52-') as tmp:
    exe=Path(tmp)/'shape.exe'
    subprocess.run(['rustc','--edition=2021','-O',str(ROOT/'2026-12-10-torus-cut52-shape.rs'),'-o',str(exe)],check=True,timeout=60)
    p=subprocess.run([str(exe)],capture_output=True,text=True,check=True,timeout=80)
    lines=p.stdout.splitlines()
assert lines[-1]=='PASS 14060'
stats=Counter();classes={};seen=set();by_box={}
for line in lines:
    if line.startswith('RESULT '):
        _,w,l,p,minimum,count=line.split();by_box[tuple(map(int,(w,l,p)))]=(int(minimum),int(count));continue
    if not line.startswith('SHAPE '):continue
    _,w,l,p,body=line.split();w,l,p=map(int,(w,l,p))
    B=set(tuple(map(int,z.split(','))) for z in body.strip(';').split(';'))
    assert B and all(0<x<w-1 and 0<y<l-1 and (x+y)%2==p for x,y in B)
    key=(w,l,p,tuple(sorted(B)));assert key not in seen;seen.add(key)
    U=eligible(B,w,l);k=len(B)
    assert 4*k-1<=len(U)<=4*k+1
    stats['B_words']+=1
    for drop in range(len(U)-4*k+2):
        for X in combinations(sorted(U),drop):
            H=U-set(X);waste=4*k-len(H);c=cut(B,H);stats['hole_words']+=1
            if c>52:stats['cutbad']+=1;continue
            key=canon(B,H);old=classes.setdefault(key,(waste,c));assert old==(waste,c)
assert len(by_box)==22 and sum(v[1] for v in by_box.values())==14060
assert dict(stats)=={'B_words':14060,'hole_words':25214,'cutbad':16740}
assert len(classes)==202
details=[];totalnodes=0
for (B,H),(w,c) in sorted(classes.items()):
    ok,n=solve(set(B),set(H),4-w);assert not ok,(B,H,w,c)
    totalnodes+=n
    details.append(dict(B=B,H=H,waste=w,cut=c,cap=4-w,nodes=n))
# For r2 with w_large=0, C_small<=18, w_small=2, and isolated excess rows,
# all k=2,3 connected actual minority shapes. Local footprint sees no overlap.
shapes={((0,0),)};small=[];controls={}
for k in (2,3):
    sh=set()
    for B in shapes:
        for x,y in B:
            for dx,dy in product(range(-4,5),repeat=2):
                v=(x+dx,y+dy)
                if 0<abs(dx)+abs(dy)<=4 and (dx+dy)%2==0 and v not in B:sh.add(canon(B+(v,)))
    shapes=sh;controls[k]=len(shapes)
    for C in sorted(shapes):
        B=set(C);U=eligible(B)
        for hs in combinations(sorted(U),4*k-2):
            H=set(hs);c=cut(B,H)
            if c>18:continue
            ok,n=solve(B,H,0);assert not ok
            small.append(dict(B=C,H=hs,cut=c,nodes=n))
assert controls=={2:5,3:31} and len(small)==1 and small[0]['cut']==16
# Reused necessary component budget and mark gaps arithmetic.
for a in range(27,1000,2):
    assert 54+12+12>72
    assert 72-54==18
    assert 32+3*(a+1)<4*a+12 and a+9-32>=4
payload=dict(status='PASS',scope='actual components C<=52, waste<=1, E<=4-waste; r3 excluded; r2 small C<=18 and w_large<=-1 for odd a>=27',**stats,canonical_shapes=len(classes),local_nodes=totalnodes,small_shape_counts=controls,small_candidates=small,boxes=[dict(width=k[0],length=k[1],parity=k[2],minimum=v[0],words=v[1]) for k,v in sorted(by_box.items())],details=details)
out=ROOT/'2026-12-10-torus-cut52-certificate.json'
data=(json.dumps(payload,separators=(',',':'),sort_keys=True)+'\n').encode()
if out.exists():assert out.read_bytes()==data
else:
    with out.open('xb') as f:f.write(data)
print(json.dumps({k:v for k,v in payload.items() if k not in ('boxes','details')},indent=2))
