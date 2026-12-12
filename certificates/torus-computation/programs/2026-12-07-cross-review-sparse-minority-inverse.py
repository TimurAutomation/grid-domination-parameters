"""Exact sparse opposite-color tower reconstruction from an actual clean-cross signal.
No full-torus allocation. Independent finite binary enumeration and literal controls.
"""
from collections import Counter,defaultdict
from itertools import product,combinations
from math import isqrt
import random

def N(v,m,n):
    x,y=v
    return {((x+1)%m,y),((x-1)%m,y),(x,(y+1)%n),(x,(y-1)%n)}
def D2(v,m,n):
    x,y=v
    return {((x+a)%m,(y+b)%n) for a,b in product(range(-2,3),repeat=2) if abs(a)+abs(b)==2}
def signal(T,m,n):
    return dict(Counter(u for v in T for u in N(v,m,n)))
def inverse(m,n,A,parity):
    # A is the positive part of s on the zero-background parity.
    assert m>=6 and n>=6 and m%2==n%2==0 and parity in (0,1)
    if any(not (0<=x<m and 0<=y<n and (x+y)%2==parity and type(z)==int and 1<=z<=4)
           for (x,y),z in A.items()):return None,"range"
    rows=defaultdict(dict)
    for (x,y),z in A.items():rows[y][x]=z
    if len(rows)==n:return None,"NO_CLEAN_ROW"
    y0=next(y for y in range(len(rows)+1) if y not in rows)
    # Work in independent cyclic runs, with two forced zero B boundary rows.
    ys=sorted((y-y0)%n for y in rows)
    runs=[]
    for y in ys:
        if not runs or runs[-1][-1]+1!=y:runs.append([y])
        else:runs[-1].append(y)
    T=set()
    for R in runs:
        prev=set();cur=set()
        for y in R:
            data=rows[(y+y0)%n]
            left={(x-1)%m for x in cur};right={(x+1)%m for x in cur}
            keys=set(data)|prev|left|right;nxt=set()
            for x in keys:
                z=data.get(x,0)-(x in prev)-(x in left)-(x in right)
                if z not in (0,1):return None,"binary-recurrence"
                if z:nxt.add(x)
            # Every B tower has a neighbor on each of three consecutive A-signal rows.
            if y>=R[-1]-1 and nxt:return None,"zero-boundary"
            T.update((x,(y+y0+1)%n) for x in nxt)
            prev,cur=cur,nxt
    assert all((x+y)%2!=parity for x,y in T)
    assert signal(T,m,n)==A
    return T,"PASS"

def filter_field(m,n,A,holes,parity):
    T,why=inverse(m,n,A,parity)
    if T is None:return None,why
    if any(v not in T and len(D2(v,m,n)&T)<2 for v in holes):
        return None,"original-B-hole"
    return T,"PASS"

def support_lower(K):
    r=isqrt(4*K)
    return K+r+(r*r<4*K)+1 if K else 0

def brute(m,n,A,p):
    # Independent exhaustive enumeration of all allowed centers.
    cand=[v for v in product(range(m),range(n)) if sum(v)%2!=p and N(v,m,n)<=set(A)]
    assert len(cand)<=16
    out=[]
    for mask in range(1<<len(cand)):
        T={v for j,v in enumerate(cand) if mask>>j&1}
        if signal(T,m,n)==A:out.append(T)
    assert len(out)<=1
    return out[0] if out else None
def controls():
    rng=random.Random(271204)
    positive=negative=holes_rejected=0
    for m,n in [(6,6),(6,8),(8,6),(8,8),(10,8)]:
        for p in (0,1):
            # Leave row zero; restrict real B centers away from row and both neighbors.
            C=[v for v in product(range(m),range(2,n-1)) if sum(v)%2!=p]
            for i in range(25):
                T=set(rng.sample(C,rng.randrange(min(6,len(C))+1)))
                A=signal(T,m,n)
                variants=[A]
                z=A.copy()
                v=rng.choice([v for v in product(range(m),range(1,n)) if sum(v)%2==p])
                z[v]=(z.get(v,0)+1)%5
                if not z[v]:del z[v]
                variants.append(z)
                for S in variants:
                    B,why=inverse(m,n,S,p);W=brute(m,n,S,p)
                    assert B==W,(m,n,p,S,B,W,why)
                    if B is None:negative+=1;continue
                    positive+=1
                    # Check all B holes individually against literal distance-two.
                    for u in product(range(m),range(n)):
                        if sum(u)%2==p:continue
                        b,w=filter_field(m,n,S,{u},p)
                        assert (b is not None)==(u in B or len(D2(u,m,n)&B)>=2)
                        holes_rejected+=b is None
    # 5 arbitrary towers may be disconnected. Test complete lifted 5-point
    # subsets in 4x4 rotated window; verify expansion in physical coordinates.
    count=0;minsize=100
    for Q in combinations(list(product(range(4),repeat=2)),5):
        T={(x+y,x-y) for x,y in Q}
        U={(x+a,y+b) for x,y in T for a,b in ((1,0),(-1,0),(0,1),(0,-1))}
        assert len(U)>=support_lower(5)
        minsize=min(minsize,len(U));count+=1
    assert minsize==11
    # Sparse million-sized torus, wrapped support, both signal parities.
    m,n=1000002,1000006
    for p in (0,1):
        T={(x%m,y%n) for x,y in [(0,0),(2,0),(1,1),(-1,-1),(0,-2)] if (x+y)%2!=p}
        T|={((x+1)%m,(y+1)%n) for x,y in [(4,3),(5,4)] if (x+y)%2!=p}
        if not T:T={(p^1,0)}
        A=signal(T,m,n);B,why=inverse(m,n,A,p);assert B==T,(p,T,B,why)
        z=A.copy();v=(100,100+p);z[v]=1
        assert inverse(m,n,z,p)[0] is None
    actual=0
    for m,n in [(12,14),(14,18),(22,30)]:
        V=set(product(range(m),range(n)))
        for p in (0,1):
            b=(1-p,0)
            for minority in [{b},{((b[0]+2)%m,0),((b[0]-2)%m,0)}]:
                majority={v for v in V if sum(v)%2==p}-N(b,m,n)
                T=majority|minority
                assert all(v in T or N(v,m,n)&T or len(D2(v,m,n)&T)>=2 for v in V)
                A=signal(minority,m,n)
                holes={v for v in V if sum(v)%2!=p and not N(v,m,n)&majority}
                assert b in holes
                assert filter_field(m,n,A,holes,p)[0]==minority
                actual+=1
    print("PASS",actual,"literal actual mixed covers with a selected or two-witness B hole")
    print("PASS independent sparse/binary comparisons",positive+negative,"positive",positive,"negative",negative,"literal rejected B-hole controls",holes_rejected)
    print("PASS five-tower expansion",count,"min",minsize,"million-size sparse positive/negative, both parities")
if __name__=="__main__":controls()
