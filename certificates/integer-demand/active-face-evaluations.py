"""Exact all-demand positive-inverse law, with three complete original rectangles.
No floating optimizer or q-specific covering optimization."""
from pathlib import Path
from math import gcd,lcm,ceil
from itertools import product
from fractions import Fraction
import heapq,json
import numpy as np
import sympy as sp

def solve(m,n):
    N=m*n
    # column-major order, literal physical grid
    A=np.array([[int(abs(i//m-j//m)+abs(i%m-j%m)<=1)for j in range(N)]for i in range(N)],dtype=np.int64)
    V=sp.eye(m)+sp.Matrix(m,m,lambda i,j:int(abs(i-j)==1))
    P=[sp.zeros(m),sp.eye(m)]
    for _ in range(n):P.append(-V*P[-1]-P[-2])
    M=P[n+1];D=abs(int(M.det()));inv=M.inv()
    R=np.array((D*inv*sp.Matrix.hstack(*P[n:0:-1])).tolist(),dtype=np.int64)%D
    # Boundary recurrence yields the full inverse, certified independently below.
    U=sp.zeros(m,N);B=-inv*sp.Matrix.hstack(*P[n:0:-1]);XX=[]
    for j in range(n):
        XX.append(B);rhs=sp.zeros(m,N);rhs[:,j*m:(j+1)*m]=sp.eye(m)
        U,B=B,rhs-V*B-U
    assert B==sp.zeros(m,N)
    X=sp.Matrix.vstack(*XX)*D
    assert all(v.q==1 for v in X)
    X=np.array(X.tolist(),dtype=np.int64)
    assert np.array_equal(A@X,D*np.eye(N,dtype=np.int64))
    assert np.all((R@A)%D==0)
    Y=X.sum(axis=1);assert min(Y)>0
    d=D//gcd(D,*map(int,Y));W=Y//(D//d);S=int(W.sum())
    assert np.all(A@W==d) # simultaneous rational primal and dual
    zero=(0,)*m
    gens=[tuple(map(int,(-R[:,i])%D))for i in range(N)]
    weights=list(map(int,W))
    def add(a,b):return tuple((x+y)%D for x,y in zip(a,b))
    def sub(a,b):return tuple((x-y)%D for x,y in zip(a,b))
    dist={zero:0};prev={};heap=[(0,zero)]
    while heap:
        val,u=heapq.heappop(heap)
        if val!=dist[u]:continue
        for i,g in enumerate(gens):
            v=add(u,g);z=val+weights[i]
            if z<dist.get(v,10**18):
                dist[v]=z;prev[v]=(u,i);heapq.heappush(heap,(z,v))
    assert len(dist)==D
    # Independent vectorized edge verification, not the queue relaxation.
    states=sorted(dist);idx={s:i for i,s in enumerate(states)}
    pot=np.array([dist[s]for s in states],dtype=np.int64)
    arr=np.array(states,dtype=np.int64)
    for i,g in enumerate(gens):
        target=(arr+np.array(g))%D
        dest=np.array([idx[tuple(map(int,t))]for t in target])
        assert np.all(pot[dest]<=pot+weights[i])
    assert dist[zero]==0
    base=tuple(map(int,R.sum(axis=1)%D))
    assert all(d*b%D==0 for b in base)
    order=sorted(range(N),key=lambda i:(weights[i],i))
    rows=[];costs=[None]*d;nodes=0
    for q in range(3,d+3):
        t=tuple(q*b%D for b in base);c=dist[t];costs[q%d]=c
        e=np.zeros(N,dtype=np.int64);u=t
        while u!=zero:
            u,i=prev[u];e[i]+=1
        def physical(q,e):
            num=X@(q+e);assert np.all(num%D==0)
            f=num//D
            if min(f)<0:return None
            assert np.array_equal(A@f,q+e)
            assert int(f.sum())*d==S*q+c
            return f
        f=physical(q,e)
        if f is None:
            e.fill(0)
            # Exact enumeration of all cost-minimal multisets with nondecreasing
            # unit generator index. Potential is a necessary lower, not a heuristic.
            def rec(i,u,b):
                nonlocal nodes
                nodes+=1
                if b==0:
                    if u!=zero:return None
                    return physical(q,e)
                if dist[u]>b:return None
                for j in range(i,N):
                    k=order[j];w=weights[k]
                    if w>b:break
                    v=sub(u,gens[k])
                    if dist[v]>b-w:continue
                    e[k]+=1;f=rec(j,v,b-w)
                    if f is not None:return f
                    e[k]-=1
                return None
            f=rec(0,t,c)
        assert f is not None,(m,n,q,c)
        # Exact first feasible demand for THIS slack word, by inverse inequalities.
        num=X@e;ratio=Fraction(0)
        for yi,zi in zip(Y,num):
            ratio=max(ratio,Fraction(-int(zi),int(yi)))
        t0=max(0,ceil(ratio));t0+=((q-t0)%d)
        assert t0<=q
        f0=physical(t0,e);assert f0 is not None
        if t0>=d:assert np.min(X@(t0-d+e))<0
        # For original q>=3, these seeds cover the whole progression.
        rows.append(dict(q=q,cost=c,threshold=t0,slack=e.tolist(),f=f.tolist()))
    assert all(c is not None for c in costs)
    assert all((S*r+c)%d==0 for r,c in enumerate(costs))
    corrections=[(S*r+c)//d-(S*r+d-1)//d for r,c in enumerate(costs)]
    hist={str(k):corrections.count(k)for k in sorted(set(corrections))}
    print(m,n,'rho',str(Fraction(S,d)),'D',D,'period',d,'histogram',hist,'search_nodes',nodes,flush=True)
    return dict(m=m,n=n,D=D,d=d,S=S,weights=weights,inverse=X.tolist(),rows_mod=R.tolist(),base=base,states=[list(s)for s in states],potential=pot.tolist(),costs=costs,corrections=corrections,seeds=rows,search_nodes=nodes,edge_checks=D*N)
out=dict(status='PASS',scope='All q>=3 for 6x7,4x10,4x13; general positive inverse threshold theorem analytic; general RECTQ OPEN',results=[solve(m,n)for m,n in [(6,7),(4,10),(4,13)]])
Path('rectangle-inverse-threshold-law.json').write_text(json.dumps(out,separators=(',',':')))
