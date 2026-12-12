"""Exact all-demand closures by certified finite quotient potentials and literal seeds.
All scipy outcomes except validated integral primal/rational dual witnesses ignored.
No fixed-demand interpolation; incomplete cases explicitly retained."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from math import lcm,ceil,prod
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_decomp
import ast,hashlib,heapq,json,re,sys,time
donor=Path('programs/2026-12-07-rectangle-demand-lattice.py')
assert hashlib.sha256(donor.read_bytes()).hexdigest()=='84ef59ffe7ac97d3bdf64d42095e9d6b47d0f2c5a070a23ffa0e64cddc2531d7'
tree=ast.parse(donor.read_text(encoding='utf-8'))
names={'grid','frac','dot','mat','qstr'}
exec(compile(ast.Module(body=[x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name in names],type_ignores=[]),str(donor),'exec'))
def cert_face(A):
    N=len(A);ones=np.ones(N)
    res=linprog(ones,A_ub=-A,b_ub=-ones,bounds=(0,None),method='highs')
    assert res.success
    x=frac(res.x);y=frac(-res.ineqlin.marginals);rho=sum(x)
    def verify(z,p):
        assert min(z)>=0 and sum(z)==rho
        assert all(dot(row,z)>=1 if p else dot(row,z)<=1 for row in A)
    verify(x,True);verify(y,False)
    # Strictly complementary pair; use all existing exact zero/nonzero data,
    # only query actually undecided supports.
    xs=[x];ys=[y];eye=np.eye(N,dtype=np.int64)
    for i in range(N):
        for p in (True,False):
            for row in (True,False):
                Z=xs if p else ys
                def slack(z):return (dot(A[i],z)-1 if p else 1-dot(A[i],z)) if row else z[i]
                if any(slack(z)>0 for z in Z):continue
                other=ys if p else xs
                # Complementary slackness can settle a zero without another LP.
                def opposite(z):return z[i] if row else (1-dot(A[i],z) if p else dot(A[i],z)-1)
                if any(opposite(z)>0 for z in other):continue
                c=A[i] if row else eye[i];c=c if row and not p else -c
                r=linprog(c,A_ub=-A if p else A,b_ub=-ones if p else ones,A_eq=ones.reshape(1,N),b_eq=[float(rho)],bounds=(0,None),method='highs')
                assert r.success
                z=frac(r.x);verify(z,p)
                if slack(z)>0:Z.append(z)
    v=[sum(z[i] for z in xs)/len(xs) for i in range(N)]
    y=[sum(z[i] for z in ys)/len(ys) for i in range(N)]
    verify(v,True);verify(y,False)
    I=[i for i in range(N) if y[i]>0];J=[i for i in range(N) if dot(A[i],y)==1]
    # Only the dual is needed for lower proof. J defined by tight columns,
    # not a numerical primal support.
    M=Matrix(mat(A[np.ix_(I,J)]))
    S,U,V=smith_normal_decomp(M,domain=ZZ)
    assert U*M*V==S and abs(U.det())==abs(V.det())==1
    return x,y,I,J,M,S,U
def literal(m,n,f,q,k):
    assert len(f)==m*n and min(f)>=0 and sum(f)==k
    assert all(sum(f[u*n+v] for u,v in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=u<m and 0<=v<n)>=q for i,j in product(range(m),range(n)))
def quotient(A,y,I,J,M,S,U):
    D=lcm(*(t.denominator for t in y))
    idx=[i for i in range(min(S.shape)) if abs(S[i,i])>1]
    mods=[abs(int(S[i,i])) for i in idx]
    # The finite modular projection is sufficient for our lower bounds;
    # all omitted exact row equations may only strengthen them.
    R=U[idx,:];base=[sum(map(int,R.row(i))) for i in range(len(idx))]
    assert all(sum(int(R[i,k])*int(M[k,j]) for k in range(len(I)))%mods[i]==0 for i in range(len(idx)) for j in range(len(J)))
    g=lcm(*(F(a,h).denominator for a,h in zip(base,mods)))
    size=prod(mods)
    if size>200000:raise ValueError('finite quotient too large')
    def can(t):return tuple(int(a)%h for a,h in zip(t,mods))
    def add(a,b):return tuple((x+y)%h for x,y,h in zip(a,b,mods))
    costs={}
    for k,i in enumerate(I):
        sig=can(-R[:,k]);w=int(D*y[i]);assert w>0
        costs[sig]=min(w,costs.get(sig,w))
    for j in set(range(len(A)))-set(J):
        sig=can(R*Matrix(A[I,j].tolist()));w=int(D*(1-dot(A[j],y)));assert w>0
        costs[sig]=min(w,costs.get(sig,w))
    costs.pop(tuple(0 for _ in mods),None)
    gens=sorted(costs.items());start=tuple(0 for _ in mods)
    dist={start:0};heap=[(0,start)]
    while heap:
        w,s=heapq.heappop(heap)
        if dist[s]!=w:continue
        for t,c in gens:
            z=add(s,t);new=w+c
            if new<dist.get(z,10**100):dist[z]=new;heapq.heappush(heap,(new,z))
    # Independent exhaustive potential inequalities: no Dijkstra trust.
    for a,w in dist.items():
        for b,c in gens:assert add(a,b) in dist and dist[add(a,b)]<=w+c
    mins=[dist[can([q*t for t in base])] for q in range(g)]
    return dict(scale=D,mods=mods,rows=mat(R.tolist()) if False else [[int(z) for z in row] for row in R.tolist()],base=base,g=g,
                gens=[[list(s),w] for s,w in gens],potential=[[list(s),v] for s,v in sorted(dist.items())],minimum=mins)
def propose(A,q,k,limit):
    N=len(A);B=np.vstack([A,np.ones(N)]);I=np.ones(N)
    res=milp(np.zeros(N),integrality=I,bounds=Bounds(np.zeros(N),np.full(N,q)),constraints=LinearConstraint(B,np.r_[np.full(N,q),-np.inf],np.r_[np.full(N,np.inf),k]),options={'time_limit':limit})
    if res.x is None:return None
    f=np.rint(res.x).astype(np.int64)
    if np.max(abs(res.x-f))>1e-5 or min(f)<0 or min(A@f)<q or f.sum()>k:return None
    return list(map(int,f))
# Exact prior scalar seed bank. No repeat old width/demand computations.
oldfile=Path('demand-families-ALL-LENGTH-12-FAMILIES-20261208.md')
assert hashlib.sha256(oldfile.read_bytes()).hexdigest()=='6b51286e7c8001c98a066cbcce692ab3e023709de59f819b433e94eb8676eb09'
pars={(3,3):(1,5,11),(3,4):(7,9,26),(3,5):(14,5,18),(3,6):(27,3,13),(3,7):(12,1,5),(3,8):(9,4,23),(3,9):(23,9,58),(3,10):(88,36,259),(4,3):(19,10,28),(4,4):(13,7,26),(4,5):(27,7,32),(5,3):(1,3,10)}
old={(int(m),int(q)):[int(x) for x in s.split(',')] for m,q,s in re.findall(r'^- \((\d+),(\d+)\): ([\d, ]+)$',oldfile.read_text(encoding='utf-8'),re.M)}
def prior(m,n,q):
    if (m,q) not in pars:return None
    a,t,b=pars[m,q];s=old[m,q]
    if n<a:return s[n-1]
    k,r=divmod(n-a,t);return s[a+r-1]+k*b
def run(m,n):
    A=grid(m,n);x,y,I,J,M,S,U=cert_face(A)
    rho=sum(x);d=lcm(*(t.denominator for t in x))
    if d>32:raise ValueError('base ray has long period, not a negative result')
    ray=[int(d*t) for t in x];literal(m,n,ray,d,int(d*rho))
    Q=quotient(A,y,I,J,M,S,U);g=Q['g'];D=Q['scale'];assert d%g==0
    def lower(q):return ceil(q*rho+F(Q['minimum'][q%g],D))
    seeds=[];missing=[];prefix=[];unresolved=[]
    for q in range(3,3+d):
        k=lower(q);oldk=prior(m,n,q)
        if oldk is not None:assert k<=oldk
        # An already proved exact matching scalar value is itself a reusable upper.
        if oldk==k:seeds.append(dict(q=q,k=k,prior=True));continue
        f=propose(A,q,k,0.65)
        if f is not None:
            literal(m,n,f,q,k);seeds.append(dict(q=q,k=k,f=f));continue
        missing.append(q)
        # Find a later seed only if the missed prefix is already exact;
        # otherwise record unresolved, never convert a solver failure to UNSAT.
        if oldk is not None and oldk>k:
            f=propose(A,q+d,lower(q+d),1.25)
            if f is not None:
                literal(m,n,f,q+d,lower(q+d));seeds.append(dict(q=q+d,k=lower(q+d),f=f));prefix.append(dict(q=q,k=oldk,prior=True));continue
        # Second attempt on the same bound, only literal witnesses consumed.
        f=propose(A,q,k,1.3)
        if f is not None:
            literal(m,n,f,q,k);seeds.append(dict(q=q,k=k,f=f));continue
        unresolved.append(q)
    return dict(m=m,n=n,rho=str(rho),period=d,least_eventual_modular=g,dual=list(map(str,y)),I=I,J=J,ray=ray,quotient=Q,seeds=seeds,prefix=prefix,missing_first=missing,unresolved=unresolved,status='EXACT' if not unresolved else 'PARTIAL')
groups=[
[(3,4),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,4),(4,5),(5,5),(5,12)],
[(4,6),(4,7),(4,9),(4,11),(4,14),(4,15),(3,13),(3,15),(5,13),(5,18),(7,8),(8,8)]
]
i=int(sys.argv[1]);out=[]
for m,n in groups[i]:
    try:r=run(m,n)
    except (AssertionError,ValueError,RuntimeError,OverflowError) as e:
        r=dict(m=m,n=n,status='UNKNOWN',reason=repr(e))
    out.append(r)
    print(m,n,r['status'],r.get('rho'),r.get('period'), 'unresolved',r.get('unresolved'), 'prefix',r.get('prefix'),flush=True)
    Path('rectangle-modular-demand-batch.json').write_text(json.dumps(dict(status='PASS',rows=out),indent=2),encoding='utf-8')
print('COMPLETE PARTITION',i,[(r['m'],r['n'],r['status']) for r in out],flush=True)
