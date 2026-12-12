"""Exact coupled strict-counterexample automaton; width13..17 all lengths.
Independent all-transition backward certificate checker, transpose checks, literal anchor.
"""
from pathlib import Path
import numpy as np
import subprocess,json,hashlib
src=Path("programs/2026-12-08-rectangle-overlap-allocation.py")
assert hashlib.sha256(src.read_bytes()).hexdigest()=="d12858128440688fe5ab2ab213f8589e7343ec128c368bbff6cfbfcfd283aea0"
# Reuse only independently implemented segment enumeration.
exec(compile(src.read_text(encoding="utf-8").split("def check_potential(")[0],str(src),"exec"),globals())
def U(m,n):return (2*(m+1)*n+2*m)//5-int(m%5==n%5==4)
def C(m,r):return 5*(U(m,r)-1)-2*(m+1)*r
def exact11(n):return 24*n//5+4-int(n in (14,15,17,19,20,24,25,29))
def exact12(n):return 26*n//5+4-int(n==21)
def reverse_check(g,w,scale,m):
    v=CODES[9].copy();dd=[]
    for j in range(9):dd.append(v%6);v//=6
    dd=np.stack(dd[::-1],axis=1)
    term=(R[dd[:,:8]]==0).all(axis=1)
    assert term.sum()==28431
    for r in range(5):
        assert np.all(g[r,term]<=2*(W[dd[term]]@w)-scale*C(m,r))
    # Verify both scan orientations, all literal choices and both boundary
    # and split inequalities. Vertical reflection is simultaneous.
    rev=np.zeros(len(dd),dtype=np.int64)
    for i in range(8,-1,-1):rev=rev*6+dd[:,i]
    ri=np.searchsorted(CODES[9],rev)
    assert np.array_equal(CODES[9][ri],rev)
    assert np.array_equal(ri[ri],np.arange(len(ri)))
    for flip in (False,True):
        Q=w[::-1] if flip else w
        G=g[:,ri] if flip else g
        a=[row.astype(np.int64)-2*scale for row in np.roll(G,-1,axis=0)]
        for i in range(8,-1,-1):
            t=9-i
            prefix=np.repeat(CODES[i],len(CODES[t]))
            suffix=np.tile(CODES[t],len(CODES[i]))
            p=prefix%6;head=suffix//(6**(t-1));rest=suffix%(6**(t-1))
            oldw=W[head];oldr=R[head]
            wprev=W[p] if i else np.zeros_like(p)
            out=np.full((5,len(prefix)),10**12,dtype=np.int64)
            rs=np.searchsorted(CODES[t-1],rest)
            assert np.array_equal(CODES[t-1][rs],rest)
            for c in range(3):
                use=(oldr<=c) if i!=(0 if flip else 8) else np.ones(len(prefix),dtype=bool)
                need=np.maximum(0,2-c-oldw-wprev)
                newprefix=prefix*6+D[c]+need
                cost=Q[i]*np.maximum(0,c+oldw+wprev-2)+Q[i]*np.maximum(0,c-oldr)
                if i:
                    newprefix=(prefix-p+D[wprev]+np.maximum(0,R[p]-c))*6+D[c]+need
                    cost+=Q[i-1]*np.maximum(0,c-R[p])
                if i==(8 if flip else 0):cost+=scale*c
                idx=np.searchsorted(CODES[i+1],newprefix)
                assert np.array_equal(CODES[i+1][idx],newprefix)
                dest=idx*len(CODES[t-1])+rs
                for r in range(5):
                    np.minimum(out[r,use],a[r][dest[use]]+2*cost[use],out=out[r,use]) if False else None
                    out[r,use]=np.minimum(out[r,use],a[r][dest[use]]+2*cost[use])
            a=list(out)
        assert np.all(out>=G)
    return 10
# Independent checks of full physical prefix waste and projected residuals
# using direct receiver sums. No reliance on optimality.
rng=np.random.default_rng(20261208)
def literal_controls(m):
    count=0
    for n in (2,3,7,13,22):
        for _ in range(6):
            f=rng.integers(0,3,size=(m,n),dtype=np.int64)
            for i in range(m):
                for j in range(n):
                    z=int(f[i,j])+sum(int(f[x,y]) for x,y in ((i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=x<m and 0<=y<n)
                    if z<2:f[i,j]+=2-z
            b=np.zeros(m,dtype=np.int64);r=np.zeros(m,dtype=np.int64);pay=0
            et=eb=0;k=m-9
            for j in range(n):
                c=f[:,j]
                for i in range(m):
                    assert c[i]>=r[i]
                    pay+=max(0,int(c[i]-r[i]))+(int(c[i]) if i in (0,m-1) else 0)
                    prev=int(c[i-1]) if i else 0
                    if i:
                        pay+=max(0,int(c[i]-r[i-1]))
                        r[i-1]=max(0,int(r[i-1]-c[i]))
                        if i-1==k:eb=max(0,eb-int(c[i]))
                    z=int(c[i]+b[i]+prev)
                    pay+=max(0,z-2);r[i]=max(0,2-z)
                    if i==8:et=int(r[i])
                    if i==k:eb=max(0,2-int(c[i]+b[i]))
                last=c.copy()
                last[:-1]+=c[1:];last[1:]+=c[:-1];last+=b
                assert np.array_equal(r,np.maximum(0,2-last))
                assert et==max(0,2-int(last[8]-c[9]))
                assert eb==max(0,2-int(last[k]-c[k-1]))
                # Identity applies to incomplete last column, with residuals.
                assert pay==5*int(f[:,:j+1].sum())-2*m*(j+1)-int(c.sum())+int(r.sum())
                b=c.copy();count+=1
            assert np.all(r==0) and pay+int(b.sum())==5*int(f.sum())-2*m*n
    return count
src=Path("programs/2026-12-08-rectangle-coupled-strict-native.rs")
exe=str(Path("coupled-strict-native.exe").resolve())
subprocess.run(["rustc","--edition=2021","-O",str(src),"-o",exe],check=True)
alloc={13:(6,[6,6,6,6,5,5,3,1,1]),14:(9,[9,9,9,9,9,6,7,2,3]),15:(2,[2,2,2,2,2,2,1,1,1]),16:(2,[2,2,2,2,2,2,2,1,1]),17:(2,[2,2,2,2,2,2,2,2,1])}
rows=[]
for m,(scale,w0) in alloc.items():
    path=Path(f"coupled-strict-{m}.txt")
    subprocess.run([exe,str(m),str(scale),"180",str(path),*map(str,w0)],check=True)
    lines=[x.split() for x in path.read_text().splitlines()]
    v=[int(x[2]) for x in lines if x[0]=="VALUE"]
    peak=max((int(x[4]) for x in lines if x[0]=="VALUE"),default=0)
    visits=sum(int(x[5]) for x in lines if x[0]=="VALUE")
    gpath=Path(f"coupled-backward-{m}.bin")
    g=np.fromfile(gpath,dtype="<i4").reshape(5,-1)
    assert g.shape==(5,450410)
    checks=reverse_check(g,np.array(w0,dtype=np.int64),scale,m)
    literal=literal_controls(m)
    exact=next((x for x in lines if x[0]=="EXACT"),None)
    empty=next((x for x in lines if x[0]=="EMPTY"),None)
    state="UNKNOWN";rec=None
    anchor=None
    if exact:
        j,p,n=map(int,exact[1:]);assert n==j+p==len(v) and p%5==0
        assert v[n-1]==v[j-1]+2*(m+1)*p//5
        rec=dict(start=j,period=p,increment=2*(m+1)*p//5)
        state="EXACT"
        ap=Path(f"coupled-anchor-{m}.bin");a=np.fromfile(ap,dtype=[("code","<u8"),("packed","<i4")])
        assert len(a)==int([x for x in lines if x[0]=="VALUE"][-1][3])
        assert np.all(a["code"][1:]>a["code"][:-1])
        anchor=dict(entries=len(a),sha256=hashlib.sha256(ap.read_bytes()).hexdigest())
    elif empty:
        state="EXACT";rec=dict(start=max(11,int(empty[1])),period=5,increment=2*(m+1))
    # Check exact transposed old results and every computed value against U.
    if len(v)>=11:assert v[10]==exact11(m)
    if len(v)>=12:assert v[11]==exact12(m)
    assert all(0<=U(m,n)-x<=3 for n,x in enumerate(v,1) if n>=11)
    tail_offsets=None
    if state=="EXACT":
        j,p=rec["start"],rec["period"]
        tail_offsets=[U(m,n)-v[n-1] if n<=len(v) else 0 for n in range(j,j+p)]
    result=dict(width=m,state=state,recurrence=rec,values=v,tail_offsets=tail_offsets,
        peak=peak,visits=visits,anchor=anchor,independent_all_layer_checks=checks,
        literal_prefix_checks=literal,backward_sha256=hashlib.sha256(gpath.read_bytes()).hexdigest(),
        log_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
        terminal=lines[-1],original_domain=f"all n>={m} only if EXACT")
    print("CERTIFIED",m,state,rec,"peak",peak,"strict exceptions",[(n,U(m,n)-x) for n,x in enumerate(v,1) if n>=m and x<U(m,n)],flush=True)
    rows.append(result)
    Path("rectangle-coupled-strict-native.json").write_text(json.dumps(dict(status="PASS",records=rows,boundary="Exact only if literal complete normalized pruned map repeats or is empty; U fallback is proven constructive. Resource/cap UNKNOWN has no infinite claim."),indent=2),encoding="utf-8")
