"""Exact separating-cycle proof for independent depth-nine overlap allocations.
All arithmetic for parameter polygons and cycle costs is rational.
The oracle's min-plus eigenpotential is independently replayed with literal split transitions.
"""
from pathlib import Path
from fractions import Fraction as F
from math import lcm
import numpy as np
import subprocess,json,hashlib
W=np.array([0,0,0,1,1,2],dtype=np.int64)
R=np.array([0,1,2,0,1,0],dtype=np.int64)
D=np.array([0,3,5],dtype=np.int64)
M=9
def codes():
    # Build full segment by literal nearest-neighbor conditions, distinct
    # from the oracle's incremental DFS and monotone map merges.
    ans=[np.array([0],dtype=np.int64)]
    for h in range(1,M+1):
        a=(ans[-1][:,None]*6+np.arange(6)[None,:]).ravel()
        x=a.copy()
        digs=[]
        for i in range(h):
            digs.append(x%6);x//=6
        digs=np.stack(digs[::-1],axis=1)
        w=W[digs];r=R[digs]
        total=w.copy()
        total[:,1:]+=w[:,:-1];total[:,:-1]+=w[:,1:]
        ans.append(a[(r<=np.maximum(0,2-total)).all(axis=1)])
    assert len(ans[M])==450410
    return ans
CODES=codes()
def check_potential(pot,weights,scale,increment,period):
    """Literal all split transitions; no Rust rank map or oracle cache used."""
    a=pot.astype(np.int64)
    Q=np.asarray(weights,dtype=np.int64)*period
    for i in range(M):
        t=M-i
        prefix=np.repeat(CODES[i],len(CODES[t]))
        suffix=np.tile(CODES[t],len(CODES[i]))
        p=prefix%6
        head=suffix//(6**(t-1));rest=suffix%(6**(t-1))
        oldw=W[head];oldr=R[head]
        wprev=W[p] if i else np.zeros_like(p)
        out=np.full(len(CODES[i+1])*len(CODES[t-1]),10**12,dtype=np.int64)
        rs=np.searchsorted(CODES[t-1],rest)
        assert np.array_equal(CODES[t-1][rs],rest)
        for c in range(3):
            use=(oldr<=c) if t>1 else np.ones(len(a),dtype=bool)
            need=np.maximum(0,2-c-oldw-wprev)
            newprefix=prefix*6+D[c]+need
            cost=Q[i]*np.maximum(0,c+oldw+wprev-2)+Q[i]*np.maximum(0,c-oldr)
            if i:
                newprefix=(prefix-p+D[wprev]+np.maximum(0,R[p]-c))*6+D[c]+need
                cost+=Q[i-1]*np.maximum(0,c-R[p])
            else: cost+=scale*period*c
            idx=np.searchsorted(CODES[i+1],newprefix)
            assert np.array_equal(CODES[i+1][idx],newprefix)
            dest=idx*len(CODES[t-1])+rs
            np.minimum.at(out,dest[use],a[use]+cost[use])
        a=out
    assert np.array_equal(a,pot.astype(np.int64)+increment)
def physical_cycle(states):
    d=np.array([[int(k)//(6**i)%6 for i in range(M-1,-1,-1)] for k in states],dtype=np.int64)
    b=W[d].T
    r=R[d].T
    prev=np.roll(b,1,axis=1);nxt=np.roll(b,-1,axis=1)
    v=b.copy();v[1:]+=b[:-1];v[:-1]+=b[1:]
    assert np.array_equal(r,np.maximum(0,2-v-prev))
    z=v+prev+nxt
    assert np.all(z[:-1]>=2)
    ghost=np.maximum(0,2-z[-1])
    z[-1]+=ghost
    e=z-2;assert np.min(e)>=0
    return dict(period=b.shape[1],columns=b.T.tolist(),ghost=ghost.tolist(),outer=int(b[0].sum()),excess=[int(x) for x in e.sum(axis=1)])
def oracle(alpha,label):
    scale=lcm(*(x.denominator for x in alpha))
    weights=[int(x*scale) for x in alpha]
    # Safety guard protects int32 arithmetic. If reached, report UNKNOWN;
    # never use it as an exclusion. Expected denominators are small.
    if scale>100000: raise RuntimeError("arithmetic representation limit")
    name=f"allocation-{label}.txt"
    subprocess.run([EXE,str(scale),"300",name,*map(str,weights)],check=True)
    lines=[x.split() for x in Path(name).read_text().splitlines()]
    exact=next((x for x in lines if x[0]=="EXACT"),None)
    if exact is None:
        return dict(state="UNKNOWN",alpha=list(map(str,alpha)),source=name)
    j,p,c,n=map(int,exact[1:])
    states=[int(x[1]) for x in lines if x[0]=="STATE"]
    assert states
    cyc=physical_cycle(states)
    mean=F(c,p*scale)
    actual=F(cyc["outer"])+sum(x*e for x,e in zip(alpha,cyc["excess"]))
    assert actual/cyc["period"]==mean
    pot=np.fromfile(name+".pot",dtype="<i4")
    assert len(pot)==len(CODES[M])
    check_potential(pot,weights,scale,c,p)
    rec=dict(state="EXACT",alpha=list(map(str,alpha)),mean=str(mean),
      recurrence=[j,p,c],cycle=cyc,source=name,potential_sha256=hashlib.sha256(Path(name+".pot").read_bytes()).hexdigest(),
      all_state_eigenpotential_verified=True,states=len(pot))
    print("CERTIFIED",label,rec["alpha"],"mean",mean,"cycle",cyc["period"],"outer",cyc["outer"],"excess",cyc["excess"],flush=True)
    return rec
def allocation(m,xy):
    a=[F(1)]*9
    for i in range(m-9,9):
        j=m-1-i
        if i==j:a[i]=F(1,2)
        elif i<j:
            k=i-(m-9)
            a[i]=xy[k];a[j]=1-xy[k]
    assert all(0<=x<=1 for x in a)
    assert all(a[i]+a[m-1-i]==1 for i in range(m-9,9))
    return a
def cut(m,cyc):
    e=cyc["excess"]
    zero=F(cyc["outer"]-cyc["period"])+sum(a*x for a,x in zip(allocation(m,[F(0),F(0)]),e))
    aa=[]
    for k in range(2):
        x=[F(0),F(0)];x[k]=F(1)
        z=F(cyc["outer"]-cyc["period"])+sum(a*x for a,x in zip(allocation(m,x),e))
        aa.append(z-zero)
    return tuple([*aa,zero])
def clip(poly,h):
    if not poly:return []
    a,b,c=h
    val=lambda p:a*p[0]+b*p[1]+c
    out=[]
    for p,q in zip(poly,poly[1:]+poly[:1]):
        s,t=val(p),val(q)
        if s>=0:out.append(p)
        if s*t<0:
            z=s/(s-t)
            out.append((p[0]+z*(q[0]-p[0]),p[1]+z*(q[1]-p[1])))
    out=list(dict.fromkeys(out))
    assert all(val(x)>=0 for x in out)
    return out
def solve(m):
    poly=[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
    cuts=[];recs=[]
    # No enumeration of periods or grids: one oracle per exact separating inequality.
    while poly:
        x=tuple(sum(p[i] for p in poly)/len(poly) for i in range(2))
        rec=oracle(allocation(m,x),f"m{m}-{len(recs)}")
        recs.append(rec)
        if rec["state"]!="EXACT":
            return dict(width=m,verdict="UNKNOWN",cuts=cuts,records=recs)
        if F(rec["mean"])>=1:
            return dict(width=m,verdict="FEASIBLE",alpha=rec["alpha"],cuts=cuts,records=recs)
        h=cut(m,rec["cycle"])
        assert h[0]*x[0]+h[1]*x[1]+h[2]<0
        new=clip(poly,h)
        assert new!=poly
        cuts.append(dict(inequality=list(map(str,h)),remaining=[[str(z) for z in v] for v in new]))
        poly=new
        print("CUT",m,cuts[-1],flush=True)
        # Exact termination follows from finite graph, but a resource guard is
        # only an UNKNOWN result, not a mathematical conclusion.
        if len(recs)>=12 and poly:return dict(width=m,verdict="UNKNOWN",cuts=cuts,records=recs)
    return dict(width=m,verdict="IMPOSSIBLE",cuts=cuts,records=recs)
EXE=str(Path("allocation-oracle.exe").resolve())
subprocess.run(["rustc","--edition=2021","-O","programs/2026-12-08-rectangle-overlap-allocation-oracle.rs","-o",EXE],check=True)
result=dict(status="PASS",results=[])
for m in [15,14,13]:
    if m==15:
        rec=oracle([F(1)]*6+[F(1,2)]*3,"m15")
        assert rec["state"]=="EXACT" and F(rec["mean"])==1
        z=dict(width=m,verdict="FEASIBLE",alpha=rec["alpha"],records=[rec])
    else:z=solve(m)
    result["results"].append(z)
    Path("rectangle-overlap-allocation.json").write_text(json.dumps(result,indent=2),encoding="utf-8")
    print("VERDICT",m,z["verdict"],flush=True)
print([(r["width"],r["verdict"]) for r in result["results"]],flush=True)
