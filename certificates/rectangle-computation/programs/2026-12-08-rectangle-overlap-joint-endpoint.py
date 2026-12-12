"""Exact joint terminal minima, consuming checked five-residue potentials.
No enumeration of dimensions or paths; only physically compatible overlap signatures."""
from pathlib import Path
from fractions import Fraction as F
import hashlib,json,numpy as np
src=Path("programs/2026-12-08-rectangle-overlap-allocation.py")
assert hashlib.sha256(src.read_bytes()).hexdigest()=="d12858128440688fe5ab2ab213f8589e7343ec128c368bbff6cfbfcfd283aea0"
exec(compile(src.read_text(encoding="utf-8").split("EXE=str(")[0],str(src),"exec"),globals())
base=Path("evidence/rectangle-overlap-residue-potential-20261208/inputs")
prior=json.loads((base/"rectangle-overlap-residue-potential.json").read_bytes())
v=CODES[9].copy();dd=[]
for j in range(9):dd.append(v%6);v//=6
dd=np.stack(dd[::-1],axis=1)
bb=W[dd];rr=R[dd];term=np.flatnonzero((rr[:,:8]==0).all(axis=1))
assert len(term)==28431
def check_endpoint(m,it,ib):
    top=bb[it];bottom=bb[ib]
    k=m-9
    assert np.array_equal(top[k:],bottom[k:][::-1])
    B=np.concatenate((top,bottom[:k][::-1]))
    assert len(B)==m
    allowed=[]
    for i in range(m):
        opts=[]
        for a in range(3):
            s=int(B[i])+a+(int(B[i-1]) if i else 0)+(int(B[i+1]) if i+1<m else 0)
            if s<2:continue
            if i<9:
                z=int(B[i])+a+(int(B[i-1]) if i else 0)+(int(B[i+1]) if i<8 else 0)
                if max(0,2-z)!=rr[it,i]:continue
            if i>=k:
                j=m-1-i
                z=int(B[i])+a+(int(B[i+1]) if i+1<m else 0)+(int(B[i-1]) if j<8 else 0)
                if max(0,2-z)!=rr[ib,j]:continue
            opts.append(a)
        assert opts
        allowed.append(opts)
    return B.tolist(),[a[0] for a in allowed]
out=[]
for rec in prior["records"]:
    m=rec["width"];assert rec["state"]=="EXACT"
    scale=rec["scale"];a=list(map(F,rec["alpha"]));coef=np.array([int(x*scale) for x in a],dtype=np.int64)
    path=base/f"overlap-residue-{m}.pot"
    assert hashlib.sha256(path.read_bytes()).hexdigest()==rec["potential_sha256"]
    d=np.fromfile(path,dtype="<i4").reshape(5,-1)
    assert d.shape==(5,len(CODES[9]))
    k=m-9
    # Group every possible endpoint state by the complete cross-strip
    # compatibility signature: overlap weights, last residual, weight
    # just outside the other strip (ghost of that strip).
    groups={}
    for i in term:
        key=tuple(map(int,bb[i,k:]))
        sub=(int(bb[i,k-1]),int(rr[i,8]))
        groups.setdefault(key,{}).setdefault(sub,[]).append(int(i))
    assert sum(len(z) for g in groups.values() for z in g.values())==len(term)
    cost=d.astype(np.int64)+(bb@coef)[None,:]
    rows=[]
    for j in range(5):
        mins={key:{sub:min(ids,key=lambda i:int(cost[j,i])) for sub,ids in g.items()} for key,g in groups.items()}
        best=None;pair=None;joins=0
        for key,g in mins.items():
            reverse=key[::-1]
            if reverse not in mins:continue
            for (gt,rt),it in g.items():
                for (gb,rb),ib in mins[reverse].items():
                    if rt>gb or rb>gt:continue
                    if m==17:
                        b=key[0]
                        if not any(max(0,2-b-gt-x)==rt and max(0,2-b-gb-x)==rb for x in range(3)):continue
                    joins+=1
                    z=int(cost[j,it])+int(cost[j,ib])
                    if best is None or z<best:best=z;pair=(it,ib)
        assert best is not None
        B,A=check_endpoint(m,*pair)
        v=F(best,scale)
        L=-(-F(2*(m+1)*j,5)-v/5).__floor__()
        U=(2*(m+1)*j+2*m)//5-int(m%5==j==4)
        assert 0<=U-L<=rec["upper_gap"][j]
        rows.append(dict(residue=j,waste_constant=str(v),upper_gap=int(U-L),compatible_signature_pairs=joins,terminal_codes=[int(CODES[9][i]) for i in pair],literal_B=B,literal_A=A))
    r=dict(width=m,states=len(term),signatures=sum(len(g) for g in groups.values()),rows=rows)
    out.append(r)
    print("JOINT",m,[x["waste_constant"] for x in rows],[x["upper_gap"] for x in rows],flush=True)
Path("rectangle-overlap-joint-endpoint.json").write_text(json.dumps(dict(status="PASS",records=out,scope="Exact minimum of independently certified terminal lower potentials subject to actual physical shared last-column feasibility. Not sufficiency for whole rectangles."),indent=2),encoding="utf-8")
