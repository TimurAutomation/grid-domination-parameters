"""Exact lower correction by residue, all lengths, with independent inequalities."""
from pathlib import Path
from fractions import Fraction as F
import hashlib,json,subprocess
src=Path("programs/2026-12-08-rectangle-overlap-allocation.py")
assert hashlib.sha256(src.read_bytes()).hexdigest()=="d12858128440688fe5ab2ab213f8589e7343ec128c368bbff6cfbfcfd283aea0"
s=src.read_text(encoding="utf-8").split("EXE=str(")[0]
s=s.replace("def check_potential(pot,weights,scale,increment,period):","def transition(pot,weights,scale,increment,period):")
s=s.replace("assert np.array_equal(a,pot.astype(np.int64)+increment)","return a")
exec(compile(s,str(src),"exec"),globals())
source=Path("evidence/rectangle-overlap-universal-20261208/inputs/rectangle-overlap-universal.json")
assert hashlib.sha256(source.read_bytes()).hexdigest()=="e52a9e57e8fc8c5ea1cb3de0955e9c68958040067d7216a9c0df7ee3b17df805"
prior=json.loads(source.read_bytes())
exe=str(Path("overlap-residue-potential.exe").resolve())
subprocess.run(["rustc","--edition=2021","-O","programs/2026-12-08-rectangle-overlap-residue-potential.rs","-o",exe],check=True)
v=CODES[9].copy();dd=[]
for j in range(9):dd.append(v%6);v//=6
dd=np.stack(dd[::-1],axis=1)
bb=W[dd];rr=R[dd];terminal=(rr[:,:8]==0).all(axis=1)
assert int(CODES[9][0])==0
rows=[]
for rec in prior["records"]:
    m=rec["width"];a=list(map(F,rec["alpha"]));scale=lcm(*(x.denominator for x in a))
    w=[int(x*scale) for x in a]
    path=Path(f"overlap-residue-{m}.pot")
    subprocess.run([exe,str(scale),"300",str(path),*map(str,w)],check=True)
    if not path.exists():
        rows.append(dict(width=m,state="UNKNOWN"));continue
    d=np.fromfile(path,dtype="<i4").reshape(5,-1)
    assert d.shape==(5,len(CODES[9]))
    z=np.full(len(CODES[9]),10**12,dtype=np.int64);z[0]=0
    for _ in range(11):z=transition(z,w,scale,scale,1)
    assert np.all(d[1].astype(np.int64)<=z-11*scale)
    k=[]
    for j in range(5):
        assert np.all(transition(d[j],w,scale,scale,1)>=d[(j+1)%5].astype(np.int64)+scale)
        z=d[j].astype(np.int64)+bb@np.asarray(w,dtype=np.int64)
        k.append(F(int(z[terminal].min()),scale))
    lower=[str(2*x) for x in k]
    # Compare only the five residue classes, not an arbitrary size census.
    # U = floor((2(m+1)n+2m)/5)-I[m=n=4 mod5].
    gap=[]
    for j,x in enumerate(k):
        L=-((-F(2*(m+1)*j,5)-2*x/5).__floor__()) # ceiling
        U=(2*(m+1)*j+2*m)//5-int(m%5==j==4)
        gap.append(int(U-L))
    r=dict(width=m,state="EXACT",alpha=list(map(str,a)),scale=scale,potential_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),kappa=list(map(str,k)),waste_constant=lower,upper_gap=gap,states_per_layer=len(CODES[9]))
    rows.append(r);print("RESIDUE",r,flush=True)
    Path("rectangle-overlap-residue-potential.json").write_text(json.dumps(dict(status="PASS",records=rows,boundary="Anchored five-layer inequalities, all original lengths n>=11; independent relaxed sides only, no unproved finite exact formula."),indent=2),encoding="utf-8")
