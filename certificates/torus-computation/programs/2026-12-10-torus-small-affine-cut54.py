"""Exact residual of the local-price proof on the four small second-affine tori.

Only the case C=54, one remote overlap, w=4K-|H|<=1, physical y-box>=17
needs the new narrow-box census. The remote overlap cannot be touched by
any local mandatory witness, so the local overlap cap is 3-w rather than 4-w.
The old 202 cut52 cases are additionally replayed on the actual 22x56 torus.
No numerical optimizer; exact finite proof, no inference from a timeout.
"""
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
from collections import Counter
import hashlib,json,subprocess,tempfile
ROOT=Path(__file__).resolve().parent
def read(name,sha):
    b=(ROOT/name).read_bytes()
    assert hashlib.sha256(b).hexdigest()==sha,(name,hashlib.sha256(b).hexdigest())
    return b
OLD=json.loads(read('2026-12-10-torus-cut52-certificate.json','7a96f74b4ea63c8f58fb139730be2fe96026c47dcad8e6b791107763ef3e25cc'))
RUST=read('2026-12-10-torus-cut52-shape.rs','1764379cb77390c6c486bbe411d9fc78e241395b92092b87964bcc83b1246a02').decode()
N=((1,0),(-1,0),(0,1),(0,-1))
D=((2,0),(-2,0),(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1))
def geom(mod=None):
    def nb(v,ds=N):
        pts={(v[0]+x,v[1]+y) for x,y in ds}
        return pts if mod is None else {(x%mod[0],y%mod[1]) for x,y in pts}
    def union(S,ds=N):return set().union(*(nb(v,ds) for v in S))
    return nb,union
def solve(B,H,E,mod=None):
    nb,union=geom(mod)
    NB=union(B);F=union(H)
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
            if best is None or len(best)>len(cand):best=cand
            if len(best)==1:break
        return best is None or any(visit(*z) for z in sorted(best,key=lambda y:(y[2],y[0])))
    ans=visit(0,0,0)
    return ans,nodes
def canon(B,H):
    out=[]
    for sw,s,t in product((False,True),(-1,1),(-1,1)):
        def xf(v):
            x,y=v;return s*(y if sw else x),t*(x if sw else y)
        A=set(map(xf,B));u=min(x for x,y in A);v=min(y for x,y in A)
        b=tuple(sorted((x-u,y-v) for x,y in A))
        out.append((b,tuple(sorted((x-u,y-v) for x,y in map(xf,H)))))
    return min(out)
def span(S,i):return max(v[i] for v in S)-min(v[i] for v in S)+1
assert len(OLD['details'])==202
old_bad=[];old_nodes=0;old_count=0;maxhalo=0
nb,union=geom()
for row in OLD['details']:
    B=set(map(tuple,row['B']));H=set(map(tuple,row['H']))
    NB=union(B);F=union(H)
    A=(union(union(NB)-H)|union(F-NB,D))-F
    halo=B|H|NB|F|A|union(A)|union(NB)
    maxhalo=max(maxhalo,max(span(halo,i) for i in (0,1)))
    for sw in (False,True):
        f=lambda v:((v[1] if sw else v[0])%22,(v[0] if sw else v[1])%56)
        b,h=set(map(f,B)),set(map(f,H))
        assert len(b)==len(B) and len(h)==len(H)
        n,u=geom((22,56));S=h|u(b)
        assert sum(len(n(z)-S) for z in S)==row['cut']
        ok,nodes=solve(b,h,row['cap'],(22,56))
        old_nodes+=nodes;old_count+=1
        if ok:old_bad.append(dict(B=row['B'],H=row['H'],swap=sw,cap=row['cap']))
assert maxhalo==23 and old_count==404
# The new DP is the exact original finite-language recurrence, only the terminal
# caller dimensions are changed. All non-minimizing prefixes within cap replayed.
newmain=r'''
fn main(){
 let stdout=io::stdout();let mut out=io::BufWriter::new(stdout.lock());
 let mut total=0;
 for w in 3..=10{for p in 0..2{
  let r=Geo::new(w,27-w,p).run(&mut out);total+=r.1;
 }}
 writeln!(out,"PASS {}",total).unwrap();
}
'''
src=RUST[:RUST.index('fn main(){')]+newmain
with tempfile.TemporaryDirectory(prefix='torus-cut54-narrow-') as tmp:
    path=Path(tmp)/'shape.rs';path.write_text(src)
    exe=Path(tmp)/'shape.exe'
    subprocess.run(['rustc','--edition=2021','-O',str(path),'-o',str(exe)],check=True,timeout=60)
    p=subprocess.run([str(exe)],capture_output=True,text=True,check=True,timeout=180)
    lines=p.stdout.splitlines()
assert lines[-1].startswith('PASS ')
stats=Counter();classes={};seen=set();boxes=[]
for line in lines:
    if line.startswith('RESULT '):
        _,w,l,p,mi,count=line.split();boxes.append(dict(width=int(w),length=int(l),parity=int(p),minimum=int(mi),words=int(count)));continue
    if not line.startswith('SHAPE '):continue
    _,w,l,p,body=line.split();w,l,p=map(int,(w,l,p))
    B=set(tuple(map(int,z.split(','))) for z in body.strip(';').split(';'))
    assert B and all(0<x<w-1 and 0<y<l-1 and (x+y)%2==p for x,y in B)
    key=(w,l,p,tuple(sorted(B)));assert key not in seen;seen.add(key)
    U=B|{z for z in union(B,D) if 0<=z[0]<w and 0<=z[1]<l and len(nb(z,D)&B)>=2}
    k=len(B);assert len(U)>=4*k-1
    stats['B_words']+=1
    for drop in range(len(U)-4*k+2):
        for X in combinations(sorted(U),drop):
            H=U-set(X);waste=4*k-len(H);S=H|union(B)
            stats['hole_words']+=1
            if span(S,1)<17 or len(B)<6:continue
            c=sum(len(nb(v)-S) for v in S)
            if c!=54:continue
            # Actual component connectedness including selected B (not only S).
            F=S|B;todo=[min(F)];reach=set(todo)
            for z in todo:
                for q in (nb(z)&F)-reach:reach.add(q);todo.append(q)
            if reach!=F:continue
            key=canon(B,H);old=classes.setdefault(key,(waste,c));assert old==(waste,c)
            stats['narrow_cut54_raw']+=1
assert len(boxes)==16 and sum(x['words'] for x in boxes)==stats['B_words']==int(lines[-1].split()[1])
new_bad=[];new_nodes=0;allrows=[]
for (B,H),(w,c) in sorted(classes.items()):
    ok,nodes=solve(set(B),set(H),3-w)
    new_nodes+=nodes
    row=dict(B=B,H=H,waste=w,cut=c,cap=3-w,nodes=nodes,feasible=ok)
    allrows.append(row)
    if ok:new_bad.append(row)
out=dict(status='PASS',scope='exact cut52 bank on 22x56 both axes; exact narrow cut54 caller with remote-overlap payment',old_count=old_count,old_nodes=old_nodes,max_old_halo=maxhalo,old_survivors=old_bad,**stats,boxes=boxes,new_classes=len(classes),new_nodes=new_nodes,new_survivors=new_bad,details=allrows)
path=Path('torus-small-affine-cut54.json');path.write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n',encoding='utf-8')
print(json.dumps({k:v for k,v in out.items() if k not in ('details',)},indent=2))
