"""Resolve actual long-thin residue and C54 one-remote low-waste branch.
All candidate B words from exact prior DP, then literal H, cut and witness constraints.
"""
from pathlib import Path
import ast,hashlib,json,subprocess,tempfile
from itertools import product,combinations
from functools import lru_cache
from collections import Counter
root=Path(__file__).resolve().parent
def read(n,h):
    b=(root/n).read_bytes();assert hashlib.sha256(b).hexdigest()==h
    return b
src='2026-12-10-torus-small-affine-cut54.py'
tree=ast.parse(read(src,'407d587dd52a76aba8265adbdee39278981e3d5cc4accbe2709fbcf00dd85f8a').decode('utf-8-sig'))
ns={'product':product,'combinations':combinations,'lru_cache':lru_cache,'N':((1,0),(-1,0),(0,1),(0,-1)),'D':((2,0),(-2,0),(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1))}
exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in ('geom','solve','canon','span')],type_ignores=[]),src,'exec'),ns)
geom,solve,canon,span=(ns[k] for k in ('geom','solve','canon','span'))
N,D=ns['N'],ns['D'];nb,un=geom()
rust=read('2026-12-10-torus-cut52-shape.rs','1764379cb77390c6c486bbe411d9fc78e241395b92092b87964bcc83b1246a02').decode()
old='if end[s]<=1{self.replay(self.l+1,s,1,'
assert rust.count(old)==1
# Geo has no connectivity or exact-span requirement; filter literal outputs. For
# the single long-thin branch enforce first row at y=1, last row at y=l-2.
# Cut54 bank uses unchanged exact donor recurrence (cap1) on every padded chart.
def run(tmp,tag,cap,boxes,strict_span=False):
    code=rust[:rust.index('fn main(){')].replace(old,f'if end[s]<={cap}{{self.replay(self.l+1,s,{cap},')
    if strict_span:
        code=code.replace('if v!=0&&t==v&&seed<=cap{','if j==1&&v!=0&&t==v&&seed<=cap&&word[(self.l-2)as usize]!=0{')
        code=code.replace('for v in 1..vcap{dst[v]=4*self.row(j,v).count_ones()as i16;next.push(v);}','if j==1{for v in 1..vcap{dst[v]=4*self.row(j,v).count_ones()as i16;next.push(v);}}')
        code=code.replace('let t=tail|v;let h=','let t=tail|v;if t==0&&j<=self.l-2{continue;}if j==self.l-2&&v==0{continue;}let h=')
    loops=''.join(f'let r=Geo::new({w},{l},{p}).run(&mut out);total+=r.1;' for w,l,p in boxes)
    code+=f'fn main(){{let stdout=io::stdout();let mut out=io::BufWriter::new(stdout.lock());let mut total=0;{loops}writeln!(out,"PASS {{}}",total).unwrap();}}'
    p=Path(tmp)/f'{tag}.rs';p.write_text(code);exe=p.with_suffix('.exe')
    subprocess.run(['rustc','--edition=2021','-O',str(p),'-o',str(exe)],check=True)
    return subprocess.check_output([str(exe)],text=True).splitlines()
def conn(S):
    seen={min(S)};q=list(seen)
    for v in q:
        for u in nb(v)&S-seen:seen.add(u);q.append(u)
    return seen==S
def conversion(B,H):
    P=[frozenset(nb(a)&H) for a in un(B)]
    @lru_cache(None)
    def cv(R):
        if not R:return 0
        z=min(R)
        return 1+min(cv(R-X) for X in P if z in X)
    return cv(frozenset(H))<=len(B)
def shapes(lines,cap,limit,minimum_l,strict=False):
    stats=Counter();classes={}
    for line in lines:
        if not line.startswith('SHAPE '):continue
        _,w,l,p,body=line.split();w,l,p=map(int,(w,l,p))
        B=set(tuple(map(int,z.split(','))) for z in body.strip(';').split(';'))
        stats['B_words']+=1
        if strict and span(B,1)!=l-2:raise AssertionError
        A=un(B)
        U=B|{z for z in un(B,D) if 0<=z[0]<w and 0<=z[1]<l and len(nb(z,D)&B)>=2}
        k=len(B)
        assert len(U)>=4*k-cap
        if span(A,1)<minimum_l and span(A,0)<minimum_l:continue
        for h in range(max(0,4*k-cap),len(U)+1):
            for X in combinations(sorted(U),h):
                H=set(X);S=A|H;c=sum(len(nb(v)-S) for v in S)
                stats['H_words']+=1
                if c>limit or (limit==54 and c!=54) or not conn(S|B):continue
                key=canon(B,H);val=(4*k-h,c);old=classes.setdefault(key,val);assert old==val
    assert lines[-1]=='PASS '+str(stats['B_words']),(lines[-1],stats)
    return stats,classes
def replay(classes,m,n,min_l,waste_min=None,remote=False):
    ct=Counter();surv=[]
    for (B0,H0),(w,c) in sorted(classes.items()):
        if waste_min is not None and w<waste_min:continue
        for sw in (False,True):
            def f(v):return (v[1],v[0]) if sw else v
            B,H=set(map(f,B0)),set(map(f,H0));S=un(B)|H
            if span(S,0)>=m or span(S,1)>=n or span(S,1)<min_l:continue
            ct['caller_cases']+=1
            if conversion(B,H):ct['converted']+=1;continue
            b,h={(x%m,y%n) for x,y in B},{(x%m,y%n) for x,y in H}
            nn,uu=geom((m,n));s=uu(b)|h
            assert len(s)==len(S) and sum(len(nn(v)-s) for v in s)==c
            cap=4-w-int(remote)
            ok,nodes=solve(b,h,cap,(m,n));ct['nodes']+=nodes
            if not ok:ct['excluded']+=1;continue
            ct['survive']+=1;surv.append(dict(B=sorted(B),H=sorted(H),waste=w,cut=c,cap=cap,span=span(S,1)))
    return dict(m=m,n=n,min_l=min_l,counts=dict(ct),survivors=surv)
out=[]
with tempfile.TemporaryDirectory(prefix='torus-span-residual-') as tmp:
    # d6,l30: only two profile cases at a9 no remote. All possible exact B words.
    lines=run(tmp,'thin18',4,[(6,30,p) for p in (0,1)],True)
    stats,classes=shapes(lines,4,72,30,True)
    row=replay(classes,18,48,30)
    out.append(dict(tag='18_no_remote',stats=dict(stats),classes=len(classes),replay=[row]))
    print('18_no_remote',dict(stats),len(classes),row['counts'],flush=True)
    # a7 one remote w>=2: l>=19, side sum<=27, d<=8. Exact derived box.
    lines=run(tmp,'thin14',4,[(d,27-d,p) for d in range(3,9) for p in (0,1)])
    # allow C=54 as well; use separate function parameter by relaxing exact-cut test below.
    # This branch needs all C<=54, so call shapes with an even non-54 bound 55.
    stats,classes=shapes(lines,4,55,19)
    row=replay(classes,14,40,19,2,True)
    out.append(dict(tag='14_remote_high_waste',stats=dict(stats),classes=len(classes),replay=[row]))
    print('14_remote_high_waste',dict(stats),len(classes),row['counts'],flush=True)
    # Low waste, remote implies C=54. All boxes side sum<=27. Cover both caller
    # spans l>=9 /13; use actual aliasing in both orientations.
    lines=run(tmp,'cut54',1,[(d,27-d,p) for d in range(3,14) for p in (0,1)])
    stats,classes=shapes(lines,1,54,9)
    rows=[replay(classes,14,40,9,remote=True),replay(classes,18,48,13,remote=True)]
    out.append(dict(tag='remote_low_waste',stats=dict(stats),classes=len(classes),replay=rows))
    print('remote_low_waste',dict(stats),len(classes),[(r['m'],r['counts']) for r in rows],flush=True)
Path('torus-span-residual-bank.json').write_text(json.dumps(dict(status='PASS',scope='actual finite necessary derived planar cases, no claims from surviving words',cases=out),indent=2))
