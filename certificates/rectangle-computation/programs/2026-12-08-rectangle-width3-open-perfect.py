"""Exact open-end identity, independent rational perfect census and missing residue seed."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import lcm
import ast, hashlib, json, re
import numpy as np
INF=2**29
A=[-612,144,-288,259,94,-15,-294,156,-82,44,-24,12,-6,4,-2,0]
B=[468,756,-115,-65,-338,215,153,220,-118,62,-32,18,-10,4,-2,2]
# Independent direct expansion of weighted original folded cross excess.
s=[0]*18;b=[0]*18;qc=-2
for j,(a,c) in enumerate(zip(A,B),1):
    for k in (j-1,j,j+1):s[k]+=a;b[k]+=c
    b[j]+=2*a;s[j]+=c;qc-=2*a+c
assert qc==0 and s[1:]==[0]*17
assert b[1:]==[1397 if j==2 else 567 if j==8 else 2 if j==17 else 0 for j in range(1,18)]
assert max(max(F(a,2),c) for a,c in zip(A,B))==756
def solve(n):
    M=[[F(0) for _ in range(2*n+1)] for _ in range(2*n)]
    for j in range(n):
        for k in (j-1,j,j+1):
            if 0<=k<n:M[j][k]=1;M[n+j][n+k]=1
        M[j][n+j]=2;M[n+j][j]=1;M[j][-1]=2;M[n+j][-1]=1
    for i in range(2*n):
        k=next(k for k in range(i,2*n) if M[k][i])
        M[i],M[k]=M[k],M[i]
        p=M[i][i];M[i]=[F(x,p) for x in M[i]]
        for k in range(2*n):
            if k!=i and M[k][i]:
                p=M[k][i];M[k]=[x-p*y for x,y in zip(M[k],M[i])]
    v=[row[-1] for row in M];d=lcm(*(x.denominator for x in v))
    return dict(n=n,denominator=d,minimum=str(min(v)),mass=str(sum(v)),s=[str(x) for x in v[:n]],b=[str(x) for x in v[n:]])
rows=[solve(n) for n in range(3,17)]
assert [r['n'] for r in rows if F(r['minimum'])>=0]==[4,5,14]
assert [r['denominator'] for r in rows if F(r['minimum'])>=0]==[3,2,9]
# Reuse exact donor functions without rerunning its already completed families.
donor=Path('programs/2026-12-08-rectangle-three-row-folded.py')
assert hashlib.sha256(donor.read_bytes()).hexdigest()=='8cb8302346b7aa75ebad1242d3065b302456071af651d66038eabdf04738265e'
tree=ast.parse(donor.read_text(encoding='utf-8'))
names={'lift','valid','domain','init','step','alternate','literal_witness'}
exec(compile(ast.Module(body=[x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name in names],type_ignores=[]),str(donor),'exec'))
for r in rows:
    if F(r['minimum'])<0:continue
    q=r['denominator'];cols=[(int(q*F(s)),int(q*F(b))) for s,b in zip(r['s'],r['b'])]
    phys,minimum,mass=lift(cols,q)
    assert minimum==q and 3*r['n']*q==sum(phys[j][i]+sum(phys[k][i] for k in (j-1,j+1) if 0<=k<r['n'])+sum(phys[j][k] for k in (i-1,i+1) if 0<=k<3) for j in range(r['n']) for i in range(3))
    r['literal_seed']=phys
oldfile=Path('demand-families-ALL-LENGTH-12-FAMILIES-20261208.md')
assert hashlib.sha256(oldfile.read_bytes()).hexdigest()=='6b51286e7c8001c98a066cbcce692ab3e023709de59f819b433e94eb8676eb09'
old={int(q):[int(x) for x in s.split(',')] for m,q,s in re.findall(r'^- \((\d+),(\d+)\): ([\d, ]+)$',oldfile.read_text(encoding='utf-8'),re.M) if int(m)==3}
pars={3:(1,5,11),4:(7,9,26),5:(14,5,18),6:(27,3,13),7:(12,1,5),8:(9,4,23),9:(23,9,58),10:(88,36,259)}
seed={}
for q,(a,t,b) in pars.items():
    n=14
    if n<a:seed[q]=old[q][n-1]
    else:k,r=divmod(n-a,t);seed[q]=old[q][a+r-1]+k*b
    assert seed[q]>=(94*q+8)//9
witnesses={}
for q in (20,):
    n=14;P,ms,need=domain(q);dp=init(ms)
    for _ in range(n):
        nxt=step(dp,q,ms,need);assert np.array_equal(nxt,alternate(dp,q,P,ms,need));dp=nxt
    w=literal_witness(q,n,P,ms,need)
    assert w['weight']==int(dp[:,0].min())
    witnesses[q]=w
out=dict(status='PASS',identity={'A':A,'B':B,'max':756},perfect_census=rows,prior_exact_seeds=seed,new_seeds=witnesses)
Path('rectangle-width3-open-perfect.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
print(json.dumps({'perfect_lengths':[r['n'] for r in rows if F(r['minimum'])>=0],'seed':seed,'new_seeds':witnesses},ensure_ascii=False))
