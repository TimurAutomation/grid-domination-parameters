"""Exact constructive upper bounds, q=1..5 and general demand.
No solver: explicit residue cover, side repair groups, actual open-grid check."""
import numpy as np
from itertools import product
from math import ceil
from pathlib import Path
import json,hashlib,time

def templates(r,slope,colors):
    inv=pow(slope,-1,5); R={x*inv%5 for x in colors}
    if r==1:return [(next(iter(R)),)]
    if r==2:return next([(t,t+d)] for t in sorted(R) for d in (1,2) if (t+d)%5 in R)
    if r==3:
        for t in sorted(R):
            if {(t+j)%5 for j in range(3)}==R:return [(t,t+1,t+2)]
        for t in sorted(R):
            if (t+1)%5 in R:return [(t,t+1),(next(iter(R-{t,(t+1)%5})),)]
    if r==4:
        t=(next(iter(set(range(5))-R))+1)%5
        return [(t,t+1),(t+2,t+3)]
    raise AssertionError('missing group')
def U(m,n,r):
    return [0,(m*n+2*m+2*n)//5,(2*m*n+2*m+2*n+6)//5,(3*m*n+2*max(m,n)+4*min(m,n)+6)//5,(4*m*n+4*m+4*n+8)//5,m*n+2*((m+2)//3)+2*((n+2)//3)][r]
def cross(f):
    z=f.copy();z[:-1]+=f[1:];z[1:]+=f[:-1];z[:,:-1]+=f[:,1:];z[:,1:]+=f[:,:-1]
    return z
def literal_check(f,q):
    m,n=f.shape
    assert min(f.ravel())>=0 and max(f.ravel())<=q
    for i in range(m):
        for j in range(n):
            assert sum(int(f[x,y]) for x,y in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=x<m and 0<=y<n)>=q
def add_side(f,side,t):
    if side==0:f[0,t]+=1
    elif side==1:f[-1,t]+=1
    elif side==2:f[t,0]+=1
    else:f[t,-1]+=1
def witness(m,n,r,phi):
    colors={1:{0},2:{0,1},3:({0,2,4} if n>=m else {0,1,2}),4:{0,1,2,3}}[r]
    f=np.isin((np.arange(m)[:,None]+2*np.arange(n)[None,:]+phi)%5,list(colors)).astype(np.int32)
    raw=int(f.sum())
    for L,slope,off,side in [(n,2,-1,0),(n,2,m,1),(m,1,-2,2),(m,1,2*n,3)]:
        inv=pow(slope,-1,5)
        gs=templates(r,slope,colors)
        assert sorted(x%5 for g in gs for x in g)==sorted(x*inv%5 for x in colors)
        for group in gs:
            shift=(-inv*(off+phi))%5
            span=group[-1]-group[0]; start=(group[0]+shift)%5
            assert 0<=span<=2
            for t in range(start+5*((-span-start+4)//5),L,5):
                retained=[t+g-group[0] for g in group if 0<=t+g-group[0]<L]
                if not retained:continue
                center=max(0,min(L-1,t+span//2))
                assert all(abs(x-center)<=1 for x in retained)
                add_side(f,side,center); raw+=1
    f=np.minimum(f,r)
    assert np.min(cross(f))>=r and int(f.sum())<=raw
    return f,raw
def five(m,n):
    f=np.ones((m,n),dtype=np.int32)
    for L,side in ((n,0),(n,1),(m,2),(m,3)):
        for t in range(0,L,3):add_side(f,side,t+(min(3,L-t)-1)//2)
    assert np.min(cross(f))>=5 and int(f.sum())==U(m,n,5)
    return f
def best(m,n,r):
    ws=[witness(m,n,r,p) for p in range(5)]
    # Exact phase average bound before capping.
    total=sum(x[1] for x in ws)
    numer={1:m*n+2*m+2*n,2:2*m*n+2*m+2*n+6,3:3*m*n+2*max(m,n)+4*min(m,n)+6,4:4*m*n+4*m+4*n+8}[r]
    assert total<=numer
    idx=min(range(5),key=lambda p:int(ws[p][0].sum()))
    assert int(ws[idx][0].sum())<=U(m,n,r)
    return ws[idx][0],idx
examples=[];arrays={};num_rect=num_phase=num_general=0
pairs=list(product(range(3,18),repeat=2))+[(11,200),(50,50),(75,75),(100,100),(150,150),(200,200)]
selected={(11,11),(11,200),(50,50),(75,75),(100,100),(150,150),(200,200)}
for m,n in pairs:
    fs=[np.zeros((m,n),dtype=np.int32)]
    for r in range(1,5):
        f,phi=best(m,n,r); fs.append(f);num_phase+=5
        if (m,n) in selected:
            literal_check(f,r)
            if r==2:
                arrays[f'm{m}n{n}q2']=f.astype(np.uint8)
                examples.append(dict(m=m,n=n,formula=U(m,n,2),actual_weight=int(f.sum()),phase=phi))
    fs.append(five(m,n));num_rect+=1
    for q in (3,5,6,7,8,9,10,11,13,17,25):
        t,r=divmod(q,5)
        f=t*fs[5]+fs[r]
        assert int(f.sum())<=t*U(m,n,5)+U(m,n,r)
        assert np.min(cross(f))>=q and np.max(f)<=q
        num_general+=1
f=arrays['m50n50q2'].astype(np.int32)
pos=next((i,j) for i in range(3,47) for j in range(3,47) if f[i,j]>0)
f[pos]-=1
assert np.min(cross(f))<2
np.savez_compressed('rectangle-construction-witnesses.npz',**arrays)
with np.load('rectangle-construction-witnesses.npz',allow_pickle=False) as z:
    assert all(np.array_equal(z[k],v) for k,v in arrays.items())
r=dict(status='PASS',rectangles=num_rect,phase_witnesses=num_phase,general_demand_witnesses=num_general,examples=examples,mutation_rejected=True,archive_sha256=hashlib.sha256(Path('rectangle-construction-witnesses.npz').read_bytes()).hexdigest(),boundary='Exact feasible upper witnesses; universal proof via residue groups/phase average, not optimum claims.')
Path('rectangle-construction-certificate.json').write_text(json.dumps(r,indent=2),encoding='utf-8')
print(json.dumps(r))
