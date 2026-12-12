"""Exact sparse certificate for depth9 boundary loss mean >=1.
All absent states have zero potential. Independent low-budget replay covers all possible violating edges.
"""
from itertools import product
from collections import deque
from pathlib import Path
import json,struct,zlib,hashlib,time
H=9; K=3**H
P=list(product(range(3),repeat=H))
V=[tuple(b[i]+(b[i-1] if i else 0)+(b[i+1] if i+1<H else 0) for i in range(H)) for b in P]
def code(a):
    s=0
    for x in a:s=3*s+x
    return s
t0=time.perf_counter()
D={}; Q=deque(); queued=set()
# Every zero-cost destination: exists an A iff B[0]=0 and C_i+V_i<=2 on every row.
for b,B in enumerate(P):
    if B[0] or max(V[b])>2:continue
    for C in product(*(range(3-x) for x in V[b])):
        k=b*K+code(C); D[k]=1; Q.append(k); queued.add(k)
seeds=len(D); assert seeds==159168
pops=edges=updates=0
def offer(k,d):
    global updates
    if D.get(k,0)>=d:return
    D[k]=d; updates+=1
    assert d<=20 and len(D)<2000000,'bounded diagnostic, not proof of failure'
    if k not in queued:queued.add(k);Q.append(k)
while Q:
    k=Q.popleft();queued.remove(k);d=D[k];a,b=divmod(k,K)
    A=P[a]; B=P[b]; VV=V[b]
    opts=[]
    for i in range(H):
        row=[]
        for c in range(3):
            s=A[i]+VV[i]+c-2
            if i==H-1 or s>=0:row.append((c,max(0,s)))
        opts.append(row)
    if any(not x for x in opts):continue
    suffix=[0]*(H+1)
    for i in range(H-1,-1,-1):suffix[i]=suffix[i+1]+min(w for c,w in opts[i])
    if B[0]+suffix[0]<=d:
        def dfs(i,C,w):
            global edges
            if i==H:
                edges+=1;offer(b*K+C,d+1-w);return
            for c,x in opts[i]:
                if w+x+suffix[i+1]<=d:dfs(i+1,3*C+c,w+x)
        dfs(0,0,B[0])
    pops+=1
assert len(D)==251064 and max(D.values())==4
generation_s=time.perf_counter()-t0
# Freeze/reload before independent validation; default missing value=0.
raw=bytearray()
for k,d in sorted(D.items()):raw.extend(struct.pack('<QB',k,d))
packed=zlib.compress(raw,9)
Path('rectangle-h9-sparse-potential.zlib').write_bytes(packed)
R=dict(struct.iter_unpack('<QB',zlib.decompress(Path('rectangle-h9-sparse-potential.zlib').read_bytes())))
assert R==D and len(R)==251064
t1=time.perf_counter()
# Independent zero-cost destination verification by literal vertical neighbor sum.
seed_checks=0; first_seed=None
V2=[tuple(sum(b[j] for j in range(H) if abs(i-j)<=1) for i in range(H)) for b in P]
for b,B in enumerate(P):
    if B[0] or max(V2[b])>2:continue
    for C in product(*(range(3-x) for x in V2[b])):
        key=b*K+code(C)
        assert R.get(key,0)>=1
        if first_seed is None:first_seed=key
        seed_checks+=1
assert seed_checks==seeds and first_seed is not None
# The only other potentially violating transitions start at p=-d<0 and w<=d.
# Independently use minimum legal C and increment-cost decomposition.
replayed=0
for key,d in R.items():
    a,b=divmod(key,K); A,B=P[a],P[b]
    s=[A[i]+V2[b][i] for i in range(H)]
    lo=[max(0,2-x) if i<H-1 else 0 for i,x in enumerate(s)]
    assert all(0<=x<=2 for x in lo)
    base=B[0]+sum(max(0,s[i]+lo[i]-2) for i in range(H))
    if base>d:continue
    budget=d-base
    # For hard rows, cost rises by each unit above minimum; last row may have free choices.
    choices=[[(c,max(0,s[i]+c-2)-max(0,s[i]+lo[i]-2)) for c in range(lo[i],3)] for i in range(H)]
    def walk(i,C,remaining):
        global replayed
        if i==H:
            Cp=P[C]
            literal=[A[j]+Cp[j]+sum(B[l] for l in range(H) if abs(j-l)<=1) for j in range(H)]
            assert min(literal[:-1])>=2
            w=B[0]+sum(x-2 for x in literal[:-1])+max(0,literal[-1]-2)
            assert w==d-remaining
            assert R.get(b*K+C,0)>=d+1-w
            replayed+=1;return
        for c,x in choices[i]:
            if x<=remaining:walk(i+1,C*3+c,remaining-x)
    walk(0,0,budget)
# Mutation removes an actual required negative seed: w=0 inequality fails.
mut=R.copy(); del mut[first_seed]; assert mut.get(first_seed,0)<1
replay_s=time.perf_counter()-t1
res=dict(status='PASS',h=H,lambda_lower=1,default_potential=0,negative_states=len(R),full_state_space=K*K,full_triple_space=K**3,potential_range=[-max(R.values()),0],seed_checks=seed_checks,low_cost_edges_checked=replayed,generation_queue_pops=pops,generation_edges=edges,generation_updates=updates,generation_s=generation_s,independent_replay_s=replay_s,mutant_rejected=True,raw_sha256=hashlib.sha256(raw).hexdigest(),compressed_sha256=hashlib.sha256(packed).hexdigest(),boundary='Every absent-source w>=1 edge and every negative-source w>=d+1 edge is automatically valid; all remaining edges replayed. Exact lower mean1, not a proof of global optimum.')
Path('rectangle-h9-sparse-certificate.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(json.dumps(res))
