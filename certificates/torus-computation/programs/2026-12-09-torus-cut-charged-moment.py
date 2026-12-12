"""Exact cut-budget intrinsic moment and unmatched charge bank.
Rectangle relaxation only; original-domain implication is the analytic proof.
"""
from pathlib import Path
from itertools import product
import json
B=36
N=91
bad=-10**9
box=[[bad]*N for _ in range(B+1)]
arg={}
small=0
for s in range(6,B+1):
    for w in range(3,s-2):
        l=s-w
        for p in (0,1):
            a=sorted(y for x,y in product(range(w),range(l))if (x+y)%2==p and y%2==0)
            b=sorted(y for x,y in product(range(w),range(l))if (x+y)%2==p and y%2==1)
            for u in range(max(len(a),len(b))+1):
                # Reserve u unused sites of either sign. Among the remaining
                # balanced pairs, largest positive and smallest negative
                # coordinate sums maximize one direction, and vice versa.
                lim=max(min(len(a)-u,len(b)),min(len(a),len(b)-u))
                if lim<0:continue
                z=max([0]+[max(sum(a[-k:])-sum(b[:k]),sum(b[-k:])-sum(a[:k]))for k in range(1,lim+1)])
                if z>box[s][u]:box[s][u]=z;arg[s,u]=[w,l,p,u]
            if w*l<=20:
                pts=[(x,y)for x,y in product(range(w),range(l))if (x+y)%2==p]
                # Independent subsets + every possible subset of the larger
                # sign's points retained in the balanced part.
                from itertools import combinations
                brute=[bad]*(max(len(a),len(b))+1)
                for mask in range(1<<len(pts)):
                    A=[y for i,(x,y)in enumerate(pts)if mask>>i&1 and y%2==0]
                    C=[y for i,(x,y)in enumerate(pts)if mask>>i&1 and y%2]
                    u=abs(len(A)-len(C));k=min(len(A),len(C))
                    if len(A)<len(C):A,C=C,A
                    z=max(abs(sum(t)-sum(C))for t in combinations(A,k))
                    brute[u]=max(brute[u],z)
                    small+=1
                for u,z in enumerate(brute):
                    lim=max(min(len(a)-u,len(b)),min(len(a),len(b)-u))
                    ref=max([0]+[max(sum(a[-k:])-sum(b[:k]),sum(b[-k:])-sum(a[:k]))for k in range(1,lim+1)])
                    assert z==ref
dp=[[bad]*N for _ in range(B+1)]
dp[0][0]=0
for s in range(1,B+1):
    dp[s]=dp[s-1].copy()
    for k in range(6,s+1):
        for u,z in enumerate(box[k]):
            if z==bad:continue
            for v,f in enumerate(dp[s-k][:N-u]):
                if f!=bad:dp[s][u+v]=max(dp[s][u+v],f+z)
assert dp[B][0]==468 and max(dp[B])==468
assert max(i for i,v in enumerate(dp[B])if v!=bad)==90
# Joint maximum, not simultaneous attainment claim for independently relaxed boxes.
result=dict(status='PASS',scope='Original even Delta<=1 moment transport necessary condition via rectangle relaxation; physical endpoint OPEN',box=box,bank=dp[B],balanced_max=468,unmatched_holes_max=90,independent_subset_controls=small,examples={str(q):max(0,2*q+6-468)for q in (233,501,1001,10001)})
Path('torus-cut-charged-moment.json').write_text(json.dumps(result,indent=2))
print('PASS moment',dp[B][0],'unmatched',90,'controls',small,flush=True)
