"""Exact consequence check of the earlier complete cut<=36 shape table."""
from itertools import product
from math import isqrt
import json
hmax=[0,1,6,10,15,19,21,24,27,29,32,34]
wmin=[4*k-hmax[k] for k in range(1,12)]
assert wmin==[3,2,2,1,1,3,4,5,7,8,10]
assert max((w*h+1)//2 for w in range(3,16) for h in range(3,19-w))==41
# ceil perimeter lower, avoid floats.
def min_perimeter(area):
    return next(c for c in range(0,200,2) if c*c>=16*area)
assert min_perimeter(24)==20 and min_perimeter(12)==14
# w<=4 on every component in the all-small-cut branch; the large-k analytic bound is >=7.
opts=[(k,w) for k in range(1,12) for w in range(wmin[k-1],5)]
def cut_lb(k,w):
    return 20 if w==1 else 14 if w==2 else 12
rows=[]
for r in range(1,7):
    feasible=[]
    for pack in product(opts,repeat=r):
        cost=sum(w for k,w in pack)
        if cost>4:continue
        c=sum(cut_lb(k,w) for k,w in pack)
        if c>72:continue
        for E in range(5-cost):
            feasible.append((sum(k for k,w in pack),E,c))
    if feasible:
        rows.append(dict(r=r,maxK=max(k for k,e,c in feasible),maxE=max(e for k,e,c in feasible),minC=min(c for k,e,c in feasible)))
        if r==2:assert max(k for k,e,c in feasible if e>=1)==10
        if r==3:assert min(c for k,e,c in feasible if e>=1)==60
assert [(r['r'],r['maxK'],r['maxE']) for r in rows]==[(1,7,3),(2,11,2),(3,15,1)]
assert rows[2]['minC']==54
assert 38+2*12==62 and 38+12==50
print(json.dumps(dict(status='PASS',small_cut_relaxation=rows,scope='exact arithmetic consequences only; donor full shape DP reused, actual large-cut branch retained'),indent=2))
