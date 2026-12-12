"""Independent bitmask replay of low-cost interface necessary pair charges.
No use of star/square coefficients, prior census script, or solver status.
"""
from itertools import combinations
import json
from pathlib import Path
m=22;M=(1<<m)-1;A=sum(1<<x for x in range(m) if x%2)
def rot(v,d):return ((v<<d)|(v>>(m-d)))&M
def tr(v):return (v^rot(v,1)).bit_count()
def norm(R):return min(tuple(rot(v,d) for v in R) for d in range(0,m,2))
I={rot((1<<l)-1,x) for l in range(1,m) for x in range(m)}
J=set()
for x,y,z,w in combinations(range(m),4):
    b=((1<<(y-x))-1)<<x|((1<<(w-z))-1)<<z
    J.update((b,M^b))
assert len(I)==462 and len(J)==14630
banks=[{norm((v,)) for v in I|J},{norm((v,w)) for v in I for w in I if w&~v==0}]
assert list(map(len,banks))==[1372,3542]
out=[]
for i,bank in enumerate(banks,1):
    best={}; counts={}; impossible=0
    for R in sorted(bank):
        L=len(R)
        S=lambda y:M if y<=0 else 0 if y>L else R[y-1]
        P=lambda y:S(y)^(A if y%2 else M^A)
        # Possible tower bits: every actual selected vertex makes all four neighbors positive.
        B={y:P(y-1)&P(y+1)&rot(P(y),1)&rot(P(y),m-1) for y in range(-5,L+6)}
        F={y:0 for y in B};bad=False
        for y in range(-4,L+5):
            cand=[rot(B[y],1),rot(B[y],m-1),B[y-1],B[y+1]]
            if P(y)&~(cand[0]|cand[1]|cand[2]|cand[3]):bad=True;break
            for j in range(4):
                z=P(y)&cand[j]&~(cand[(j+1)%4]|cand[(j+2)%4]|cand[(j+3)%4])
                if j==0:F[y]|=rot(z,m-1)
                if j==1:F[y]|=rot(z,1)
                if j==2:F[y-1]|=z
                if j==3:F[y+1]|=z
        if bad:impossible+=1;continue
        assert all(F[y]&~B[y]==0 for y in F)
        X=sum((P(y)&P(y+1)).bit_count() for y in range(0,L+1))+sum((P(y)&rot(P(y),1)).bit_count() for y in range(1,L+1))
        O=0
        for y in range(-1,L+3):
            masks=[rot(F[y],1),rot(F[y],m-1),F[y-1],F[y+1]]
            O+=sum(x.bit_count() for x in masks)-(masks[0]|masks[1]|masks[2]|masks[3]).bit_count()
        c=m+sum(tr(v) for v in R);val=4*O+2*X
        counts[c]=counts.get(c,0)+1
        if c not in best or val<best[c][0]:best[c]=(val,O,X,R)
    out.append(dict(p=i,words=len(bank),mandatory_rejected=impossible,counts=counts,minima={str(c):dict(charge=v[0],overlaps=v[1],X=v[2],rows=v[3]) for c,v in best.items()}))
assert out[0]['minima']['24']['charge']==84
assert out[0]['minima']['26']['charge']==out[1]['minima']['26']['charge']==58
assert out[1]['mandatory_rejected']==882
# Two interfaces: each costs at least24, total C<=54.
# If cost24, charge84 alone > C+16. Otherwise min cost26, other <=28;
# pairing of identical columns gives X_other>=11-floor(H_other/2)>=8.
for c1,c2 in ((24,24),(24,26),(24,28),(24,30),(26,26),(26,28)):
    assert c1+c2<=54
    assert (84 if c1==24 else 58+2*(11-(c2-22)//2))>c1+c2+16
result=dict(status='PASS',scope='complete low-cost interfaces; independent actual pair budget proof',banks=out)
Path('torus-winding-pair-budget-replay.json').write_text(json.dumps(result,indent=2))
print(json.dumps(result))
