"""Exact arithmetic bridge from actual cut-component and pure-band theorems.
No geometric sampling is used for the infinite bound.
"""
from pathlib import Path
from itertools import product
import json,hashlib
root=Path(__file__).resolve().parent
def read(n,h):
    b=(root.parent/n).read_bytes()
    assert hashlib.sha256(b).hexdigest()==h
    return json.loads(b)
small=read('evidence/torus-delta1-small-component-20261210/inputs/torus-delta1-small-component.json','6a585c7255beeb9ec519ad1a6e7db59026e1e8d9d668854d06d25c2dc0d0dff6')
low=read('evidence/torus-delta1-low-interface-20261210/inputs/torus-delta1-low-interface.json','10e94978dec784305cf843642049c231f96e1bf824f688349a00e9d0a994512d')
assert small['classes']==1756 and all(not row['survivors'] for row in small['small']+small['cut52'])
assert all(row['min_slack']>2880-40*(row['m']+row['c']) and not row['survivors'] for row in low['rows'])
assert len(low['rows'])==6
out=[];exact=[]
for a in (7,9):
    m=2*a
    # tag, #bands (upper), min C, vertical/2 or box-width overhead.
    cases=[('one_planar',1,38,3),
           ('one_spanning',1,2*m+6,m),
           ('one_spanning_one_planar',2,2*m+26,m+3),
           ('two_spanning',2,4*m+12,2*m)]
    for s in (0,1):
        cases.append(('two_type_changes_same_'+str(s),2+s,2*(m+6)+20*s,m+3*s))
    assert 4*(m+6)>72 and 2*(m+6)+2*20>72
    results=[]
    for tag,R,minC,over in cases:
        candidates=[]
        for C in range(minC,73,2):
            # A common actual cut pays for both all marked rows and the anchor count.
            for p in range(max(0,C//2-over)+1):
                k4=(72-C)//18
                k3=(2880-40*C)//384
                n4=p+(a+9)*R+(a+10)*k4
                n3=p+(a+7)*R+(a+10)*k3
                candidates.append((min(n4,n3),C,p,n4,n3))
        if candidates:results.append(dict(case=tag,max_length=max(candidates)[0],argmax=max(candidates)))
    best=max(x['max_length'] for x in results)
    assert best=={7:62,9:63}[a],results
    out.append(dict(a=a,m=m,maximum_Delta1_length=best,cases=results))
    for j in range(-4,5):
        n=8*a+4*j
        if n<64:continue
        b=n//2
        assert b%2==0 and 4*(a-2)<=b<=4*(a+2)
        area=a*n//4
        source_upper=2*((m+3)//4)*((n+3)//4)
        assert source_upper-area==n//4
        exact.append(dict(m=m,n=n,j=j,source_bounds=[area,source_upper],before=[area+1,area+2],after=[area+2,area+2]))
assert len(exact)==10
p=Path('torus-delta1-pure-band-bound.json')
p.write_text(json.dumps(dict(status='PASS',scope='exact arithmetic composition of proved geometric cases; no extrapolation',bounds=out,exact=exact),indent=2))
print(p.read_text())
