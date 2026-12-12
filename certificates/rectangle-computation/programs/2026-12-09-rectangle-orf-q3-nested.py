"""Reuse already certified complete q3 low-corner bank; exact nested thresholds."""
from pathlib import Path
from itertools import product
from collections import Counter
from functools import lru_cache
import struct,zlib,hashlib,json
def pin(p,s):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==s;return p
P=pin('evidence/rectangle-q3-perimeter-20261209/inputs/rectangle-q3-h7-potential.zlib','2a87d05544bbe4b9dafed6918d0bac132deb40480d9a0224b43adc87193f1f03')
raw=zlib.decompress(P.read_bytes());D=dict(struct.iter_unpack('<QB',raw));K=4**7
base=pin('evidence/rectangle-orf-q3-sharp-r2-20261209/inputs/q3-low-corners.txt','920db3e90eaf8e420df5843daef8e3954f297980032219e1223ac9c0b3e90498')
lines=base.read_text().splitlines();assert len(lines)==2834
s=pin('programs/2026-12-09-rectangle-orf-q3-sharp.py','56ff5a8be0e4a26ec7a747cefcca986ea54ddd82a3035610706d72987f3fe8b4').read_text()
s=s[s.index('def code(a):'):s.index('# Full literal verification')]
old='k=len(F);stats[k]+=1';new=old+';prices[k,base+cost+core_cost(F,T,L)]+=1'
assert s.count(old)==1;prices=Counter()
exec(compile(s.replace(old,new),'<pinned-original-extension>','exec'),globals())
for line in lines:
 _,c,w,s=line.split();c,w=int(c),int(w)
 cols=[tuple(map(int,s[j*7:(j+1)*7])) for j in range(8)]
 Q=tuple(map(int,s[56:]));A,B=cols[6:8];P=tuple(a[6] for a in cols[:7])
 search((),(),(),A,B,P,Q,0,c)
assert stats=={0:2834,1:402,2:114,3:16}
assert prices=={(0,26):8,(0,27):86,(0,28):416,(0,29):2324,(1,27):2,(1,28):42,(1,29):358,(2,28):10,(2,29):104,(3,29):16}
# All costs >=30 outside the original strict bank, or above an intermediate cap.
thresholds=[min([30]+[c for k,c in prices if k==depth]) for depth in range(5)]
assert thresholds==[26,27,28,29,30]
out=dict(status='PASS',price_histogram=[[k,c,n] for (k,c),n in sorted(prices.items())],thresholds=thresholds,min_dimensions=[14+2*k for k in range(5)],numerator_constants=[2*c-56 for c in thresholds],scope='All m,n>=14 by disjoint actual corner extensions; compatible exact (2,4)/(4,2) min>=18 and (4,4) min>=20; all five min>=22')
Path('rectangle-orf-q3-nested.json').write_text(json.dumps(out,indent=2));print(out,flush=True)
