from pathlib import Path
import json,struct,zlib
from collections import Counter
K=19683;rev=lambda k:(k%K)*K+k//K
D=dict(struct.iter_unpack('<QB',zlib.decompress(Path('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib').read_bytes())))
E=lambda k:D.get(rev(k),0)-D.get(k,0)
s=[sum((k//3**i)%3 for i in range(9)) for k in range(K)]
def shift(a,b):return -324+2*(s[a%K]+s[b%K]-s[a//K]-s[b//K])-E(a)-E(b)
def cost(a,b):return 36+(shift(a,b)-36)%10
d=json.loads(Path('rectangle-square18-branches.json').read_bytes());one=[z for z in d['one'] if cost(*z[:2])+z[-1]<=44];opp=[z for z in d['opposite'] if cost(*z[:2])+cost(*z[2:4])+z[-1]<=74]
print('ONE',len(one),Counter((x[-1],cost(*x[:2])) for x in one))
print('OPP',len(opp),Counter((x[-1],cost(*x[:2]),cost(*x[2:4])) for x in opp))
print('ADJ',[(a,b,c,(-648+2*(s[a%K]+s[b%K]-s[a//K]-s[b//K])-E(a)-E(b))%10) for a,b,c in d['adjacent']])
Path('rectangle-square18-modular.json').write_text(json.dumps(dict(one=one,opposite=opp,adjacent=d['adjacent'])))
