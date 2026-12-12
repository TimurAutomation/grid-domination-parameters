"""Exact complete C<34 q3 base-corner bank for paired end proof.
An admissible strict end of total charge<60 must have both corner C<34.
"""
from pathlib import Path
import struct,zlib,hashlib,subprocess,json
from collections import Counter
P=Path('evidence/rectangle-q3-perimeter-20261209/inputs/rectangle-q3-h7-potential.zlib')
assert hashlib.sha256(P.read_bytes()).hexdigest()=='2a87d05544bbe4b9dafed6918d0bac132deb40480d9a0224b43adc87193f1f03'
raw=zlib.decompress(P.read_bytes());assert hashlib.sha256(raw).hexdigest()=='865606183214e5cb921e44f98eceff4690bcc634850d743548dc89e476ef3241'
Path('q3-pot.raw').write_bytes(raw)
D=dict(struct.iter_unpack('<QB',raw));K=4**7
subprocess.run(['rustc','--edition=2021','-O','programs/2026-12-09-rectangle-orf-q3-paired-census.rs','-o','q3-paired-census.exe'],check=True,timeout=25)
subprocess.run([str(Path('q3-paired-census.exe').resolve())],check=True,timeout=75)
def code(a):
 v=0
 for x in a:v=4*v+x
 return v
def d(a,b):return D.get(code(a)*K+code(b),0)
hist=Counter();states={};small=[]
from itertools import product
for line in Path('q3-paired-corners.txt').read_text().splitlines():
 _,c,w,s=line.split();c,w=int(c),int(w);assert len(s)==63
 cols=[tuple(map(int,s[j*7:(j+1)*7])) for j in range(8)]
 Q=tuple(map(int,s[56:]));A,B=cols[6:8];P=tuple(a[6] for a in cols[:7])
 F={(i,j):cols[j][i] for i in range(7) for j in range(8)}
 F.update({(7,j):Q[j] for j in range(7)})
 sums=[sum(F.get((i+a,j+b),0) for a,b in ((0,0),(1,0),(-1,0),(0,1),(0,-1))) for i,j in product(range(7),repeat=2)]
 assert min(sums)>=3
 assert w==sum(x-3 for x in sums)+sum(F[i,0]+F[0,i] for i in range(7))
 assert c==2*w-(d(B,A)-d(A,B))-(d(Q,P)-d(P,Q))
 assert 26<=c<34
 hist[c]+=1
 key=(code(A),code(B),code(P),code(Q));states[key]=min(c,states.get(key,34))
 if c<30:small.append(line)
assert hashlib.sha256(('\n'.join(sorted(small))+'\n').encode()).hexdigest()=='0c4d6e18185eea4da44f976737b84412b46266a4d04d5ce1345dc99eebbb3b9f'
payload=b''.join(struct.pack('<4HB',*key,c) for key,c in sorted(states.items()))
Path('rectangle-q3-paired-bank.zlib').write_bytes(zlib.compress(payload,9))
out=dict(status='PASS',hist=dict(hist),words=sum(hist.values()),distinct_states=len(states),raw_sha=hashlib.sha256(payload).hexdigest(),low_bank_replay=True,scope='Complete necessary C<34 local corner bank; not global endpoint by itself')
Path('rectangle-q3-paired-bank.json').write_text(json.dumps(out,indent=2));print(out,flush=True)
