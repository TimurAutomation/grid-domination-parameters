"""Solver-free native replay of the full q3 joint end proof.
Independent C++ discovery pinned exact histogram, bank SHA and state counts.
"""
from pathlib import Path
import zlib,hashlib,subprocess,json
P=Path('evidence/rectangle-q3-perimeter-20261209/inputs/rectangle-q3-h7-potential.zlib')
assert hashlib.sha256(P.read_bytes()).hexdigest()=='2a87d05544bbe4b9dafed6918d0bac132deb40480d9a0224b43adc87193f1f03'
raw=zlib.decompress(P.read_bytes())
assert hashlib.sha256(raw).hexdigest()=='865606183214e5cb921e44f98eceff4690bcc634850d743548dc89e476ef3241'
Path('q3-pot.raw').write_bytes(raw)
subprocess.run(['rustc','--edition=2021','-O','programs/2026-12-09-rectangle-orf-q3-final-paired.rs','-o','q3-final-paired.exe'],check=True,timeout=40)
subprocess.run([str(Path('q3-final-paired.exe').resolve())],check=True,timeout=180)
raw=Path('q3-paired-full.raw').read_bytes()
sha=hashlib.sha256(raw).hexdigest();assert sha=='7af4dd2cc23e7af1ef0c50e67c37ee281bb95e110c696bb94a5b6761f58bf46d'
Path('rectangle-q3-final-paired-bank.zlib').write_bytes(zlib.compress(raw,9))
out=dict(status='PASS',full_histogram=dict(zip(range(26,34),[8,86,416,2324,11750,46400,165881,530762])),words=757627,interfaces=682196,bank_raw_sha256=sha,backward_counts=[88389,82731,85835,81236,73437,51064],paired_paths={14:[1036,2,0],16:[186,1,0],19:[2080,0]},finite={14:dict(states=2067,matches=0),16:dict(states=4,matches=0)},scope='q3 exact five compatible residue classes all min>=14; all other original domains remain open')
out['words']=sum(out['full_histogram'].values())
for a,b,e in [(1,4,8),(2,4,4),(4,1,8),(4,2,4),(4,4,6)]:
 X=3*a*b+2*(a+b);assert (X+e)%5==0 and (X+8)//5==(X+e)//5
# For the finite rectangles strict total charges are at most114 and118.
assert (3*14*14+2*28)==644 and 5*129-644==1
assert (3*14*16+2*30)==732 and 5*147-732==3
Path('rectangle-q3-final-paired.json').write_text(json.dumps(out,indent=2));print(out,flush=True)
