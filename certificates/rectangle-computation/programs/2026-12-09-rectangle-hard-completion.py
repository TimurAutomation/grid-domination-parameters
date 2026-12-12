"""Direct q4 exact closure and complete 8x8 quotient distances."""
from pathlib import Path
import subprocess,json,hashlib,sys
from itertools import product
p=Path('programs/2026-12-08-rectangle-deficit-frontier-generic.rs')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='4a2643f73ff54dc6d2c453fdfe841f998b0dd4bdfebcbb5ceeedd08ceba90397'
s=p.read_text(encoding='utf-8');assert s.count('const Q:usize=10;')==1
Path('deficit-q4.rs').write_text(s.replace('const Q:usize=10;','const Q:usize=4;'),encoding='utf-8')
subprocess.run(['rustc','--edition=2021','-O','deficit-q4.rs','-o','deficit-q4.exe'],check=True)
subprocess.run([str(Path('deficit-q4.exe').resolve()),'5','18','18','q4-width5.txt'],check=True)
lines=[x.split() for x in Path('q4-width5.txt').read_text().splitlines()];vals=[int(z[2]) for z in lines if z[0]=='VALUE']
assert len(vals)==18
k=vals[-1];assert k in (84,85)
p=Path('evidence/rectangle-hard-residue-inverse-20261209/inputs/rectangle-hard-residue-inverse.json')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='d45f28be6e1cff9d58cf04879d43ff39eb8cfe20e54b2dccac574dc6c18f0248'
r=json.loads(p.read_bytes())['rows'][0]
if k==85:
 f=[a+b for a,b in zip(r['seeds'][0]['f'],r['ray'])]
else:
 from scipy.optimize import milp,Bounds,LinearConstraint
 import numpy as np
 N=90;A=np.array([[int(abs(i//18-j//18)+abs(i%18-j%18)<=1) for j in range(N)] for i in range(N)])
 sol=milp(np.zeros(N),integrality=np.ones(N),bounds=Bounds(0,4),constraints=LinearConstraint(np.vstack((A,np.ones(N))),np.r_[np.full(N,4),k],np.r_[np.full(N,np.inf),k]),options={'time_limit':6})
 f=None if sol.x is None else list(map(int,np.rint(sol.x)))
if f is not None:
 assert sum(f)==k and min(f)>=0
 assert all(sum(f[u*18+v] for u,v in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=u<5 and 0<=v<18)>=4 for i,j in product(range(5),range(18)))
out=dict(status='PASS',q4=dict(k=k,states=int(lines[0][3]),witness=f,values=vals))
Path('rectangle-hard-completion.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
print('5x18 q4 exact',k,'literal witness',f is not None,flush=True)
subprocess.run([sys.executable,'programs/2026-12-09-rectangle-8x8-transfer-quotient.py'],check=True)
subprocess.run(['rustc','--edition=2021','-O','programs/2026-12-09-rectangle-8x8-dial.rs','-o','8x8-dial.exe'],check=True)
subprocess.run([str(Path('8x8-dial.exe').resolve()),'rectangle-8x8-transfer-quotient.txt','rectangle-8x8-potential.bin','rectangle-8x8-costs.txt'],check=True)
out['8x8']=dict(costs=list(map(int,Path('rectangle-8x8-costs.txt').read_text().split())),potential_sha256=hashlib.sha256(Path('rectangle-8x8-potential.bin').read_bytes()).hexdigest())
Path('rectangle-hard-completion.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
