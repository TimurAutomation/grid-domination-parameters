"""Native positive-only path search, checked literal witness for every output."""
from pathlib import Path
from itertools import product
import subprocess,zlib,hashlib,json
p=Path('torus-width9-refined-potential.zlib')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='4efb22ba9078e70166fb0f374d6f21ef5c19d8125c0e2fb010d0af81426308a6'
Path('width9-pinned-potential.bin').write_bytes(zlib.decompress(p.read_bytes()))
subprocess.run(['rustc','-O','2026-12-09-torus-width9-root.rs','-o','torus-width9-root.exe'],check=True)
subprocess.run([str(Path('torus-width9-root.exe').resolve())],check=True)
rows=json.loads(Path('torus-width9-root-witnesses.json').read_text())
for row in rows:
 n=row['n'];w=row['word'];assert len(w)==n and w[:4]==[8,128,34,0]
 T={(i,j) for i,j in product(range(9),range(n)) if w[j]>>i&1}
 assert len(T)==(6*n+4)//5
 for i,j in product(range(9),range(n)):
  if (i,j) in T or any(((i+a)%9,(j+b)%n) in T for a,b in ((1,0),(-1,0),(0,1),(0,-1))):continue
  assert sum(((i+a)%9,(j+b)%n) in T for a,b in ((2,0),(-2,0),(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1)))>=2
print('EXACT literal root witnesses', [x['n'] for x in rows],flush=True)
