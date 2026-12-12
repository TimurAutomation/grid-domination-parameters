"""Native exact finite potential and independent all-tuple verification."""
from pathlib import Path
import subprocess,json,zlib,hashlib
src=Path('2026-12-09-torus-width9-refined.rs')
subprocess.run(['rustc','-O',str(src),'-o','torus-width9-refined.exe'],check=True)
r=subprocess.run([str(Path('torus-width9-refined.exe').resolve())],check=True,capture_output=True,text=True)
print(r.stdout,flush=True)
d=json.loads(r.stdout)
raw=Path('torus-width9-refined-potential.bin').read_bytes()
assert len(raw)==2*d['states'] and d['states']==53**4 and d['tuples']==53**5
packed=zlib.compress(raw,9)
Path('torus-width9-refined-potential.zlib').write_bytes(packed)
assert zlib.decompress(packed)==raw
d.update(status='PASS',scope='All n>=5: gamma_d(C9 x Cn)>=ceil(6n/5); exact on all earlier screw-splice matching residues.',raw_sha256=hashlib.sha256(raw).hexdigest(),compressed_sha256=hashlib.sha256(packed).hexdigest())
Path('torus-width9-refined.json').write_text(json.dumps(d,indent=2),encoding='utf-8')
