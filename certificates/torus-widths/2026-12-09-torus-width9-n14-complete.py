"""Complete exact final n14 projected-cycle census and physical wildcard lift."""
from pathlib import Path
from itertools import product
import zlib,hashlib,subprocess,json
p=Path('torus-width9-refined-potential.zlib')
c=Path('torus-width9-zero-core.txt')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='4efb22ba9078e70166fb0f374d6f21ef5c19d8125c0e2fb010d0af81426308a6'
assert hashlib.sha256(c.read_bytes()).hexdigest()=='c9628f7a5bcd97ebf1ef44dc75544d28eb39ee8feeccd49e2e94c58dadfe64f6'
Path('width9-pinned-potential.bin').write_bytes(zlib.decompress(p.read_bytes()))
Path('width9-pinned-core.txt').write_bytes(c.read_bytes())
subprocess.run(['rustc','-O','2026-12-09-torus-width9-n14-complete.rs','-o','torus-width9-n14-complete.exe'],check=True)
subprocess.run([str(Path('torus-width9-n14-complete.exe').resolve())],check=True)
d=json.loads(Path('torus-width9-n14-complete.json').read_text())
M=[x for x in range(512) if x.bit_count()<=2]
def valid(w):
 for i,j in product(range(9),range(14)):
  if w[j]>>i&1:continue
  if any(w[(j+b)%14]>>((i+a)%9)&1 for a,b in ((1,0),(-1,0),(0,1),(0,-1))):continue
  if sum(w[(j+b)%14]>>((i+a)%9)&1 for a,b in ((2,0),(-2,0),(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1)))<2:return False
 return True
def cardinal(x):return M[x].bit_count() if x<46 else x-43
checks=0;hist={};witness=None
for a in d['abstract_root_words']+d['abstract_noncore_words']:
 assert len(a)==14 and sum(map(cardinal,a))==17
 wild=[j for j,x in enumerate(a) if x>=46]
 hist[len(wild)]=hist.get(len(wild),0)+1
 options=[[M[x]] if x<46 else [m for m in range(512) if m.bit_count()==cardinal(x)] for x in a]
 for w in product(*options):
  checks+=1
  if valid(w):witness=list(w);break
 if witness is not None:break
 assert checks<20000000,'bounded literal lift; no conclusion'
print('complete abstract root/noncore counts',len(d['abstract_root_words']),len(d['abstract_noncore_words']),'literal lifts',checks,'wild histogram',hist,'witness',witness,flush=True)
d.update(status='PASS',literal_lift_checks=checks,wildcard_histogram=hist,actual_witness=witness,verdict='FEASIBLE' if witness is not None else 'UNSAT_COMPLETE')
Path('torus-width9-n14-final.json').write_text(json.dumps(d,indent=2))
