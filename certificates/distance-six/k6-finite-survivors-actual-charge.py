from pathlib import Path
import hashlib,json
src=Path('atom-pairs.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='28a0e6568f2a3b7080852baf61e71c4d32e9da41fc485f5f25c10bcd54592c2d'
ns={};exec(compile(src.read_text(encoding='utf-8').split('\ndef pair_refine')[0],str(src),'exec'),ns)
p=Path('k6-bounded-underpaid-components-replay.json')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='78d05b9e0b36ce1cb5d86e9f0fba387c0314304b6f81c7e08d1a5533dd0dd2e6'
d=json.loads(p.read_bytes()); assert len(d['rows'])==17
out=[]
for row in d['rows']:
 for r in row['residuals']:
  G=frozenset(map(tuple,r['G'])); assert r['singleton_cap']==0 and len(G)<=5
  a=ns['adaptive'](G);out.append(a);print(a,flush=True)
assert len(out)==3
Path('k6-finite-survivors-actual-charge-recomputed.json').write_text(json.dumps(dict(status='PASS',scope='whole G2 no singleton debt, original adaptive actual physical leaf bank',rows=out),separators=(',',':'))+'\n')
