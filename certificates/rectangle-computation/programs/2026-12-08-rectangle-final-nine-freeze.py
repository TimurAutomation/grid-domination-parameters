"""Compact exact literal full-grid collar banks, frozen for independent replay."""
from pathlib import Path
import json,zlib,hashlib
d=json.loads(Path('rectangle-final-nine-collars.json').read_bytes())
f=json.loads(Path('rectangle-final-nine-core-filter.json').read_bytes())
meta={}
payload=bytearray()
for name,rows in d.items():
 m,n=map(int,name.split('x'));rec=dict(B=rows['B'],a=rows['a'],b=rows['b'])
 for label,bank in [('raw',rows['collars']),('filtered',f[name]['collars'])]:
  out=[]
  for row in bank:
   a=bytearray([3])*(m*n)
   for k,v in row:a[k]=v
   out.append(bytes(a))
  assert len(set(out))==len(out)
  r=b''.join(sorted(out));rec[label]=dict(start=len(payload),size=len(r),count=len(out),sha256=hashlib.sha256(r).hexdigest())
  payload.extend(r)
 meta[name]=rec
Path('rectangle-final-nine-banks.zlib').write_bytes(zlib.compress(payload,9))
Path('rectangle-final-nine-banks.json').write_text(json.dumps(meta,indent=2))
print('COMPACT BANK',len(payload),Path('rectangle-final-nine-banks.zlib').stat().st_size,[(k,v['raw']['count'],v['filtered']['count']) for k,v in meta.items()])
