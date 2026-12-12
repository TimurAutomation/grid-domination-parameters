"""Reuse exact conditional ring charges; exploit each of four phase budgets separately."""
import runpy
from pathlib import Path
from itertools import product
import json
g=runpy.run_path(str(Path(__file__).with_name('2026-12-06-bad-triple-conditional-charge.py')))
ring=g['ring'];V=g['V'];xy=g['xy'];dirs=g['dirs'];diag=g['diag'];square=g['square'];star=g['star'];bits=g['bits'];t0=g['t0'];t1=g['t1']
support=[(x+u,y+v) for x,y in dirs for u,v in xy]+[(x+xy[k][0],y+xy[k][1]) for x,y,k in diag]
out=[]
for row in ring['rows']:
 C=set(map(tuple,row['shape']));forbid=set(map(tuple,row['forbidden_centers']))
 neg={t0(u+a,v+b) for u,v in C for a,b in product(range(-2,3),repeat=2)}-{t0(*p) for p in C}
 neg|={t1(*p) for p in forbid}
 rows=[]
 for pat in row['minimum_patterns']:
  pos={t0(*p) for p in C}|{t1(*p) for p in pat['sites']}
  sq_orig={(x-u,y-v) for x,y in pos for u,v in V}
  st_orig={(x-u,y-v) for x,y in pos|neg for u,v in support}
  sums=[0]*4
  for x,y in sq_orig:sums[2*(x%2)+y%2]+=square(*bits(V,pos,neg,(x,y)))
  for x,y in st_orig:
   K=tuple(bits(xy,pos,neg,(x+u,y+v)) for u,v in dirs)
   di=tuple(1 if (x+u+xy[k][0],y+v+xy[k][1]) in pos else 0 if (x+u+xy[k][0],y+v+xy[k][1]) in neg else -1 for u,v,k in diag)
   sums[2*(x%2)+y%2]+=star(K,di)
  rows.append(sums)
 print('shape',row['shape'],'min max phase',min(map(max,rows)),'excluded128',sum(max(s)>128 for s in rows),'nonconvertible left',sum(max(s)<=128 and p['conversion_increment']>3 for s,p in zip(rows,row['minimum_patterns'])),flush=True)
 out.append(rows)
Path('bad-triple-phase-charge.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
