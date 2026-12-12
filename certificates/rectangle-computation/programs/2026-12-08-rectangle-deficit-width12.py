"""Consume exact q2 cell-frontier solver on the second unresolved original width."""
from pathlib import Path
import hashlib,json,subprocess
src=Path('programs/2026-12-08-rectangle-deficit-frontier.rs')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='852ed6459c4bedc5f2a9bf703f6da6357afbebfac002d2e3b592f5908f12476a'
subprocess.run(['rustc','--edition=2021','-O',str(src),'-o','deficit-frontier12.exe'],check=True)
out=Path('deficit-width12.txt')
subprocess.run([str(Path('deficit-frontier12.exe').resolve()),'12','160','10',str(out)],check=True)
lines=[x.split() for x in out.read_text().splitlines()]
v=[int(x[2]) for x in lines if x[0]=='VALUE']
states=int(lines[0][3]);maxsplit=int(lines[0][5]);assert states==31029323 and maxsplit==45415284
end=lines[-1];r=None
if end[0]=='EXACT':
 j,p,c,n=map(int,end[1:]);assert n==j+p==len(v)
 assert v[n-1]==v[j-1]+c
 r=dict(start=j,period=p,increment=c)
# Transposed already solved width11 is an exact cross-check.
assert v[10]==61
res=dict(status='PASS',width=12,states=states,max_split=maxsplit,values=v,recurrence=r,certificate_sha256=hashlib.sha256(out.read_bytes()).hexdigest(),boundary='Exact arbitrary lengths only if full normalized frontier equality; diagnostic UNKNOWN otherwise.')
Path('rectangle-deficit-width12.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(dict(states=states,recurrence=r),flush=True)
