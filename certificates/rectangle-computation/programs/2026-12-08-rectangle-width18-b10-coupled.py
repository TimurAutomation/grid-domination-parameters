"""Width18: actual contacting strips, exact finite length language."""
from pathlib import Path
import json,sys,hashlib
from collections import Counter
import importlib.util
p=Path('programs/2026-12-08-rectangle-b12-coupled.py')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='a7afeda693ec39b88006adde1790db5946a23dec2a3f69f2356070244a00c24e'
spec=importlib.util.spec_from_file_location('paired',p);M=importlib.util.module_from_spec(spec);spec.loader.exec_module(M)
K=M.K;P=M.P
def solve(s,B=10,r=2):
 lt,lb,c,rt,rb,d,lx,ly=s;cap=B-c-d
 T,TA,ti,te=M.strip(lt,rt,cap-ly)
 U,UA,ui,ue=M.strip(lb,rb,cap-lx)
 # For a fixed column the ghost of each strip is the other's actual
 # inner center weight. Both physical receivers checked independently.
 f={(u,v):0 for u in ti for v in ui};n=0;seen={};layers=[];accepted=[]
 while f:
  key=(n%5,frozenset(f.items()))
  if key in seen:repeat=[seen[key],n];break
  seen[key]=n;layers.append(len(f))
  if n%5==(r-18)%5 and any(u in te and v in ue for u,v in f):accepted.append(n)
  g={}
  for (u,v),c0 in f.items():
   x=P[u%K][-1];y=P[v%K][-1]
   for u2,gt,p in TA.get(u,()):
    if gt!=y or c0+p>cap:continue
    for v2,gb,q in UA.get(v,()):
     if gb!=x or c0+p+q>cap:continue
     z=u2,v2;g[z]=min(g.get(z,cap+1),c0+p+q)
  f=g;n+=1
  if len(f)>500000 or sum(layers)>3000000:return dict(unknown='resource',layers=layers,graph=[len(T),len(U)])
 return dict(accepted=accepted,layers=layers,repeat=repeat if f else None,graph=[len(T),len(U)],cap=cap)
if __name__=='__main__':
 src=Path('rectangle-width18-b10-survivors.json')
 ss=json.loads(src.read_bytes());rows=[]
 for i,s in enumerate(ss):
  z=solve(s);rows.append(dict(s=s,**z));print(i,s,z,flush=True)
 print('SUMMARY',Counter('UNKNOWN' if 'unknown'in z else (tuple(z['accepted']),str(z['repeat'])) for z in rows),flush=True)
 Path('rectangle-width18-b10-coupled.json').write_text(json.dumps(rows,indent=2))
