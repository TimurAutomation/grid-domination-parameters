"""Literal 18x23 high corner conditions, recover complete actual path endpoints."""
from pathlib import Path
import json,struct,hashlib,importlib.util
from collections import Counter
p=Path('programs/2026-12-08-rectangle-width18-b10-coupled.py')
spec=importlib.util.spec_from_file_location('paired18',p);X=importlib.util.module_from_spec(spec);spec.loader.exec_module(X)
M=X.M;K=M.K;P=M.P;rev=M.rev
C=list(struct.iter_unpack('<IIB',Path('evidence/rectangle-narrow-pair-proof-20261208/inputs/rectangle-narrow-corner-t0.bin').read_bytes()))
rows=json.loads(Path('rectangle-width18-b14-coupled.json').read_bytes())
def valid(a,b):
 A,B=map(lambda k:P[k],divmod(a,K));D,E=map(lambda k:P[k],divmod(b,K))
 return A[-1]==D[-1] and A[-1]+A[-2]+D[-2]+B[-1]+E[-1]>=2
out=[]
for z in rows:
 if 5 not in z.get('accepted',[]):continue
 s=z['s'];lt,lb,c,rt,rb,d,lx,ly=s;cap=14-c-d
 if lt<0:lt,lb,rt,rb,lx,ly=lb,lt,rb,rt,ly,lx
 assert lt>=0 and lb==rt==-1 and rb>=0
 T,TA,ti,te=M.strip(lt,rt,cap-ly);U,UA,ui,ue=M.strip(lb,rb,cap-lx)
 f={(a,b,b,0) for a in ti for b in ui}
 for j in range(5):
  f={(a2,b2,start,q+px+py) for a,b,start,q in f for a2,g,px in TA.get(a,()) if g==P[b%K][-1] and q+px<=cap for b2,h,py in UA.get(b,()) if h==P[a%K][-1] and q+px+py<=cap}
 paths=[(start,rev(a),q) for a,b,start,q in f if a in te and b in ue]
 print('PATHS',s,paths,flush=True)
 for bl,tr,paid in paths:
  for a,v1,c1 in C:
   if a!=lt or c1>c-6:continue
   for b,v2,c2 in C:
    if b!=rb or c2>d-6:continue
    costcap=14-paid-c1-c2
    k1=(bl,rev(v1));k2=(tr,rev(v2))
    if valid(*k1) and valid(*k2):
     out.append(dict(first=k1,second=k2,cap=costcap,cheap_costs=[c1,c2],paid=paid))
 print('VALID SO FAR',len(out),flush=True)
out=[dict(t) for t in {tuple(sorted((k,str(v)) for k,v in x.items())) for x in out}]
print('CONDITIONAL',out,flush=True)
Path('rectangle-width18x23-conditional.json').write_text(json.dumps(out,indent=2))
