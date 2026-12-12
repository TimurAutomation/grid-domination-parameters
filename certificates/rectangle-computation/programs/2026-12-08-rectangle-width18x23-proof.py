"""Independent exact 18x23: six residual wildcard paths and actual corner compatibility."""
from pathlib import Path
import numpy as np,struct,zlib,json,hashlib
from collections import defaultdict,Counter
from functools import lru_cache
from heapq import heappush,heappop
def pin(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h,(str(p),h);return p
K=19683;rev=lambda k:(k%K)*K+k//K
raw=pin('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib','bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677').read_bytes()
D=dict(struct.iter_unpack('<QB',zlib.decompress(raw)));E=lambda k:D.get(rev(k),0)-D.get(k,0)
P=((np.arange(K)[:,None]//(3**np.arange(8,-1,-1)))%3).astype(np.int16)
V=P.copy();V[:,1:]+=P[:,:-1];V[:,:-1]+=P[:,1:]
PP=[tuple(map(int,p)) for p in P];VV=[tuple(map(int,p)) for p in V]
src=pin('programs/2026-12-08-rectangle-width18-proof.py','3cc9c55199a139de045048e5f526973756b0f1ba1069cd999c1d09cf7ed7dcde')
code=src.read_text(encoding='utf-8')
exec(compile(code[code.index('# Independent exact all tagged edges'):code.index('def canon(s):')],'independent-mask-strip-primitives','exec'),globals())
old=json.loads(pin('evidence/rectangle-width18-proof-r2-20261208/inputs/rectangle-width18-proof.json','8b3cedb2c0902c00910228e4da21ac3ea47cf6c43e9b101739858f08340f1a52').read_bytes())
assert old['independent_languages']['3']['positive_acceptances']=={'()':13508,'(5,)':6}
raw=pin('rectangle-width18-b14-coupled.json','86ab1cc65042e176be71bc541e53cd87562efb56d4cccd22cb3069befd6338b8').read_bytes()
rows=[z for z in json.loads(raw) if 5 in z.get('accepted',[])];assert len(rows)==6
C=defaultdict(list)
raw=pin('evidence/rectangle-narrow-pair-proof-20261208/inputs/rectangle-narrow-corner-t0.bin','faf63f9e51cfbe153d9008e675f34a3be9d288d155d80f5c5b54633506604a3b').read_bytes()
for a,b,c in struct.iter_unpack('<IIB',raw):
 if c<=2:C[a].append((b,c))
def corner(a,b):
 A,B=map(lambda k:PP[k],divmod(a,K));D0,E0=map(lambda k:PP[k],divmod(b,K))
 if A[-1]!=D0[-1]:return 'shared_cell_mismatch'
 z=A[-1]+A[-2]+D0[-2]+B[-1]+E0[-1]
 if z<2:return 'actual_receiver_deficiency'
 return 'necessary_conditions_pass'
out=[]
for z in rows:
 s=z['s'];lt,lb,c,rt,rb,d,lx,ly=s;cap=14-c-d
 if lt<0:lt,lb,rt,rb,lx,ly=lb,lt,rb,rt,ly,lx
 assert lt>=0 and lb==rt==-1 and rb>=0
 A,ai,ae=strip(lt,rt,cap-ly);B,bi,be=strip(lb,rb,cap-lx)
 f={(a,b,b,0) for a in ai for b in bi};sizes=[len(f)]
 for j in range(5):
  f={(a2,b2,start,q+px+py) for a,b,start,q in f
     for a2,g,px in A.get(a,()) if g==PP[b%K][-1] and q+px<=cap
     for b2,h,py in B.get(b,()) if h==PP[a%K][-1] and q+px+py<=cap}
  sizes.append(len(f))
 paths=sorted({(start,rev(a),q) for a,b,start,q in f if a in ae and b in be})
 assert len(paths)==1
 checks=[]
 for bl,tr,paid in paths:
  assert paid<=cap
  # Each high corner costs >=6 above30. Cheap actual costs may exceed
  # the wildcard minimum; include every pair of lower costs under the
  # full remaining budget, rather than fixing cheap costs individually.
  for v1,c1 in C[lt]:
   for v2,c2 in C[rb]:
    if c1+c2+paid+12>14:continue
    k1=(bl,rev(v1));k2=(tr,rev(v2))
    t1,t2=corner(*k1),corner(*k2)
    assert 'necessary_conditions_pass' not in (t1,t2) or t1!=t2
    checks.append(dict(first=k1,second=k2,cheap_costs=[c1,c2],paid=paid,first_result=t1,second_result=t2))
 assert checks
 out.append(dict(s=s,paths=paths,frontiers=sizes,checks=checks))
 print('EXACT CONDITIONAL',s,paths,checks,flush=True)
remaining=[x for x in old['remaining'] if x!=[18,23]]
assert len(remaining)==132 and len(old['remaining'])==133
X=2*18*23+2*18+2*23;assert X==910
res=dict(status='PASS',scope='Original rectangle18x23 exact U=182; full width18 except square18',gamma=182,all_six_paths=out,conditional_checks=sum(len(x['checks']) for x in out),old_kernel=133,new_kernel=132,newly_exact=1,newly_reducible=0,remaining=remaining,widths=dict(Counter(m for m,n in remaining)))
Path('rectangle-width18x23-proof.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print('COMPLETE 18x23',res['gamma'],res['conditional_checks'],res['widths'],flush=True)
