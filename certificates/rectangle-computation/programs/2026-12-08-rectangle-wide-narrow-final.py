"""Complete the checked wide proof after late NameError; exact narrow seam and width25 closure."""
from pathlib import Path
import hashlib,json,numpy as np,struct
from itertools import product
from collections import Counter
from functools import lru_cache
def pin(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h,(str(p),h);return p
root='evidence/rectangle-perimeter-wide-proof-20261208/'
src=pin('programs/2026-12-08-rectangle-perimeter-wide-proof.py','fa87b33079a4582ff9423cab95eb7119fb6c9ef0c89fea66c5ec4d30b99264f2')
wide_source=src.read_text(encoding='utf-8')
log=pin(root+'output.log','07782cbf36859110c5087dc51dde2b2946d583d4ebbb86b10811a0f6d6e4a286').read_text(encoding='utf-8')
assert 'INDEPENDENT BANK 225069 114782' in log
assert 'edge controls 194158 receiver checks 6415614' in log
assert 'NameError: name \'closed\' is not defined' in log
for name,h in [('rectangle-joint-corner-cap35.bin','faf63f9e51cfbe153d9008e675f34a3be9d288d155d80f5c5b54633506604a3b'),('rectangle-triangle-cap35.json','b17ec94dc93a5a03c6a53676bb5231ac27cbc8e4a2064e23abc2ad43fa23cf40'),('rectangle-perimeter-budget46-reverse.bin','98de53d1d44849e35c682d8eeb0ff421f1e48b237854e5879267a0ef74602a49'),('rectangle-perimeter-budget46-forward.bin','98de53d1d44849e35c682d8eeb0ff421f1e48b237854e5879267a0ef74602a49')]:
 Path(name).write_bytes(pin(root+'inputs/'+name,h).read_bytes())
frozen_tri=json.loads(Path('rectangle-triangle-cap35.json').read_bytes())
keys=sorted(set(x for r in frozen_tri['banks']['4'] for x in (r['a'],r['b'])))
Path('rectangle-perimeter-budget46-ends.bin').write_bytes(np.array(keys,dtype='<u4').tobytes())
src=pin('programs/2026-12-08-rectangle-perimeter-budget46-grouped.py','69c804dcc8efeed40c7ffad259e0c3b56fb78dd211c45afdbe3b4760feca6af5')
exec(compile(src.read_text(encoding='utf-8'),str(src),'exec'),globals())
perimeter=result.copy()
assert len(perimeter['closed'])==8 and all(x['excluded'] for x in rows)
assert json.loads(pin(root+'inputs/rectangle-perimeter-budget46-grouped.json','571863a0fd1aaf031a380b1a6176374d0f2a1b34819ded2c3c6bfbb6aff4c844').read_bytes())==json.loads(json.dumps(perimeter))
part=wide_source[wide_source.index('# Independent cost-level propagation'):wide_source.index("part=PVER[PVER.index('prior=json.loads')")]
exec(compile(part,'independent-wide-grouped-minima','exec'),globals())
# Exact thin seams: replay all five marginal maps from the already fully
# independently verified actual cap35 joint ghost bank.
src=pin('programs/2026-12-08-rectangle-narrow-seam-cap35.py','e0980efab93839ece46788577b178d939ebc515cb88159acceb2b0164c543a87')
exec(compile(src.read_text(encoding='utf-8'),str(src),'exec'),globals())
assert json.loads(json.dumps(banks[4]))==frozen_tri['banks']['4']
seam=json.loads(Path('rectangle-narrow-seam-cap35.json').read_bytes())
assert [r['end_lower'] for r in seam['records']]==[62,61,64,65,64,66,64,67]
prevsource=pin('programs/2026-12-08-rectangle-perimeter-budget2-proof.py','2d6a900fa3f63bce990f05012e27367f38f6f138ea2b95656d4eb9e87fac9d52')
PVER=prevsource.read_text(encoding='utf-8')
part=PVER[PVER.index('# Independent sparse mask enumeration borrowed'):PVER.index('# The prior exact cap32 frontier')]
part=part.replace('maxsize=12000','maxsize=40000').replace('cost+c>3','cost+c>5').replace('3-c-cost','5-c-cost').replace('v0>3','v0>5').replace('nfront.get(key,4)','nfront.get(key,6)')
part=part.replace('front=nfront','front=nfront\n assert project(front)==marginals[k+1]\n if k==2:t3min=[(a,b,p,q) for (a,b,p,q),c in front.items() if c==1]')
exec(compile(part,'independent-full-thin-marginals','exec'),globals())
assert len(t3min)==2
# At width25, checkerboard t4/t3 local charges give each paired end>=67.
# At equality67 no cap35 seam exists (min69), so T4=36,T3=31.
# Both checkerboard placements force all four T3=31; one intervening
# physical vertical transition must connect the two minimum T3 endpoints.
assert min(c+marginals[4][rev(k)] for k,c in marginals[3].items() if rev(k) in marginals[4])==9
T=sorted(set(b for a,b,p,q in t3min))
assert T==[15970297,43762195]
seam_controls=[]
for k,l in product(T,repeat=2):
 A0,B0=divmod(k,K);C0,D0=divmod(rev(l),K)
 if B0!=C0:
  seam_controls.append([k,l,'overlap_mismatch']);continue
 z=B[A0]+v[B0]+B[D0]
 assert np.min(z[:8])<2
 seam_controls.append([k,l,'receiver_deficiency',z.tolist()])
print('EXACT WIDTH25 ALL LENGTHS',seam_controls,flush=True)
# Reconstruct prior complete decision set and independently count new exact
# cases plus strict-preserving deletion using disjoint charged end regions.
part=PVER[PVER.index('prior=json.loads'):PVER.index('old=np.zeros')]
exec(compile(part,'previous-census-definitions','exec'),globals())
oldB0=json.loads(pin('evidence/rectangle-equality-perimeter-proof-20261208/inputs/rectangle-equality-perimeter-proof.json','7dd9f77f1fa3a13074ffaf8eb057353fec87218de1a13e68986c5b20c6a5c7dc').read_bytes())
oldB2=json.loads(pin('evidence/rectangle-perimeter-budget2-proof-r2-20261208/inputs/rectangle-perimeter-budget2-proof.json','3b79afcd1b7284b4959560e65f39fb2ee562b96a404f41bc8f281cc6d1c5ac52').read_bytes())
oldset=set(map(tuple,oldB0['exact_removed']))|set(map(tuple,oldB2['exact_removed']))
alloc={}
for rec in seam['records']:
 a,b,lo,rawlo,cap=min(rec['allocations'],key=lambda x:(-x[2],max(x[:2]),x[0]))
 alloc[rec['m']]=(lo,18+2*max(a,b),a,b)
def newbudget(m,n):
 X=2*m*n+2*m+2*n;I=int(m%5==n%5==4)
 return 134-2*(X%5)-10*I-2*alloc[m][0]
def decision(m,n):
 if m>=25:return 'exact_wide' if m>=26 else 'exact_width25'
 b=newbudget(m,n)
 if b<0:return 'exact_seam'
 if n>=alloc[m][1]+b+(b+1)*L[m]:return 'reduced'
 return 'retained'
count=Counter();widths=Counter();new=np.zeros((5,5),dtype=np.int64);exact_removed=[];reduced=[]
for m in range(18,210):
 for n in range(m,max(226,18+14+15*L.get(m,0))):
  if not retained(m,n) or (m,n) in oldset:continue
  state=decision(m,n);count[state]+=1
  if state=='retained':widths[m]+=1;new[m%5,n%5]+=1
  elif state=='reduced':reduced.append((m,n))
  else:exact_removed.append((m,n))
assert sum(count.values())==3572 and count['exact_wide']==1445 and count['exact_width25']==195
# Independent arithmetic by residue, using prior threshold and new threshold.
other=np.zeros_like(new)
for m in range(18,25):
 for r in range(5):
  if m%5==r==4:continue
  b=budget(m,r);g=gain(m,26);c=b-g
  # prior n<26 individually (no wide threshold assumption)
  for n in range(m+(r-m)%5,26,5):
   if retained(m,n) and decision(m,n)=='retained':other[m%5,r]+=1
  if b<0 or c<0:continue
  lim=oldlim(m,b)
  if g:lim=min(lim,26+c+(c+1)*L[m])
  b2=newbudget(m,r)
  if b2<0:continue
  lim=min(lim,alloc[m][1]+b2+(b2+1)*L[m])
  first=26+(r-26)%5
  other[m%5,r]+=max(0,(lim-1-first)//5+1)
assert np.array_equal(other,new)
result=dict(status='PASS',scope='All min>=25 exact U; min18..24 improved paired seam lower and strict deletion; min11..17 earlier exact',wide_perimeter=perimeter,wide_independent_bank_checks=114782,wide_independent_edge_controls=194158,wide_independent_receiver_checks=6415614,wide_late_error='NameError after all independent bank, triangle and dual matrix checks; suffix replay completed',narrow_seam=seam,independent_full_marginals=True,narrow_independent_edge_controls=edge_checks,narrow_independent_receiver_checks=receiver_checks,width25_one_step_controls=seam_controls,allocations={str(k):v for k,v in alloc.items()},old_kernel=3572,new_kernel=int(new.sum()),counts=dict(count),widths=dict(widths),exact_removed=exact_removed,reduced=reduced,independent_arithmetic_count=True)
Path('rectangle-wide-narrow-final.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print('COMPLETE',dict(count),dict(widths),'remaining',int(new.sum()),flush=True)
