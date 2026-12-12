"""Replay frozen 25 periodic witnesses on the entire original min>=11 domain.
No optimizer, no new search. Literal grid and exact mass invariance at anchors.
Also diagnose signed corner/side slack of the existing witnesses."""
from pathlib import Path
import json,hashlib,ast,struct,zlib
import numpy as np
from itertools import product
def pin(p,s):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==s;return p
src=pin('programs/2026-12-07-rectangle-residue-upper.py','5f39bdd50173b85a8b1d855e37f36afe678ff5167c43561874b7e5f6911de11d')
data=pin('evidence/rectangle-corner-patch-upper-20261207/inputs/rectangle-corner-patch-results.json','7b66df5ab1faf7e9b97a0e53189257bf7daffaf0dbbeb38862b3d786a59a7ad6')
D=dict(struct.iter_unpack('<QB',zlib.decompress(pin('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib','bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677').read_bytes())))
tree=ast.parse(src.read_text(encoding='utf-8'))
# Original code only defines donor functions; do not execute earlier case loop.
from math import ceil
exec(compile(ast.Module(body=[x for x in tree.body if isinstance(x,ast.FunctionDef)],type_ignores=[]),str(src),'exec'),globals())
records={(r['m']%5,r['n']%5):r for r in json.loads(data.read_text())['records']}
assert len(records)==25 and all(r['k']==5 for r in records.values())
def oriented(a,c):return a[::(-1 if c&2 else 1),::(-1 if c&1 else 1)]
def build(m,n):
 r=records[m%5,n%5];phi=r['phase']
 f,_=witness(n,m,2,phi) if r['transpose'] else witness(m,n,2,phi)
 if r['transpose']:f=f.T.copy()
 f=f.copy()
 for c,a in enumerate(r['patches']):oriented(f,c)[:5,:5]=np.array(a,dtype=np.int32)
 return f
def literal(f):
 m,n=f.shape
 assert np.min(f)>=0 and np.max(f)<=2
 return all(sum(int(f[x,y]) for x,y in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=x<m and 0<=y<n)>=2 for i in range(m) for j in range(n))
def check(m,n):
 f=build(m,n);X=2*m*n+2*m+2*n;expected=X//5-int(m%5==n%5==4)
 return dict(m=m,n=n,actual=int(f.sum()),expected=expected,feasible=literal(f),mass_equal=int(f.sum())==expected)
# Anchors 12..16 for both extensible dimensions and the exceptional fixed width11.
anchors=[]
for m,n in product(range(11,17),repeat=2):anchors.append(check(m,n))
# Confirm all independent period extensions incl fixed width11. These controls are
# not the universal proof: locality and period geometry in the report supply it.
controls=[]
for m,n in product(range(11,17),repeat=2):
 for a,b in [(m+5,n),(m,n+5),(m+5,n+5)]:
  controls.append(check(a,b))
# Exact diagnosis on already verified upper witnesses; no new solver.
K=3**9
def code(a):
 z=0
 for x in a:z=3*z+int(x)
 return z
def corner(f):
 m,n=f.shape
 W=0
 for i,j in product(range(9),repeat=2):
  v=sum(int(f[x,y]) for x,y in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=x<m and 0<=y<n)
  W+=v-2+(int(i==0)+int(j==0))*int(f[i,j])
 es=[];hs=[]
 for A,B in [(f[:9,8],f[:9,9]),(f[8,:9],f[9,:9])]:
  a,b=code(A),code(B);d1,d2=D.get(a*K+b,0),D.get(b*K+a,0)
  es.append(d2-d1);hs.append(d2+d1)
 return dict(waste=W,objective=2*W-sum(es),endpoint_E=es,endpoint_H=hs)
diag=[]
for m,n in product(range(19,24),repeat=2):
 f=build(m,n);cs=[corner(oriented(f,c)) for c in range(4)]
 assert all(c['objective']>=22 for c in cs)
 # Endpoint H pairing: horizontal uses first profile pair, vertical second.
 # Corners indexed 0 top-left,1 top-right,2 bottom-left,3 bottom-right.
 mismatch=sum(abs(cs[a]['endpoint_H'][axis]-cs[b]['endpoint_H'][axis]) for a,b,axis in [(0,1,0),(2,3,0),(0,2,1),(1,3,1)])
 W=5*int(f.sum())-2*m*n
 assert 2*W>=4*(m+n)-144+sum(c['objective'] for c in cs)+mismatch
 diag.append(dict(m=m,n=n,corners=cs,mismatch=mismatch,total_waste=W,twice_slack=2*W-(4*(m+n)-144+sum(c['objective'] for c in cs)+mismatch)))
# mutation: remove one unit from exact bulk receiver in a frozen witness.
f=build(19,19)
for i,j in product(range(6,13),repeat=2):
 if f[i,j]:
  f[i,j]-=1
  if not literal(f):break
  f[i,j]+=1
else:raise AssertionError('no negative mutation found')
res=dict(status='PASS',anchors=anchors,controls=controls,all_anchors_pass=all(r['feasible'] and r['mass_equal'] for r in anchors),all_controls_pass=all(r['feasible'] and r['mass_equal'] for r in controls),diagnostics=diag,minimum_observed_corner=min(c['objective'] for d in diag for c in d['corners']),minimum_observed_side_mismatch=min(d['mismatch'] for d in diag),mutation_rejected=True,boundary='Frozen witnesses only, exact literal coverage and mass. Universal extension requires analytic periodic halo bridge. Corner diagnostic not an optimum proof.')
Path('rectangle-backextension-replay.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(json.dumps({k:v for k,v in res.items() if k not in ('anchors','controls','diagnostics')}))
print(json.dumps({'failed_anchors':[r for r in anchors if not(r['feasible'] and r['mass_equal'])],'failed_controls':[r for r in controls if not(r['feasible'] and r['mass_equal'])]}))
