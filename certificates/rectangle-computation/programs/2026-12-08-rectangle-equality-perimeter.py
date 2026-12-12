"""Exact necessary perimeter graph for T4 equality, every side length>=26.
Each corner is one literal coupled frontier; every intervening strip edge tight."""
from pathlib import Path
import hashlib,json,numpy as np
from collections import defaultdict,Counter
from itertools import product
p=Path('evidence/rectangle-all-tag-tight-20261208/inputs/tight-edges.bin')
# Exact donor pin from all-tag proof report.
assert hashlib.sha256(p.read_bytes()).hexdigest()=='613a723b0229a044cbf8f9095a47ad13c27e2f7452d4d09a6156fa1363205748'
e=np.fromfile(p,dtype=[('src','<u4'),('dst','<u4'),('tag','u1')]);assert len(e)==380049
A=defaultdict(set)
for u,v,t in e:A[int(u)].add(int(v))
D=json.loads(Path('rectangle-triangle-cap32.json').read_bytes())
K=19683;rev=lambda k:(k%K)*K+k//K
C=D['banks']['4'];assert len(C)==22 and all(c['c']==2 for c in C)
pairs=sorted(set((c['a'],c['b']) for c in C));print('PAIR KEYS',len(pairs),pairs,flush=True)
ends=sorted(set(x for p in pairs for x in p))
hist=[];seen={};f=tuple(frozenset([x]) for x in ends)
while f not in seen:
 seen[f]=len(hist);hist.append(f)
 f=tuple(frozenset(v for u in x for v in A.get(u,())) for x in f)
 assert len(hist)<200,'RESOURCE'
start=seen[f];period=len(hist)-start
print('EXACT REACH RECURRENCE',start,period,'keys',len(ends),'sizes',[sum(map(len,h)) for h in hist],flush=True)
def adj(l,axis):
 x=hist[l if l<len(hist) else start+(l-start)%period]
 v={a:set(b for b in ends if rev(b) in x[i]) for i,a in enumerate(ends)}
 return np.array([[b[axis] in v[a[axis]] for b in pairs] for a in pairs],dtype=bool)
N=len(pairs);rel=[(adj(l,0),adj(l,1)) for l in range(len(hist))]
# Every actual TL,TR,BL,BR must satisfy both horizontal and both vertical edges.
def cycles(h,v):
 return [(a,b,c,d) for a in range(N) for b in np.flatnonzero(h[a]) for c in np.flatnonzero(v[a]) for d in np.flatnonzero(v[b]&h[c])]
rows=[]
for m,n in product(range(len(hist)),repeat=2):
 cy=cycles(rel[n][0],rel[m][1])
 if cy:rows.append(dict(m=m,n=n,count=len(cy),cycles=[[int(x) for x in a] for a in cy]))
print('NONEMPTY LENGTH SIGNATURES',[(x['m'],x['n'],x['count']) for x in rows],flush=True)
# For all original dimensions with outside budget0, every corner is cap32.
# This includes exactly one dimension residue4 (both4 already solved).
openpairs=[];excluded=0;total=0
for m in range(26,26+start+5*period):
 for n in range(26,26+start+5*period):
  if not (m%5==4 or n%5==4) or m%5==n%5==4:continue
  total+=1
  cy=cycles(adj(n-26,0),adj(m-26,1))
  if cy:openpairs.append([m,n,len(cy)])
  else:excluded+=1
result=dict(status='PASS',scope='Necessary tight perimeter for min>=26 with all T4=32, all middle paid zero',pairs=[list(p) for p in pairs],initial_corner_states=len(C),reach_start=start,reach_period=period,reach_counts=[sum(map(len,h)) for h in hist],nonempty_signatures=rows,open_sample=openpairs,excluded_sample=excluded,total_sample=total)
Path('rectangle-equality-perimeter.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print('B0 OPEN',openpairs,'excluded',excluded,'total',total,flush=True)
