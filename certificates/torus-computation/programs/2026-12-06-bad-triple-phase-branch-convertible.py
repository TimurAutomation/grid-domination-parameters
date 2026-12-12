"""Exact branch proof on residual mandatory ring patterns with shared variables."""
import runpy,json,time
from pathlib import Path
from itertools import product
from collections import defaultdict
g=runpy.run_path(str(Path(__file__).with_name('2026-12-06-bad-triple-conditional-charge.py')))
ring=g['ring'];V=g['V'];xy=g['xy'];dirs=g['dirs'];diag=g['diag'];square=g['square'];star=g['star'];t0=g['t0'];t1=g['t1']
support=tuple((x+u,y+v) for x,y in dirs for u,v in xy)+tuple((x+xy[k][0],y+xy[k][1]) for x,y,k in diag)
phase=json.loads(Path('evidence/torus-BAD-TRIPLE-PHASE-CHARGE-20261206/inputs/bad-triple-phase-charge.json').read_bytes())
def smin(a,b):
 K=tuple(((a>>(4*j))&15,(b>>(4*j))&15) for j in range(5))
 di=tuple(1 if a>>(20+j)&1 else 0 if b>>(20+j)&1 else -1 for j in range(4))
 return star(K,di)
row=ring['rows'][1];C=set(map(tuple,row['shape']))
N={t0(u+a,v+b) for u,v in C for a,b in product(range(-2,3),repeat=2)}-{t0(*p) for p in C}
N|={t1(*p) for p in row['forbidden_centers']}
out=[]
for idx,p in enumerate(row['minimum_patterns']):
 if p['conversion_increment']>3 or max(phase[1][idx])>128:continue
 P={t0(*p) for p in C}|{t1(*p) for p in p['sites']}
 orig=[sorted({(x-u,y-v) for x,y in P for u,v in V}),sorted({(x-u,y-v) for x,y in P|N for u,v in support})]
 factors=[];inc=defaultdict(list);a=[];b=[];cur=[];tot=[0]*4
 for typ,L in enumerate((V,support)):
  for x,y in orig[typ]:
   cells=tuple((x+u,y+v) for u,v in L)
   k=len(factors);ph=2*(x%2)+y%2
   m=sum(1<<j for j,z in enumerate(cells) if z in P);n=sum(1<<j for j,z in enumerate(cells) if z in N)
   factors.append((typ,ph));a.append(m);b.append(n)
   w=(square if typ==0 else smin)(m,n);cur.append(w);tot[ph]+=w
   for j,z in enumerate(cells):
    if z not in P|N:inc[z].append((k,1<<j))
 assert tot==phase[1][idx]
 timer=time.monotonic();nodes=0;free=set(inc)
 def tryval(z,v):
  t=tot.copy();new=[]
  for k,bit in inc[z]:
   typ,ph=factors[k]
   w=(square if typ==0 else smin)(a[k]|(bit if v else 0),b[k]|(0 if v else bit))
   assert w>=cur[k]
   t[ph]+=w-cur[k];new.append((k,bit,w))
  return t,new
 def leaf(t):
  return next(({'phase':j,'lower':w} for j,w in enumerate(t) if w>128),None)
 def search():
  nonlocal_dummy=0
  global nodes
  nodes+=1
  if time.monotonic()-timer>8 or nodes>1500:return None
  if (l:=leaf(tot)):return l
  if not free:return None
  # Candidate ranking by tight-phase factor participation and current known bits.
  rank=sorted(free,key=lambda z:(sum((1+cur[k])*(1+(a[k]|b[k]).bit_count()) for k,bit in inc[z]),z),reverse=True)
  best=None
  for z in rank[:48]:
   T0,U0=tryval(z,0);T1,U1=tryval(z,1)
   L0,L1=leaf(T0),leaf(T1)
   if L0 and L1:return {'v':z,'0':L0,'1':L1}
   gain=(int(bool(L0 or L1)),min(max(T0),max(T1)),min(sum(T0),sum(T1)),max(max(T0),max(T1)))
   if best is None or gain>best[0]:best=(gain,z,[(T0,U0,L0),(T1,U1,L1)])
   if L0 or L1:break
   if time.monotonic()-timer>8:return None
  _,z,opts=best;free.remove(z);res={}
  oldtot=tot.copy()
  for v,(t,u,l) in enumerate(opts):
   if l:res[str(v)]=l;continue
   old=[]
   for k,bit,w in u:
    old.append((k,a[k],b[k],cur[k]))
    if v:a[k]|=bit
    else:b[k]|=bit
    cur[k]=w
   tot[:]=t
   child=search()
   for k,aa,bb,ww in old:a[k]=aa;b[k]=bb;cur[k]=ww
   tot[:]=oldtot
   if child is None:free.add(z);return None
   res[str(v)]=child
  free.add(z)
  return {'v':z,**res}
 proof=search()
 print('pattern',idx,'initial',tot,'nodes',nodes,'time',round(time.monotonic()-timer,3),'status','EXCLUDED' if proof else 'OPEN',flush=True)
 out.append({'index':idx,'proof':proof,'nodes':nodes})
assert len(out)==2
Path('bad-triple-phase-branch-convertible.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
