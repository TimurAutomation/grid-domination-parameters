"""Independent complete paired-end quotient and new exact narrow families."""
from pathlib import Path
import hashlib,json,numpy as np,struct,sys,subprocess
from itertools import product
from collections import Counter,defaultdict
from functools import lru_cache
def pin(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h,(str(p),h);return p
src=pin('programs/2026-12-08-rectangle-narrow-paired-end.py','e65247a8f97cc98ffa10882e43cffd6470eee1146ed791e0abadc14213381fcb')
exec(compile(src.read_text(encoding='utf-8'),str(src),'exec'),globals())
pairmaps=pairs.copy()
assert len(pairmaps)==5
# Independent literal diagonal / bit-mask successor replay from verified
# prior proof, now check BOTH joint endpoint keys at EVERY depth.
prev=pin('programs/2026-12-08-rectangle-perimeter-budget2-proof.py','2d6a900fa3f63bce990f05012e27367f38f6f138ea2b95656d4eb9e87fac9d52')
PVER=prev.read_text(encoding='utf-8')
part=PVER[PVER.index('# Independent sparse mask enumeration borrowed'):PVER.index('# The prior exact cap32 frontier')]
part=part.replace('maxsize=12000','maxsize=40000').replace('cost+c>3','cost+c>5').replace('3-c-cost','5-c-cost').replace('v0>3','v0>5').replace('nfront.get(key,4)','nfront.get(key,6)')
part=part.replace('front=nfront','front=nfront\n assert full(front)==pairmaps[k+1]\n if k==1:low_t2=front.copy()\n if k==2:t3min=[(a,b,p,q) for (a,b,p,q),c in front.items() if c==1]')
exec(compile(part,'independent-full-paired-interface-maps','exec'),globals())
triangle_checks=dict(edge=edge_checks,receiver=receiver_checks,maps=[len(x) for x in pairmaps])
cfg={18:(0,0,62),19:(0,1,61),20:(0,2,64),21:(1,2,65),22:(2,2,64),23:(2,3,66),24:(3,3,64)}
def read(p):return list(struct.iter_unpack('<IIB',Path(p).read_bytes()))
endmaps={};seam_controls=0
for m,(a,b,lm) in cfg.items():
 # Independent join by complete common vertical seam buckets, reverse
 # orientation exactly; compare every projected pair and minimum charge.
 A=defaultdict(list);B0=defaultdict(list)
 for (x,y),c in pairmaps[a].items():A[y].append((x,c))
 for (x,y),c in pairmaps[b].items():B0[rev(y)].append((x,c))
 result0={}
 for k in A.keys()&B0.keys():
  for (x,c),(y,d) in product(A[k],B0[k]):
   seam_controls+=1
   if c+d<=74-lm:result0[x,y]=min(result0.get((x,y),100),c+d)
 file=f'rectangle-narrow-pair-{m}-{a}-{b}.bin'
 ref={(x,y):c for x,y,c in read(file)}
 assert ref==result0
 endmaps[m]=ref
print('INDEPENDENT ALL END MAPS',[(m,len(q)) for m,q in endmaps.items()],seam_controls,flush=True)
# All bounded strip distance queries are exact in physical key+phase.
driver=pin('programs/2026-12-08-rectangle-narrow-sparse-join.py','70f2b0fdb9fdf8e1ffe942dfd5f150e0eb0c9a2de06535eb9d3864dfc3230514')
pin('programs/2026-12-08-rectangle-narrow-sparse-forward.rs','65ad4b5cf4137fb7cff aaf085d43e814a891bc5d73dd90061963019c38771540'.replace(' ',''))
pin('programs/2026-12-08-rectangle-narrow-sparse-reverse.rs','0b0d56ff737268c7e66b583ae3f93067035d6683fc5b99edbb60457a7657704b')
queries={18:(2,[1,4]),19:(3,[0,1,2,3]),20:(2,[1,4]),21:(2,[0]),22:(2,[3,4]),23:(2,[0,3]),24:(2,[0,1,2,3])}
reports={};closed=set();mask_checks=0
def mask(ok):return int.from_bytes(np.packbits(ok,bitorder='little').tobytes(),'little')
for m,(cap,rs) in queries.items():
 subprocess.run([sys.executable,'-B',str(driver),str(m),str(cap),*map(str,rs)],check=True)
 rep=json.loads(Path(f'rectangle-ns-{m}.json').read_bytes());reports[m]=rep
 a,b,lm=cfg[m];L0=lm-60
 raw=Path(f'rectangle-ns-{m}-forward.bin').read_bytes()
 d0={(u,v,r):c for u,v,r,c in struct.iter_unpack('<IIBB',raw)}
 d1={(u,v,r):c for u,v,r,c in struct.iter_unpack('<IIBB',Path(f'rectangle-ns-{m}-reverse.bin').read_bytes())}
 assert d0==d1
 dist=defaultdict(dict)
 for (u,v,r),c in d0.items():dist[u,r][v]=c
 # Independent exact cost-class bitset join: no sparse-default
 # baseline min. Each right state belongs to exactly one distance class
 # per endpoint, and exactly one local price class.
 for row in rep['rows']:
  r=row['r'];budget=14-2*((2*(m+1)*r+2*m)%5)-10*int(m%5==r==4)
  assert row['budget']==budget
  R={k:c for k,c in endmaps[m].items() if c<=budget-L0}
  for i,t in enumerate((a,b)):
   for (x,y),c in pairmaps[t].items():
    if c+6<=budget-L0:
     key=(x,-1) if i==0 else (-1,x)
     R[key]=min(R.get(key,100),c+6)
  if 12<=budget-L0:R[-1,-1]=12
  R={k:max(c,L0) for k,c in R.items() if max(c,L0)<=budget-L0}
  P={k:c for k,c in R.items() if c<=budget//2}
  assert (len(P),len(R))==(row['cheap'],row['end_bank'])
  groups=defaultdict(list)
  for (x,y),c in R.items():groups[y<0,x<0].append((y,x,c))
  lower={}
  for pat,rr in groups.items():
   allmask=(1<<len(rr))-1;g=[defaultdict(list),defaultdict(list)]
   costs=np.array([c for x,y,c in rr],dtype=np.int16)
   levels=sorted(set(map(int,costs)));cm=[(c,mask(costs==c)) for c in levels]
   for i,(x,y,c) in enumerate(rr):g[0][x].append(i);g[1][y].append(i)
   @lru_cache(maxsize=4096)
   def word(side,k):
    z=0
    for i in g[side].get(k,()):z|=1<<i
    return z
   @lru_cache(maxsize=4096)
   def classes(side,u):
    if u<0 or pat[side]:return ((0,allmask),)
    mm=[0]*(cap+2)
    for k,c in dist[u,(r-m)%5].items():mm[c]|=word(side,k)
    union=0
    for z in mm[:-1]:
     assert not (union&z);union|=z
    mm[-1]=allmask^union
    return tuple((i,z) for i,z in enumerate(mm) if z)
   for (x,y),c in P.items():
    best=100
    for d0,z0 in classes(0,x):
     for d1,z1 in classes(1,y):
      z=z0&z1
      if not z:continue
      q=next(c0 for c0,mm in cm if z&mm)
      best=min(best,c+d0+d1+q);mask_checks+=1
    br=('-' if x<0 or y<0 else '+')+('-' if any(pat) else '+')
    lower[br]=min(lower.get(br,100),best)
  assert lower==row['branches'],(m,r,lower,row['branches'])
  if min(lower.values())>budget:closed.add((m,r))
 print('INDEPENDENT BITSET MINIMA',m,[(r['r'],r['lower']) for r in rep['rows']],flush=True)
print('COMPLETE RELAXED EXCLUSIONS',sorted(closed),'mask checks',mask_checks,flush=True)
assert closed=={(18,1),(18,4),(19,0),(19,2),(19,3),(20,1),(20,4),(21,0),(22,3),(22,4),(24,0),(24,1),(24,2),(24,3)}
# Width19 last equality: all36 surviving perimeter pairs have end cost64
# each and both horizontal paid charges zero. Full core row compatibility.
src=pin('programs/2026-12-08-rectangle-width19-coupled-zero.py','fe5588b7694a9bb6e11be50d65be7e751ee29f06003707218e02309c57df712f')
exec(compile(src.read_text(encoding='utf-8'),str(src),'exec'),globals())
width19=result.copy();assert width19['excluded'] and width19['history'][2][1]==0
# Independently verify the relevant full all-tag zero edges by actual
# literal cross sums, with arbitrary inward ghost.
raw=pin('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib','bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677').read_bytes()
import zlib
pot=dict(struct.iter_unpack('<QB',zlib.decompress(raw)))
profile=np.array([[(k//3**i)%3 for i in range(8,-1,-1)] for k in range(K)],dtype=np.int16)
vert=profile.copy();vert[:,1:]+=profile[:,:-1];vert[:,:-1]+=profile[:,1:]
E0=lambda k:pot.get(rev(k),0)-pot.get(k,0)
@lru_cache(maxsize=200)
def literal(k):
 a,b=divmod(k,K);Z=profile+profile[a]+vert[b]
 out=set()
 for g in range(3):
  z=Z.copy();z[:,-1]+=g
  ok=(z>=2).all(axis=1)
  w=int(profile[b,0])+(z-2).sum(axis=1)
  # E(dst) is in [-4,4], so any tight edge has w<=5.
  for c in np.flatnonzero(ok&(w<=5)):
   key=b*K+int(c)
   if 2*(int(w[c])-1)+E0(k)-E0(key)==0:out.add((key,g))
 assert out==A.get(k,set())
 return out
f0={(a,b,p,g) for a,b in starts for p in range(3) for g in range(3)}
for j in range(2):
 nxt=set()
 for a,b,p,g in f0:
  for x,gt in literal(a):
   for y,gb in literal(b):
    if gt==g and int(profile[a%K,-1])+int(profile[b//K,-1])+p+gt+gb==2:nxt.add((x,y,gt,gb))
 f0=nxt;assert len(f0)==width19['history'][j+1][1]
assert not f0
closed.add((19,1))
# Width23: every surviving perimeter has a high corner at BOTH ends,
# for either checkerboard assignment (vertical reflection).
assert all({k for k,v in row['branches'].items() if v<=row['budget']}=={'--'} for row in reports[23]['rows'])
# At one physical end, if both T2<=35 then both T3>=36, and each T2<=32
# because end budget<=68. Shared actual vertical transition p: strengthened
# paired T3 union charge >= max(T2_A+T2_B+p,72-p,36+T2_A,36+T2_B).
# Literal seam enumeration of all cheap T2 endpoints and every actual g.
low2=[(a,b,c) for (a,b),c in pairmaps[2].items() if c<=2]
assert len(low2)==214
seams=[];checked=0
for (a,b,c),(x,y,d) in product(low2,repeat=2):
 p0,q0=divmod(b,K);r0,s0=divmod(rev(y),K)
 if q0!=r0:continue
 z=profile[p0]+vert[q0]+profile[s0]
 for g in range(3):
  zz=z.copy();zz[-1]+=g;checked+=1
  if zz.min()<2:continue
  paid=2*(int(profile[q0,0])+int((zz-2).sum())-1)+E0(b)-E0(rev(y))
  assert paid>=0
  low=max(c+d+paid,12-paid,6+c,6+d)
  if low<=8:seams.append((a,b,c,x,y,d,g,paid,low))
assert len(seams)==10 and {x[-1] for x in seams}=={8}
# Otherwise some T2>=36, other T3>=31 => union end>=67. For n>=24
# horizontal t3 regions disjoint, vertical overlap exactly one paid edge
# at each end. Hence total>=134. Budget132 excluded; budget134 equality
# forces a T3=31 corner at each end and all horizontal middle paths tight.
# A minimum T3 horizontal key cannot start a tight path of residue4.
roots=sorted({a for a,b,p,q in t3min});assert roots==[15970297,43762195]
reach=[]
for a in roots:
 seen=set();front={(a,0)}
 while front:
  seen|=front;front={(v,(r+1)%5) for u,r in front for v,g in literal(u)}-seen
 assert not any(r==4 for u,r in seen)
 reach.append([a,len(seen),sorted([u,r] for u,r in seen)])
assert [x[1] for x in reach]==[1,4]
width23=dict(low_T2_keys=len(low2),seam_checks=checked,surviving_seams=seams,minimum_both_cheap_end=68,minimum_high_T2_end=67,tight_path_roots=reach,scope='All n>=24 exact U. n=23 square not covered by strengthened disjointness.')
print('WIDTH23 COMPLETE n>=24',width23,flush=True)
closed.add((23,0));closed.add((23,3))
# Reconstruct the exact current762 representative set independently from
# prior frozen arithmetic and actual previous allocation thresholds.
part=PVER[PVER.index('prior=json.loads'):PVER.index('old=np.zeros')]
exec(compile(part,'prior-census-definitions','exec'),globals())
last=pin('evidence/rectangle-wide-narrow-final-r2-20261208/inputs/rectangle-wide-narrow-final.json','fce1e60bccfac50a2401ac1e6cb0f59f86547eebdd37b71aa5ee61e3db873dbd')
prevres=json.loads(last.read_bytes());alloc=prevres['allocations'];oldwidths=Counter();newwidths=Counter();removed=[];left=[]
for m in range(18,25):
 lm,span,a,b=alloc[str(m)]
 for n in range(m,max(226,18+14+15*L.get(m,0))):
  if not retained(m,n):continue
  B0=134-2*((2*m*n+2*m+2*n)%5)-10*int(m%5==n%5==4)-2*lm
  if B0<0 or n>=span+B0+(B0+1)*L[m]:continue
  oldwidths[m]+=1
  if (m,n%5) in closed and (m,n)!=(23,23):removed.append([m,n])
  else:left.append([m,n]);newwidths[m]+=1
assert dict(oldwidths)=={int(k):v for k,v in prevres['widths'].items()} and sum(oldwidths.values())==762
# Independent arithmetic by residue progression, including exceptional square.
other=Counter()
for m in range(18,25):
 lm,span,a,b=alloc[str(m)]
 for r in range(5):
  if m%5==r==4:continue
  b0=budget(m,r);g=gain(m,26);c=b0-g
  B0=134-2*((2*m*r+2*m+2*r)%5)-10*int(m%5==r==4)-2*lm
  if B0<0:continue
  lim=span+B0+(B0+1)*L[m]
  for n in range(m+(r-m)%5,min(26,lim),5):
   if retained(m,n) and ((m,r) not in closed or (m,n)==(23,23)):other[m]+=1
  if b0<0 or c<0 or (m,r) in closed:continue
  lim=min(lim,oldlim(m,b0))
  if g:lim=min(lim,26+c+(c+1)*L[m])
  first=26+(r-26)%5
  other[m]+=max(0,(lim-1-first)//5+1)
assert {k:v for k,v in other.items() if v}==dict(newwidths)
res=dict(status='PASS',scope='Exact U all width19/24, width23 n>=24; additional residue families widths18,20,21,22. No square23 claim.',triangle=triangle_checks,paired_bank_counts={m:len(q) for m,q in endmaps.items()},independent_seam_checks=seam_controls,independent_bitset_checks=mask_checks,strip_reports=reports,width19=width19,width23=width23,independent_literal_tight_states=literal.cache_info().misses,closed=sorted(closed),old_kernel=762,new_kernel=len(left),newly_exact=len(removed),newly_reducible=0,widths=dict(newwidths),exact_removed=removed,remaining=left,independent_arithmetic_count=True)
Path('rectangle-narrow-pair-proof.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print('COMPLETE NARROW PROOF',len(removed),len(left),dict(newwidths),flush=True)
