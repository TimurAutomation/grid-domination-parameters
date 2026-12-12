"""Independent width18 proof: all n>=18 except n18,23.
Frozen complete joint banks, rederived sparse bidirectional paths, exact
independent signed first-price, bitset joins, physical mutual ghost automata.
"""
from pathlib import Path
import numpy as np,struct,json,zlib,hashlib,subprocess,sys
from collections import defaultdict,Counter
from functools import lru_cache
from heapq import heappush,heappop
def pin(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h,(str(p),h);return p
root='evidence/rectangle-narrow-pair-proof-20261208/inputs/'
def read(p):return list(struct.iter_unpack('<IIB',Path(p).read_bytes()))
Q=read(pin(root+'rectangle-narrow-pair-18-0-0.bin','fb4e4946ab7f63359c4a9ec0076768986c27dd8740a75245f48595e8de93409a'))
C=read(pin(root+'rectangle-narrow-corner-t0.bin','faf63f9e51cfbe153d9008e675f34a3be9d288d155d80f5c5b54633506604a3b'))
K=19683;rev=lambda k:(k%K)*K+k//K
raw=pin('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib','bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677').read_bytes()
raw=zlib.decompress(raw);Path('rectangle-w18-proof-D.bin').write_bytes(raw)
D=dict(struct.iter_unpack('<QB',raw));E=lambda k:D.get(rev(k),0)-D.get(k,0)
assert max(D.values())==4 and min(D.values())>=0
P=((np.arange(K)[:,None]//(3**np.arange(8,-1,-1)))%3).astype(np.int16)
V=P.copy();V[:,1:]+=P[:,:-1];V[:,:-1]+=P[:,1:]
PP=[tuple(map(int,p)) for p in P];VV=[tuple(map(int,p)) for p in V]
powers=[3**i for i in range(8,-1,-1)]
def bank(B):
 R={(x,y):max(c,2) for x,y,c in Q if c<=B-2}
 for x,y,c in C:
  if c+6<=B-2:
   for k in ((x,-1),(-1,x)):R[k]=min(R.get(k,100),c+6)
 if B>=14:R[-1,-1]=12
 return R
roots=set();ends=set();counts={}
for B in (10,12,14):
 R=bank(B);P0={k:c for k,c in R.items() if c<=B//2}
 roots.update(x for k in P0 for x in k if x>=0);ends.update(x for k in R for x in k if x>=0)
 counts[B]=[len(P0),len(R)]
assert len(roots)==4011 and len(ends)==25041
Path('rectangle-w18-proof-roots.bin').write_bytes(np.array(sorted(roots),dtype='<u4').tobytes())
Path('rectangle-w18-proof-ends.bin').write_bytes(np.array(sorted(ends),dtype='<u4').tobytes())
for name,h in [('forward','65ad4b5cf4137fb7cffaaf085d43e814a891bc5d73dd90061963019c38771540'),('reverse','0b0d56ff737268c7e66b583ae3f93067035d6683fc5b99edbb60457a7657704b')]:
 src=pin('programs/2026-12-08-rectangle-narrow-sparse-'+name+'.rs',h)
 exe=str(Path('rectangle-w18-proof-'+name+'.exe').resolve())
 subprocess.run(['rustc','--edition=2021','-O',str(src),'-o',exe],check=True)
 subprocess.run([exe,'rectangle-w18-proof-D.bin','rectangle-w18-proof-ends.bin','rectangle-w18-proof-'+name+'.bin','3','rectangle-w18-proof-roots.bin'],check=True)
F=set(struct.iter_unpack('<IIBB',Path('rectangle-w18-proof-forward.bin').read_bytes()))
G=set(struct.iter_unpack('<IIBB',Path('rectangle-w18-proof-reverse.bin').read_bytes()))
oldF=set(struct.iter_unpack('<IIBB',pin('rectangle-ns-18-forward.bin','862d74d6bb4cf0e3bd6dcd97863553d38029d358a96e5d3757eebcccc6560a23').read_bytes()))
oldG=set(struct.iter_unpack('<IIBB',pin('rectangle-ns-18-reverse.bin','8ea6dea8399b6f19e1cf86b8746a533d6d82b5aba97144357a0b0f2480ea09df').read_bytes()))
assert F==G==oldF==oldG and len(F)==10167
print('EXACT BOTH DIRECTIONS',counts,len(roots),len(ends),len(F),flush=True)
# Independent signed first-step lower: a successor >= deficit vector.
# E(dest)<=4. Any extra >=2 cannot beat normal baseline. Only the exact
# minimal vector and its one-digit increments may improve it.
@lru_cache(maxsize=100000)
def price(k,g):
 a,b=divmod(k,K);s=[PP[a][i]+VV[b][i]+(g if i==8 else 0) for i in range(9)]
 lo=[max(0,2-x) for x in s];w=PP[b][0]+sum(max(0,x-2) for x in s)
 base=2*(w-1)+E(k);v=sum(x*y for x,y in zip(lo,powers));dest=b*K+v
 z=min(base,base-E(dest))
 for i,x in enumerate(lo):
  if x<2:z=min(z,base+2-E(dest+powers[i]))
 return max(0,z)
first={}
for a,b,c in Q:
 if c>12:continue
 c=max(c,2);x=price(a,PP[b%K][-1]);y=price(b,PP[a%K][-1])
 if c+x+y<=14:first[a,b]=(c,x,y)
high={}
for a,b,c in C:high[a]=min(high.get(a,100),c+6)
for a,c in high.items():
 x=min(price(a,g) for g in range(3))
 if c+x<=14:first[a,-1]=(c,x,0);first[-1,a]=(c,0,x)
first[-1,-1]=(12,0,0)
oldraw=pin('rectangle-width18-first-bank-priced.bin','f87c473badced8ae6045bed19684eb342341116c7d08d3286182318b1d79c458').read_bytes()
oldfirst={(a if a!=2**32-1 else -1,b if b!=2**32-1 else -1):(c,x,y) for a,b,c,x,y in struct.iter_unpack('<IIBBB',oldraw)}
assert first==oldfirst and len(first)*11==len(oldraw)
hist=Counter(sum(v) for v in first.values());assert min(hist)==3
print('INDEPENDENT FIRST BANK',len(first),dict(sorted(hist.items())),price.cache_info().misses,flush=True)
# Independent join: partition all right states by three local prices and
# exact capped distance classes. Wildcard endpoint has path lower0.
orig10=json.loads(pin('rectangle-width18-b10-coupled.json','d2feab3927161add257390859d9d659eee81fcf521041deccd6f6e473bb5d02e').read_bytes())
orig12=json.loads(pin('rectangle-width18-b12-coupled.json','5528d44dc10f32f8febdea406d60209e61a407ca865026bd78a8aaae54e1b055').read_bytes())
orig14=json.loads(pin('rectangle-width18-b14-coupled.json','86ab1cc65042e176be71bc541e53cd87562efb56d4cccd22cb3069befd6338b8').read_bytes())
allorig={2:orig10,0:orig12,3:orig14};allres={};joins={}
for r,B in ((2,10),(0,12),(3,14)):
 R0=bank(B)
 R={k:(c,0,0) for k,c in R0.items()} if r==2 else {k:v for k,v in first.items() if sum(v)<=B-3}
 cheap={k:v for k,v in R.items() if sum(v)<=B//2}
 assert all(x<0 or x in roots for k in cheap for x in k) and all(x<0 or x in ends for k in R for x in k)
 rr=[(b,a,c,y,x) for (a,b),(c,x,y) in R.items()]
 # group price triples and endpoint wildness once, use integer masks
 groups=defaultdict(list)
 for j,(u,v,c,x,y) in enumerate(rr):groups[c,x,y,u<0,v<0].append(j)
 # Only group members with possible total even before distance query.
 records=[];maskchecks=0
 dist=defaultdict(dict)
 for x,y,j,c in F:
  if j==(r-18)%5:dist[x][y]=c
 # group-local bitset masks rather than full Cartesian expansion.
 for (d,x1,y1,w0,w1),ix in groups.items():
  pool=[rr[j] for j in ix];N=len(pool);full=(1<<N)-1
  idx=[defaultdict(list),defaultdict(list)]
  for i,(u,v,_,_,_) in enumerate(pool):idx[0][u].append(i);idx[1][v].append(i)
  @lru_cache(maxsize=10000)
  def bitword(side,k):
   z=0
   for i in idx[side].get(k,()):z|=1<<i
   return z
  @lru_cache(maxsize=10000)
  def classes(side,k):
   if k<0 or (w0 if side==0 else w1):return ((0,full),)
   z=[0]*5
   for v,c in dist[k].items():z[c]|=bitword(side,v)
   union=z[0]|z[1]|z[2]|z[3];z[4]=full^union
   return tuple((i,m) for i,m in enumerate(z) if m)
  for (a,b),(c,x,y) in cheap.items():
   if c+d+x+y+x1+y1>B:continue
   for p,z0 in classes(0,a):
    p=max(p,x+x1)
    if c+d+p+y+y1>B:continue
    for q,z1 in classes(1,b):
     q=max(q,y+y1);maskchecks+=1
     if c+d+p+q>B:continue
     z=z0&z1
     while z:
      bit=z&-z;z^=bit;u,v,_,_,_=pool[bit.bit_length()-1]
      records.append((a,b,c,u,v,d,p,q))
  bitword.cache_clear();classes.cache_clear()
 assert sorted(records)==sorted(tuple(z['s']) for z in allorig[r]),(r,len(records),len(allorig[r]))
 allres[r]=sorted(records);joins[r]=dict(B=B,cheap=len(cheap),bank=len(R),survivors=len(records),mask_checks=maskchecks)
 print('INDEPENDENT SURVIVORS',r,joins[r],flush=True)
assert {r:len(s) for r,s in allres.items()}=={2:48,0:510,3:13514}
# Independent exact all tagged edges using digit-lower and sum masks.
def mask(x):return int.from_bytes(np.packbits(x,bitorder='little').tobytes(),'little')
digit=[[mask(P[:,i]>=k) for k in range(3)] for i in range(9)]
profile_totals=P.sum(axis=1);sums=[mask(profile_totals<=k) for k in range(19)]
@lru_cache(maxsize=180000)
def edges(k,cap):
 a,b=divmod(k,K);base=[PP[a][i]+VV[b][i] for i in range(9)];out=[]
 for g in range(3):
  s=base[:];s[8]+=g
  lo=[max(0,2-x) for x in s];w=PP[b][0]+sum(max(0,x-2) for x in s)
  lim=(cap+2-E(k)+4)//2-w+sum(lo)
  if lim<sum(lo):continue
  z=sums[min(lim,18)]
  for i in range(9):z&=digit[i][lo[i]]
  while z:
   q=z&-z;z^=q;j=q.bit_length()-1
   nxt=b*K+j;pay=2*(w+int(profile_totals[j])-sum(lo)-1)+E(k)-E(nxt)
   assert pay>=0
   if pay<=cap:out.append((nxt,g,pay))
 return tuple(out)
@lru_cache(maxsize=1024)
def reach(root0,cap):
 d={root0:0};heap=[(0,root0)];A=defaultdict(set)
 while heap:
  c,u=heappop(heap)
  if d[u]!=c:continue
  for v,g,z in edges(u,cap-c):
   A[u].add((v,g,z))
   if c+z<d.get(v,cap+1):d[v]=c+z;heappush(heap,(c+z,v))
 return set(d),{u:tuple(v) for u,v in A.items()}
@lru_cache(maxsize=1024)
def backreach(root0,cap):
 N,A=reach(root0,cap);Z=defaultdict(set)
 for u,ee in A.items():
  for v,g,c in ee:Z[rev(v)].add((rev(u),g,c))
 return set(map(rev,N)),{u:tuple(v) for u,v in Z.items()}
@lru_cache(maxsize=2048)
def strip(l,r,cap):
 assert cap>=0 and (l>=0 or r>=0)
 if l>=0:
  N,A=reach(l,cap)
  if r>=0:
   NN,B=backreach(r,cap);N=N&NN
   # Only intersect reachable nodes, not edge sets. A safe relaxation;
   # terminal and accumulated joint charge remain exact.
   A={u:tuple((v,g,c) for v,g,c in A.get(u,()) if v in N) for u in N}
  return A,{l}&N,{rev(r)}&N if r>=0 else N
 N,A=backreach(r,cap);return A,N,{rev(r)}
tight=pin('evidence/rectangle-all-tag-tight-20261208/inputs/tight-edges.bin','613a723b0229a044cbf8f9095a47ad13c27e2f7452d4d09a6156fa1363205748').read_bytes()
U=defaultdict(set);idx=defaultdict(set)
for u,v,t in struct.iter_unpack('<IIB',tight):
 g=t%3;U[u].add((v,g));idx[g,PP[u%K][-1]].add(u)
def canon(s):
 a,b,c,x,y,d,p,q=s
 return min(s,(b,a,c,y,x,d,q,p),(x,y,d,a,b,c,p,q),(y,x,d,b,a,c,q,p))
def exact(s,B,r):
 a,b,c,x,y,d,p,q=s;cap=B-c-d
 if a==x==-1:a,b,x,y,p,q=b,a,y,x,q,p
 if b==y==-1:
  assert cap==0
  A,ai,ae=strip(a,x,0);f=set()
  for u in ai:
   for v,g,z in A.get(u,()):
    assert z==0
    for w in idx[PP[u%K][-1],g]:
     for k,h in U[w]:
      if h==PP[u%K][-1]:f.add((v,k,0))
  B0={u:tuple((v,g,0) for v,g in ee) for u,ee in U.items()};be=None;n=1
 else:
  A,ai,ae=strip(a,x,cap-q);B0,bi,be=strip(b,y,cap-p)
  f={(u,v,0) for u in ai for v in bi};n=0
 hist={};sizes=[];accepted=[]
 while f:
  key=(n%5,frozenset(f))
  if key in hist:repeat=[hist[key],n];break
  hist[key]=n;sizes.append(len(f))
  if n>0 and n%5==(r-18)%5 and any(u in ae and (be is None or v in be) for u,v,c0 in f):accepted.append(n)
  f={(u2,v2,c0+c1+c2) for u,v,c0 in f
     for u2,g,c1 in A.get(u,()) if g==PP[v%K][-1] and c0+c1<=cap
     for v2,h,c2 in B0.get(v,()) if h==PP[u%K][-1] and c0+c1+c2<=cap}
  n+=1
  assert sum(sizes)+len(f)<3000000,'UNKNOWN_RESOURCE'
 return dict(accepted=accepted,repeat=repeat if f else None,layers=sizes)
reports={}
for r,B in ((2,10),(0,12),(3,14)):
 cache={};hist=Counter();total=0
 for i,s in enumerate(allres[r]):
  k=canon(s)
  if k not in cache:cache[k]=exact(k,B,r)
  z=cache[k];allowed={5} if r==3 else set()
  assert set(z['accepted'])<=allowed,(r,s,z)
  assert not z['repeat'] or not any(a>=z['repeat'][0] for a in z['accepted'])
  hist[tuple(z['accepted'])]+=1;total+=sum(z['layers'])
  if (i+1)%2000==0:print('INDEPENDENT LANGUAGES',r,i+1,len(cache),edges.cache_info().misses,flush=True)
 # Primary proof independently retained and checked for its cycles;
 # any surviving repeat must have no positive accepted member.
 for z in allorig[r]:
  assert 'unknown' not in z
  assert set(z['accepted'])<=({0,5} if r==3 else set())
  if z['repeat']:
   assert not any(a>=z['repeat'][0] for a in z['accepted'])
 reports[r]=dict(canonical=len(cache),all_cases=len(allres[r]),positive_acceptances={str(k):v for k,v in hist.items()},total_full_state_visits=total,recurrences=sum(z['repeat'] is not None for z in cache.values()),edges_calls=edges.cache_info().misses)
 print('COMPLETE INDEPENDENT LANGUAGE',r,reports[r],flush=True)
# Count only original representatives in frozen exact residual.
prev=json.loads(pin('evidence/rectangle-square23-proof-20261208/inputs/rectangle-square23-proof.json','37aace734c5e6b9d1ef64ba470e1aff5479b338098d7b875fa69fa38a52e7aed').read_bytes())
old=[tuple(x) for x in prev['remaining']];removed=[x for x in old if x[0]==18 and x[1] not in (18,23)]
remaining=[x for x in old if x not in set(removed)]
assert len(old)==314 and len(removed)==181 and len(remaining)==133
assert Counter(m for m,n in remaining)=={18:2,20:49,21:35,22:47}
res=dict(status='PASS',scope='All original width18 except square18 and 18x23 exact U; transpose. Previously solved residue1/4 retained.',bidirectional_entries=len(F),first_bank=len(first),first_histogram=dict(hist) if False else dict(Counter(sum(v) for v in first.values())),first_price_controls=price.cache_info().misses,joins=joins,independent_languages=reports,old_kernel=314,new_kernel=133,newly_exact=181,newly_reducible=0,exact_removed=removed,remaining=remaining,widths=dict(Counter(m for m,n in remaining)))
Path('rectangle-width18-proof.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print('COMPLETE WIDTH18',len(removed),len(remaining),res['widths'],flush=True)
