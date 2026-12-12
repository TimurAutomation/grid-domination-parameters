"""Independent exact reduction of all original RECT2 to nine rectangles.
Complete cap4 path prices, full physical paired-end join, independent
actual core language replay incl six one-known-strip and resource case.
"""
from pathlib import Path
import numpy as np,struct,json,zlib,hashlib,subprocess,sys
from collections import defaultdict,Counter
from functools import lru_cache
K=19683
root='evidence/rectangle-narrow-pair-proof-20261208/inputs/'
def read(p):return list(struct.iter_unpack('<IIB',Path(p).read_bytes()))
def pin(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h,(str(p),h);return p
cfg={20:(0,2,4,0),21:(1,2,5,2),22:(2,2,4,1)}
raw=pin('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib','bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677').read_bytes()
Path('rectangle-b14-native-D.bin').write_bytes(zlib.decompress(raw))
exes={}
for name,h in [('forward','65ad4b5cf4137fb7cffaaf085d43e814a891bc5d73dd90061963019c38771540'),('reverse','0b0d56ff737268c7e66b583ae3f93067035d6683fc5b99edbb60457a7657704b')]:
 src=pin('programs/2026-12-08-rectangle-narrow-sparse-'+name+'.rs',h)
 exe=str(Path('rectangle-b14-native-'+name+'.exe').resolve())
 subprocess.run(['rustc','--edition=2021','-O',str(src),'-o',exe],check=True)
 exes[name]=exe
primary=json.loads(Path('rectangle-b14-survivors.json').read_bytes())
res={};stats={}
for m,(a,b,L,r) in cfg.items():
 B=14
 Q=read(root+f'rectangle-narrow-pair-{m}-{a}-{b}.bin');C=[read(root+f'rectangle-narrow-corner-t{i}.bin') for i in (a,b)]
 R={(x,y):max(c,L) for x,y,c in Q if c<=B-L}
 for i,CC in enumerate(C):
  for x,y,c in CC:
   if c+6<=B-L:
    key=(x,-1) if i==0 else (-1,x);R[key]=min(R.get(key,100),c+6)
 assert B-L<12
 P={k:c for k,c in R.items() if c<=7}
 roots=sorted({x for k in P for x in k if x>=0});ends=sorted({x for k in R for x in k if x>=0})
 Path(f'rectangle-b14-native-{m}-roots.bin').write_bytes(np.array(roots,dtype='<u4').tobytes())
 Path(f'rectangle-b14-native-{m}-ends.bin').write_bytes(np.array(ends,dtype='<u4').tobytes())
 for name,exe in exes.items():
  subprocess.run([exe,'rectangle-b14-native-D.bin',f'rectangle-b14-native-{m}-ends.bin',f'rectangle-b14-native-{m}-{name}.bin','4',f'rectangle-b14-native-{m}-roots.bin'],check=True)
 F=set(struct.iter_unpack('<IIBB',Path(f'rectangle-b14-native-{m}-forward.bin').read_bytes()))
 G=set(struct.iter_unpack('<IIBB',Path(f'rectangle-b14-native-{m}-reverse.bin').read_bytes()))
 assert F==G
 assert F==set(struct.iter_unpack('<IIBB',Path(f'rectangle-ns-{m}-forward.bin').read_bytes()))==set(struct.iter_unpack('<IIBB',Path(f'rectangle-ns-{m}-reverse.bin').read_bytes()))
 D=defaultdict(dict)
 for x,y,j,c in F:
  if j==(r-m)%5:D[x][y]=c
 # independent exact distance-class bitset intersection, not the primary
 # sparse candidate-default union. Partition all right states by local cost
 # and wildcard flags, and all endpoint-distance classes including omitted5.
 groups=defaultdict(list)
 for (x,y),c in R.items():groups[c,y<0,x<0].append((y,x))
 found=[];checks=0
 for (d,w0,w1),pairs in groups.items():
  N=len(pairs);ALL=(1<<N)-1
  idx=[defaultdict(list),defaultdict(list)]
  for i,(u,v) in enumerate(pairs):idx[0][u].append(i);idx[1][v].append(i)
  @lru_cache(maxsize=10000)
  def word(side,k):
   z=0
   for i in idx[side].get(k,()):z|=1<<i
   return z
  @lru_cache(maxsize=10000)
  def classes(side,k):
   if k<0 or (w0 if side==0 else w1):return ((0,ALL),)
   z=[0]*6
   for v,c in D[k].items():z[c]|=word(side,v)
   union=0
   for x in z[:5]:assert not (x&union);union|=x
   z[5]=ALL^union
   return tuple((i,x) for i,x in enumerate(z) if x)
  for (x,y),c in P.items():
   if c+d>B:continue
   for p,z0 in classes(0,x):
    if c+d+p>B:continue
    for q,z1 in classes(1,y):
     checks+=1
     if c+d+p+q>B:continue
     z=z0&z1
     while z:
      k=z&-z;z^=k;u,v=pairs[k.bit_length()-1]
      found.append((x,y,c,u,v,d,p,q))
  word.cache_clear();classes.cache_clear()
 assert sorted(found)==sorted(map(tuple,primary[str(m)]))
 stats[m]=dict(roots=len(roots),endpoints=len(ends),distances=len(F),cheap=len(P),bank=len(R),survivors=len(found),bitset_checks=checks)
 res[m]=sorted(found)
 print('INDEPENDENT ALL B14 JOINS',m,stats[m],flush=True)
assert {m:len(s) for m,s in res.items()}=={20:14783,21:2199,22:754}
# Independent exact core and single-strip language source. Its input
# records are now independently reconstructed, not just trusted.
subprocess.run([sys.executable,'-B','programs/2026-12-08-rectangle-b14-independent.py'],check=True)
lengths={}
for m,(a,b,L,r) in cfg.items():
 rows=json.loads(Path(f'rectangle-b14-independent-{m}.json').read_bytes())
 assert sorted(tuple(z['s']) for z in rows)==res[m]
 allowed=set();counts=Counter();repeats=0;states=0
 for z in rows:
  s=z['s'];is_single=s[0]==s[3]==-1 or s[1]==s[4]==-1
  assert 'unknown' not in z
  if z['repeat']:
   assert not any(k>=z['repeat'][0] for k in z['accepted'])
   repeats+=1
  if is_single:
   assert z['repeat'] is None
   allowed.update(m+k for k in z['accepted'])
  else:
   if z['zero']:allowed.add(m+b-a)
   allowed.update(m+b-a+k for k in z['accepted'])
  counts[(is_single,tuple(z['accepted']))]+=1;states+=sum(z['layers'])
 # Middle lengths shorter than alignment shift are not covered by the
 # positive-core proof. Keep those original dimensions separately.
 for n in range(m,m+b-a):
  if n%5==r:allowed.add(n)
 lengths[m]=sorted(allowed)
 stats[m].update(allowed=lengths[m],language_counts={str(k):v for k,v in counts.items()},repeats=repeats,full_state_visits=states)
 print('EXACT ORIGINAL REMAINING LENGTHS',m,lengths[m],flush=True)
assert lengths=={20:[20,25,30],21:[22,27,37],22:[26]}
prior=json.loads(pin('evidence/rectangle-square18-proof-20261208/inputs/rectangle-square18-proof.json','441df4871b725865665cf68065440a9ea0265cc685d78db024912874bf8ced1e').read_bytes())
old=[tuple(x) for x in prior['remaining']]
keep={(m,n) for m,nn in lengths.items() for n in nn}|{(20,23),(21,21)}
assert keep<=set(old) and len(keep)==9
remaining=[x for x in old if x in keep];removed=[x for x in old if x not in keep]
assert len(old)==131 and len(removed)==122
assert all(m in cfg and n%5==cfg[m][3] and n not in lengths[m] for m,n in removed)
out=dict(status='PASS',scope='All original RECT2 exact U except prior narrow exceptions and nine explicit unresolved rectangles. No infinite tail remains.',old_kernel=131,new_kernel=9,newly_exact=122,newly_reducible=0,stats=stats,exact_removed=removed,remaining=remaining,widths=dict(Counter(m for m,n in remaining)))
Path('rectangle-b14-proof.json').write_text(json.dumps(out,indent=2))
print('COMPLETE ALL INFINITE FAMILIES',len(removed),remaining,flush=True)
