"""Exact sparse paired-end min-plus relaxation, including omitted expensive corners."""
from pathlib import Path
import numpy as np,struct,json,hashlib,subprocess,zlib,sys
from collections import Counter,defaultdict
cfg={18:(0,0,62),19:(0,1,61),20:(0,2,64),21:(1,2,65),22:(2,2,64),23:(2,3,66),24:(3,3,64)}
m=int(sys.argv[1]);cap=int(sys.argv[2]);assert 0<=cap<=6
a,b,lm=cfg[m];L=lm-60
def read(p):return list(struct.iter_unpack('<IIB',Path(p).read_bytes()))
Q=read(f'rectangle-narrow-pair-{m}-{a}-{b}.bin')
C=[read(f'rectangle-narrow-corner-t{i}.bin') for i in (a,b)]
def bank(B):
 endcap=B-L
 R={(x,y):c for x,y,c in Q if c<=endcap}
 for k,cc in enumerate(C):
  for x,y,c in cc:
   if c+6<=endcap:
    z=(x,-1) if k==0 else (-1,x)
    R[z]=min(R.get(z,100),c+6)
 if 12<=endcap:R[-1,-1]=12
 return {k:max(c,L) for k,c in R.items() if max(c,L)<=endcap}
rs=[r for r in range(5) if 14-2*((2*(m+1)*r+2*m)%5)-10*int(m%5==r==4)>=2*L]
if len(sys.argv)>3:rs=[r for r in rs if r in set(map(int,sys.argv[3:]))]
banks={}
for r in rs:
 B=14-2*((2*(m+1)*r+2*m)%5)-10*int(m%5==r==4)
 R=bank(B);P={k:c for k,c in R.items() if c<=B//2};banks[r]=(B,P,R)
 print('BANK',m,r,B,len(P),len(R),flush=True)
ends=sorted({x for B,P,R in banks.values() for k in R for x in k if x>=0})
roots=sorted({x for B,P,R in banks.values() for k in P for x in k if x>=0})
Path(f'rectangle-ns-{m}-ends.bin').write_bytes(np.array(ends,dtype='<u4').tobytes())
Path(f'rectangle-ns-{m}-roots.bin').write_bytes(np.array(roots,dtype='<u4').tobytes())
raw=Path('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677'
Path('rectangle-ns-D.bin').write_bytes(zlib.decompress(raw))
for kind in ('forward','reverse'):
 exe=str(Path(f'rectangle-ns-{kind}.exe').resolve())
 subprocess.run(['rustc','--edition=2021','-O',f'programs/2026-12-08-rectangle-narrow-sparse-{kind}.rs','-o',exe],check=True)
 subprocess.run([exe,'rectangle-ns-D.bin',f'rectangle-ns-{m}-ends.bin',f'rectangle-ns-{m}-{kind}.bin',str(cap),f'rectangle-ns-{m}-roots.bin'],check=True)
def matrix(kind):
 raw=Path(f'rectangle-ns-{m}-{kind}.bin').read_bytes()
 ans={}
 for u,v,r,c in struct.iter_unpack('<IIBB',raw):
  assert (u,v,r) not in ans and u in roots_set and v in ends_set and 0<=r<5 and c<=cap
  ans[u,v,r]=c
 return ans
roots_set=set(roots);ends_set=set(ends)
D=matrix('forward');assert D==matrix('reverse')
dist=defaultdict(dict)
for (u,v,r),c in D.items():dist[u,r][v]=c
print('SPARSE',m,'roots',len(roots),'ends',len(ends),'entries',len(D),flush=True)
out=[]
for r,(B,P,R) in banks.items():
 phase=(r-m)%5
 # Four wildcard patterns keep default path costs exact. Physical right
 # end is rotated180, so right top/bottom are y/x of common bank.
 groups=defaultdict(list)
 for (x,y),c in R.items():groups[y<0,x<0].append((y,x,c))
 data={}
 for pat,rr in groups.items():
  g0=defaultdict(list);g1=defaultdict(list)
  for i,(u,v,c) in enumerate(rr):g0[u].append(i);g1[v].append(i)
  data[pat]=(rr,g0,g1,min(c for u,v,c in rr))
 lower={};controls=0;direct_checks=0
 for i,((x,y),c) in enumerate(P.items()):
  dx=dist[x,phase] if x>=0 else {};dy=dist[y,phase] if y>=0 else {}
  for pat,(rr,g0,g1,minc) in data.items():
   d0=0 if x<0 or pat[0] else cap+1
   d1=0 if y<0 or pat[1] else cap+1
   # At least one right state realizes minc. Both real truncated
   # distances <= their defaults, so baseline >= actual minimum.
   # All states improving either default are explicitly visited.
   best=c+minc+d0+d1
   cand=set()
   if d0:
    for k in dx:cand.update(g0.get(k,()))
   if d1:
    for k in dy:cand.update(g1.get(k,()))
   for j in cand:
    u,v,z=rr[j]
    best=min(best,c+z+(dx.get(u,d0) if d0 else 0)+(dy.get(v,d1) if d1 else 0))
   # Independent direct literal calculation on all small groups and
   # a deterministic set of full large groups. No default baseline trick.
   if len(P)*len(R)<=2_000_000 or i<4 or i%257==0:
    direct=min(c+z+(dx.get(u,d0) if d0 else 0)+(dy.get(v,d1) if d1 else 0) for u,v,z in rr)
    assert direct==best
    controls+=1;direct_checks+=len(rr)
   br=('-' if x<0 or y<0 else '+')+('-' if any(pat) else '+')
   lower[br]=min(lower.get(br,100),best)
 row=dict(r=r,budget=B,lower=min(lower.values()),branches=lower,excluded=min(lower.values())>B,cheap=len(P),end_bank=len(R),direct_controls=controls,direct_pair_checks=direct_checks)
 out.append(row);print('RESULT',m,row,flush=True)
h=hashlib.sha256(b''.join(struct.pack('<IIBB',u,v,r,c) for (u,v,r),c in sorted(D.items()))).hexdigest()
Path(f'rectangle-ns-{m}.json').write_text(json.dumps(dict(status='PASS',scope='Complete necessary paired-end relaxation with capped2 path prices, explicit wildcard branches',m=m,roots=len(roots),endpoints=len(ends),entries=len(D),matrix_sha256=h,rows=out),indent=2),encoding='utf-8')
