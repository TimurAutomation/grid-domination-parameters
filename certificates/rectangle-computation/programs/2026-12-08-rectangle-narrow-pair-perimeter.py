"""Capped physical end relaxation for narrow rectangles, including all omitted high corners.
One cheap end reflected to left. Unknown expensive endpoint wildcard only drops constraints.
"""
from pathlib import Path
import numpy as np,struct,json,hashlib,subprocess,zlib
from collections import Counter
import sys
K=19683;rev=lambda k:(k%K)*K+k//K
mins=[0,0,0,1,2]
cfg={18:(0,0,62),19:(0,1,61),20:(0,2,64),21:(1,2,65),22:(2,2,64),23:(2,3,66),24:(3,3,64)}
m=int(sys.argv[1]);cap=int(sys.argv[2]) if len(sys.argv)>2 else 2
a,b,lm=cfg[m];L=lm-60
def read(p):return list(struct.iter_unpack('<IIB',Path(p).read_bytes()))
Q=read(f'rectangle-narrow-pair-{m}-{a}-{b}.bin')
C=[read(f'rectangle-narrow-corner-t{i}.bin') for i in (a,b)]
# Any actual high T_t>=36 costs >=6. Its unknown horizontal endpoint
# can be dropped, but known cheap corner must retain literal actual endpoint.
# For high-high both endpoints unknown; otherwise one high and one cheap.
def bank(B):
 endcap=B-L
 R={(x,y):c for x,y,c in Q if c<=endcap}
 for k,cc in enumerate(C):
  for x,y,c in cc:
   # if cheap side k known, high other cost >=6; vertical key unrestricted.
   v=c+6
   if v<=endcap:
    z=(x,-1) if k==0 else (-1,x)
    R[z]=min(R.get(z,100),v)
 if 12<=endcap:R[-1,-1]=12
 # Prior end lower applies to each wildcard state as well.
 R={k:max(c,L) for k,c in R.items() if max(c,L)<=endcap}
 return R
rs=[r for r in range(5) if 14-2*((2*(m+1)*r+2*m)%5)-10*int(m%5==r==4)>=2*L]
if len(sys.argv)>3:rs=[r for r in rs if r in set(map(int,sys.argv[3:]))]
banks={}
for r in rs:
 B=14-2*((2*(m+1)*r+2*m)%5)-10*int(m%5==r==4)
 R=bank(B);P={k:c for k,c in R.items() if c<=B//2}
 banks[r]=(B,P,R)
 print('BANK',m,r,B,'cheap',len(P),'all',len(R),'histcheap',dict(Counter(P.values())),'unknown',sum(-1 in k for k in P),flush=True)
ends=sorted({x for B,P,R in banks.values() for Q0 in (P,R) for k in Q0 for x in k if x>=0})
print('ENDPOINTS',len(ends),flush=True)
# Bound memory: never allocate enormous matrix. Use only actual cheap roots,
# with streamed row output; in this diagnostic choose small m23/24 first.
assert len(ends)<=6000,'RESOURCE'
Path(f'rectangle-narrow-pair-{m}-ends.bin').write_bytes(np.array(ends,dtype='<u4').tobytes())
raw=Path('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677'
Path('rectangle-narrow-pair-D.bin').write_bytes(zlib.decompress(raw))
for kind,name in [('forward','forward'),('reverse','dist')]:
 exe=str(Path(f'rectangle-narrow-pair-{kind}.exe').resolve())
 if not Path(exe).exists():subprocess.run(['rustc','--edition=2021','-O','programs/2026-12-08-rectangle-perimeter-budget-'+name+'.rs','-o',exe],check=True)
 subprocess.run([exe,'rectangle-narrow-pair-D.bin',f'rectangle-narrow-pair-{m}-ends.bin',f'rectangle-narrow-pair-{m}-{kind}.bin',str(cap)],check=True)
raw=Path(f'rectangle-narrow-pair-{m}-forward.bin').read_bytes()
assert raw==Path(f'rectangle-narrow-pair-{m}-reverse.bin').read_bytes()
D=np.frombuffer(raw,dtype=np.uint8).reshape(len(ends),len(ends),5)
assert np.array_equal(D,D.transpose(1,0,2))
idx={x:i for i,x in enumerate(ends)};idx[-1]=len(ends)
out=[]
for r,(B,P,R) in banks.items():
 # actual right end reflected through 180 degrees -> same bank, swapped endpoints.
 M=np.zeros((len(ends)+1,len(ends)+1),dtype=np.int16);M[:-1,:-1]=D[:,:,(r-m)%5]
 pairs=sorted(R);u=np.array([idx[x[1]] for x in pairs]);v=np.array([idx[x[0]] for x in pairs]);q=np.array([R[k] for k in pairs],dtype=np.int16)
 low=100;hist=Counter();surv=[];branch=Counter()
 for (x,y),c in P.items():
  z=c+q+M[idx[x],u]+M[idx[y],v]
  t=int(z.min()) if len(z) else 100;low=min(low,t)
  jj=np.flatnonzero(z<=B)
  for j in jj:
   br=('-' if -1 in (x,y) else '+')+('-' if -1 in pairs[j] else '+')
   branch[br]+=1
   if len(surv)<1000:surv.append([x,y,*pairs[j],c,int(q[j]),int(z[j])])
  hist[t]+=1
 row=dict(r=r,budget=B,lower=low,excluded=low>B,branches=dict(branch),cheap=len(P),end_bank=len(R),survivors=surv)
 out.append(row);print('RESULT',m,{k:v for k,v in row.items() if k!='survivors'},flush=True)
Path(f'rectangle-narrow-pair-perimeter-{m}.json').write_text(json.dumps(dict(status='PASS',scope='Necessary paired end + mod-five strip lower, wildcard high corners included',m=m,cap=cap,endpoint_count=len(ends),matrix_sha256=hashlib.sha256(raw).hexdigest(),rows=out),indent=2),encoding='utf-8')
