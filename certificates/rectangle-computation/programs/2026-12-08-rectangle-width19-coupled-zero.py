"""Width19 residual equality: shifted coupled zero-charge strip paths.
Every physical actual middle core receiver has exact cross sum2.
"""
from pathlib import Path
import numpy as np,hashlib,json,struct
from collections import defaultdict,Counter
K=19683;rev=lambda k:(k%K)*K+k//K
f=Path('evidence/rectangle-all-tag-tight-20261208/inputs/tight-edges.bin')
assert hashlib.sha256(f.read_bytes()).hexdigest()=='613a723b0229a044cbf8f9095a47ad13c27e2f7452d4d09a6156fa1363205748'
e=np.fromfile(f,dtype=[('src','<u4'),('dst','<u4'),('tag','u1')]);assert len(e)==380049
A=defaultdict(set)
for u,v,t in e:A[int(u)].add((int(v),int(t)%3))
Q={(a,b):c for a,b,c in struct.iter_unpack('<IIB',Path('rectangle-narrow-pair-19-0-1.bin').read_bytes()) if c<=7}
P={k:c for k,c in Q.items() if c<=4}
D=defaultdict(dict)
for u,v,r,c in struct.iter_unpack('<IIBB',Path('rectangle-ns-19-forward.bin').read_bytes()):
 if r==2:D[u][v]=c
R0=defaultdict(list);R1=defaultdict(list)
for (a,b),c in Q.items():R0[b].append((a,b,c));R1[a].append((a,b,c))
surv=[]
for (a,b),c in P.items():
 # Both default4 gives c+d+8>=10>8; every survivor visited here.
 cand=set(t for x in D[a] for t in R0[x])|set(t for x in D[b] for t in R1[x])
 for u,v,d in cand:
  x=D[a].get(v,4);y=D[b].get(u,4)
  if c+d+x+y<=8:surv.append((a,b,c,u,v,d,x,y))
assert len(surv)==36 and set((s[2],s[5],s[-2],s[-1]) for s in surv)=={(4,4,0,0)}
starts={(a,b) for a,b,c,u,v,d,x,y in surv};ends={(rev(v),rev(u)) for a,b,c,u,v,d,x,y in surv}
assert len(starts)==len(ends)==6
# Relax endpoint core weights to arbitrary ternary values, safe for exclusion.
f={(a,b,p,g) for a,b in starts for p in range(3) for g in range(3)}
def step(front):
 out=set()
 for a,b,p,g in front:
  # top center j = a%K, bottom state starts at column j=b//K,
  # bottom edge center j+1. Actual ghosts g_j and g_{j+1}.
  h=(a%K)%3+(b//K)%3+p+g
  for x,gt in A.get(a,()):
   if gt!=g:continue
   for y,gb in A.get(b,()):
    if h+gb==2:out.add((x,y,g,gb))
 return out
seen={};hist=[];accepted=[]
n=0
while (n%5,frozenset(f)) not in seen:
 seen[n%5,frozenset(f)]=n
 count=sum((a,b) in ends for a,b,p,g in f)
 hist.append([n,len(f),count])
 if n%5==2 and count:accepted.append(n)
 f=step(f);n+=1
 assert n<500,'RESOURCE'
start=seen[n%5,frozenset(f)];period=n-start
print('COUPLED',hist,'cycle',start,period,'accepted',accepted,flush=True)
result=dict(status='PASS',scope='Necessary coupled zero-charge shifted width19 middle, all n=1 mod5',surviving_perimeter_pairs=len(surv),starts=sorted(starts),ends=sorted(ends),history=hist,repeat_start=start,period=period,accepted=accepted,excluded=not accepted)
Path('rectangle-width19-coupled-zero.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
