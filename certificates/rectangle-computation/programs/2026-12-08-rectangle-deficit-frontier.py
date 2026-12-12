"""Exact cell-frontier solver, independently checked against full-column DP on small widths."""
from pathlib import Path
import numpy as np
from itertools import product
import subprocess,hashlib,json
rs=Path('programs/2026-12-08-rectangle-deficit-frontier.rs')
subprocess.run(['rustc','--edition=2021','-O',str(rs),'-o','deficit-frontier.exe'],check=True)
exe=str(Path('deficit-frontier.exe').resolve())
def run(m,cap,window):
 path=Path(f'deficit-width{m}.txt')
 subprocess.run([exe,str(m),str(cap),str(window),str(path)],check=True)
 lines=[x.split() for x in path.read_text().splitlines()]
 assert lines[0][:2]==['WIDTH',str(m)]
 vals=[int(x[2]) for x in lines if x[0]=='VALUE']
 states=int(lines[0][3]);maxsplit=int(lines[0][5])
 last=lines[-1];rec=None
 if last[0]=='EXACT':
  j,p,c,n=map(int,last[1:]);assert n==j+p==len(vals)
  assert vals[n-1]==vals[j-1]+c
  rec=dict(start=j,period=p,increment=c)
 else:assert last[0]=='UNKNOWN'
 return dict(width=m,states=states,max_split=maxsplit,values=vals,recurrence=rec,sha256=hashlib.sha256(path.read_bytes()).hexdigest())
def direct(m,n):
 P=np.array(list(product(range(3),repeat=m)),dtype=np.int16);K=len(P);mass=P.sum(axis=1)
 V=P.copy();V[:,1:]+=P[:,:-1];V[:,:-1]+=P[:,1:]
 need=np.zeros((K,K),dtype=np.int32)
 for i in range(m):need+=np.maximum(0,2-V[:,i,None]-P[None,:,i]).astype(np.int32)*3**(m-1-i)
 dp=np.full((K,K),30000,dtype=np.int32);dp[0]=mass
 vals=[]
 for _ in range(n):
  z=dp.T.copy().reshape((K,)+(3,)*m)
  for i in range(m,0,-1):
   for j in (1,0):
    a=[slice(None)]*(m+1);b=a.copy();a[i]=j;b[i]=j+1
    np.minimum(z[tuple(a)],z[tuple(b)],out=z[tuple(a)])
  dp=np.minimum(np.take_along_axis(z.reshape(K,K),need,axis=1)+mass,30000)
  vals.append(int(dp[:,0].min()))
 return vals
def count(m):
 d={(0,b):1 for b in range(3)};out=[1]
 for _ in range(m):
  out.append(sum(v*(3-min(2,a+b)) for (a,b),v in d.items()))
  e={}
  for (a,b),v in d.items():
   for c in range(3):e[b,c]=e.get((b,c),0)+v*(3-min(2,a+b+c))
  d=e
 return out
controls=[]
for m in range(1,8):
 r=run(m,45,20)
 assert r['values']==direct(m,len(r['values']))
 S=count(m);assert r['states']==S[m] and r['max_split']==max(S[i]*S[m-i] for i in range(m+1))
 controls.append(r)
print('Independent full-column small controls passed',flush=True)
r=run(11,150,20)
S=count(11);assert r['states']==S[11] and r['max_split']==max(S[i]*S[11-i] for i in range(12))
res=dict(status='PASS',controls=controls,original=r,boundary='Full-state equality proves all-length recurrence. UNKNOWN only if no full-vector repeat in observed cap/window; no extrapolation.')
Path('rectangle-deficit-frontier.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(dict(width=11,states=r['states'],max_split=r['max_split'],recurrence=r['recurrence']),flush=True)
