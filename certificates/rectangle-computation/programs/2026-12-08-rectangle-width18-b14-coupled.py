"""Width18 B12 first-step strengthened survivors, exact contacting paths."""
from pathlib import Path
import json,sys,hashlib,struct
from collections import defaultdict,Counter
import importlib.util
p=Path('programs/2026-12-08-rectangle-width18-b10-coupled.py')
spec=importlib.util.spec_from_file_location('paired18',p);X=importlib.util.module_from_spec(spec);spec.loader.exec_module(X)
M=X.M;K=M.K;P=M.P
def same_unknown(s,B,r):
 a,b,c,x,y,d,lx,ly=s
 if a<0:a,b,x,y,lx,ly=b,a,y,x,ly,lx
 assert b==y==-1 and B-c-d==0
 nodes,A,ini,end=M.strip(a,x,0)
 # All possible unknown-strip tight edges, including all inward ghosts.
 f=Path('evidence/rectangle-all-tag-tight-20261208/inputs/tight-edges.bin')
 assert hashlib.sha256(f.read_bytes()).hexdigest()=='613a723b0229a044cbf8f9095a47ad13c27e2f7452d4d09a6156fa1363205748'
 U=defaultdict(set);idx=defaultdict(set)
 for u,v,t in struct.iter_unpack('<IIB',f.read_bytes()):
  g=t%3;U[u].add((v,g));idx[g,P[u%K][-1]].add(u)
 front=set()
 for u in ini:
  for v,g,z in A.get(u,()):
   assert z==0
   for w in idx[P[u%K][-1],g]:
    for q,h in U[w]:
     if h==P[u%K][-1]:front.add((v,q))
 n=1;seen=set();layers=[];accepted=[]
 while front:
  key=(n%5,frozenset(front))
  if key in seen:return dict(accepted=accepted,layers=layers,repeat=True)
  seen.add(key);layers.append(len(front))
  if n%5==(r-18)%5 and any(u in end for u,v in front):accepted.append(n)
  nxt=set()
  for u,v in front:
   for q,g,z in A.get(u,()):
    assert z==0
    if g!=P[v%K][-1]:continue
    for w,h in U[v]:
     if h==P[u%K][-1]:nxt.add((q,w))
  front=nxt;n+=1
  if len(front)>500000:return dict(unknown='resource',layers=layers)
 return dict(accepted=accepted,layers=layers,repeat=None)
data=json.loads(Path('rectangle-width18-first-join.json').read_bytes())['3']['survivors']
rows=[]
for i,s in enumerate(data):
 if s[0]==s[3]==-1 or s[1]==s[4]==-1:z=same_unknown(s,14,3)
 else:z=X.solve(s,14,3)
 rows.append(dict(s=s,**z))
 if any(k>0 for k in z.get('accepted',[])) or z.get('unknown') or i%1000==0:print('COUPLED B14',i,s,z,flush=True)
print('SUMMARY',Counter('UNKNOWN' if 'unknown'in z else (tuple(z['accepted']),str(z['repeat'])) for z in rows),flush=True)
Path('rectangle-width18-b14-coupled.json').write_text(json.dumps(rows,indent=2))

