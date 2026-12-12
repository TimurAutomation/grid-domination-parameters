from pathlib import Path
import importlib.util,json
p=Path('programs/2026-12-08-rectangle-b12-coupled.py');sp=importlib.util.spec_from_file_location('paired',p);M=importlib.util.module_from_spec(sp);sp.loader.exec_module(M)
d=json.loads(Path('rectangle-b14-survivors.json').read_bytes());rows=[]
for m,r in [(20,0),(21,2),(22,1)]:
 for s in d[str(m)]:
  if not (s[0]==s[3]==-1 or s[1]==s[4]==-1):continue
  a,b,c,x,y,e,lx,ly=s;cap=14-c-e
  if a<0:a,b,x,y,lx,ly=b,a,y,x,ly,lx
  N,A,I,F=M.strip(a,x,cap);f={u:0 for u in I};hist={};accepted=[];sizes=[];n=0
  while f:
   key=(n%5,frozenset(f.items()))
   if key in hist:rep=[hist[key],n];break
   hist[key]=n;sizes.append(len(f))
   if n%5==(r-m)%5 and any(u in F for u in f):accepted.append(n)
   g={}
   for u,c0 in f.items():
    for v,z,q in A.get(u,()):
     if c0+q<=cap:g[v]=min(g.get(v,cap+1),c0+q)
   f=g;n+=1
  z=dict(m=m,s=s,nodes=len(N),sizes=sizes,accepted=accepted,repeat=rep if f else None);rows.append(z);print(z)
Path('rectangle-b14-sameunknown-single.json').write_text(json.dumps(rows,indent=2))
