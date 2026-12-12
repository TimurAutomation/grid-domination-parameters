"""Reuse frozen width-nine exact potential; complete zero graph SCC classification."""
from pathlib import Path
from collections import deque
import subprocess,zlib,hashlib,json
p=Path('torus-width9-refined-potential.zlib')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='4efb22ba9078e70166fb0f374d6f21ef5c19d8125c0e2fb010d0af81426308a6'
raw=zlib.decompress(p.read_bytes());assert hashlib.sha256(raw).hexdigest()=='3e410c99a8dfb93f88f16e4f36eb651603782468f6e78ebcda686b892803272a'
Path('width9-pinned-potential.bin').write_bytes(raw)
subprocess.run(['rustc','-O','2026-12-09-torus-width9-zero.rs','-o','torus-width9-zero.exe'],check=True)
subprocess.run([str(Path('torus-width9-zero.exe').resolve())],check=True)
G={}
for l in Path('torus-width9-zero-core.txt').read_text().splitlines():
 u,*v=map(int,l.split());G[u]=v
R={u:[] for u in G}
for u,vs in G.items():
 for v in vs:R[v].append(u)
seen=set();order=[]
for u in G:
 if u in seen:continue
 seen.add(u);stack=[(u,iter(G[u]))]
 while stack:
  a,it=stack[-1]
  try:v=next(it)
  except StopIteration:order.append(a);stack.pop();continue
  if v not in seen:seen.add(v);stack.append((v,iter(G[v])))
seen=set();scc=[]
for u in reversed(order):
 if u in seen:continue
 seen.add(u);stack=[u];L=[]
 while stack:
  a=stack.pop();L.append(a)
  for v in R[a]:
   if v not in seen:seen.add(v);stack.append(v)
 if len(L)>1 or u in G[u]:scc.append(L)
M=[x for x in range(512) if x.bit_count()<=2]+[511]*7
def dec(u):
 out=[]
 for _ in range(4):out.append(u%53);u//=53
 return out[::-1]
res=[]
for L in scc:
 S=set(L);simple=all(sum(v in S for v in G[u])==1 for u in L)
 row=dict(size=len(L),simple=simple,has_wildcard=any(any(x>=46 for x in dec(u)) for u in L),states=sorted(L))
 if simple:
  a=min(S);w=[];u=a
  while True:
   w.append(M[dec(u)[2]])
   u=next(v for v in G[u] if v in S)
   if u==a:break
  assert len(w)==len(L)
  row['word']=w
 res.append(row)
print('zero cyclic SCCs',[(x['size'],x['simple'],x['has_wildcard']) for x in res],flush=True)
Path('torus-width9-zero-scc.json').write_text(json.dumps(dict(status='PASS',core_states=len(G),core_edges=sum(map(len,G.values())),scc=res),indent=2))
