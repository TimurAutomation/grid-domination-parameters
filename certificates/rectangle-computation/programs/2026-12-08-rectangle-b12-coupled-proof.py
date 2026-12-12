"""Independent exact B12 residual: bounded physical strip languages and core receivers.
Uses frozen complete paired-end quotient from previous PASS, no unproved corner realization.
"""
from pathlib import Path
import numpy as np,struct,zlib,json,hashlib,subprocess,sys
from itertools import product
from collections import defaultdict,Counter
from functools import lru_cache
from heapq import heappush,heappop
def pin(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h,(str(p),h);return p
root='evidence/rectangle-narrow-pair-proof-20261208/inputs/'
banks={
 'rectangle-narrow-corner-t0.bin':'faf63f9e51cfbe153d9008e675f34a3be9d288d155d80f5c5b54633506604a3b',
 'rectangle-narrow-corner-t1.bin':'ae6a969a189fecebfe8d63494566410bcc521153aa6048f5c73567c4fa8337d3',
 'rectangle-narrow-corner-t2.bin':'69892cf1ab23a87b250de0813c8d93667f47c9865e5ec489ca20a87c6e912f7b',
 'rectangle-narrow-pair-20-0-2.bin':'f1e397ba2e0af9c46669a122badd785d34e1e8f4a210ec7db2778ce4eee3370e',
 'rectangle-narrow-pair-21-1-2.bin':'d8045e6d5bbade1338c3bc4e8d96c4c0bc22321296cff911852ddcd72249d39e',
 'rectangle-narrow-pair-22-2-2.bin':'6b9c9aac f5e9bb49269fcb0baba4ca31914426c34e91be7483bb3a70215e11bc'.replace(' ','')}
for n,h in banks.items():
 raw=pin(root+n,h).read_bytes()
 assert Path(n).read_bytes()==raw,(n,'live bank differs from frozen')
def read(p):return list(struct.iter_unpack('<IIB',Path(p).read_bytes()))
prior=json.loads(pin(root+'rectangle-narrow-pair-proof.json','1eb3c2803dcd434e75163696a4370db072b22a540835ab8a567144c60ec26501').read_bytes())
driver=pin('programs/2026-12-08-rectangle-narrow-sparse-join.py','70f2b0fdb9fdf8e1ffe942dfd5f150e0eb0c9a2de06535eb9d3864dfc3230514')
pin('programs/2026-12-08-rectangle-narrow-sparse-forward.rs','65ad4b5cf4137fb7cffaaf085d43e814a891bc5d73dd90061963019c38771540')
pin('programs/2026-12-08-rectangle-narrow-sparse-reverse.rs','0b0d56ff737268c7e66b583ae3f93067035d6683fc5b99edbb60457a7657704b')
cfg={20:(0,2,4,3),21:(1,2,5,1),22:(2,2,4,2)}
allres={};path_reports={}
for m,(a,b,L,r) in cfg.items():
 subprocess.run([sys.executable,'-B',str(driver),str(m),'3',str(r)],check=True)
 path_reports[m]=json.loads(Path(f'rectangle-ns-{m}.json').read_bytes())
src=pin('programs/2026-12-08-rectangle-b12-survivors.py','a22e80a6a93fc11c4be41d23d14d0198f92e9b59395f0c2b21996ed5ef5d9939')
subprocess.run([sys.executable,'-B',str(src)],check=True)
oldsurv=json.loads(Path('rectangle-b12-survivors.json').read_bytes())
# Independent candidate enumeration by price bucket and physical endpoint
# index. For wildcard defaults use0, unlisted known distances lower4.
for m,(a,b,L,r) in cfg.items():
 R={(x,y):c for x,y,c in read(f'rectangle-narrow-pair-{m}-{a}-{b}.bin') if c<=12-L}
 for t,k in ((a,0),(b,1)):
  for x,y,c in read(f'rectangle-narrow-corner-t{t}.bin'):
   if c+6<=12-L:
    z=(x,-1) if k==0 else (-1,x);R[z]=min(R.get(z,100),c+6)
 R={k:max(c,L) for k,c in R.items() if max(c,L)<=12-L}
 D=defaultdict(dict)
 rr=Path(f'rectangle-ns-{m}-forward.bin').read_bytes()
 fw=set(struct.iter_unpack('<IIBB',rr));bw=set(struct.iter_unpack('<IIBB',Path(f'rectangle-ns-{m}-reverse.bin').read_bytes()))
 assert fw==bw and len(fw)*10==len(rr)
 for x,y,j,c in fw:
  if j==(r-m)%5:D[x][y]=c
 # Group right physical keys by wildcard pattern; baseline (4 or0).
 groups=defaultdict(list)
 for (x,y),c in R.items():groups[y<0,x<0].append((y,x,c))
 data={}
 for pat,vs in groups.items():
  g0=defaultdict(list);g1=defaultdict(list);byc=defaultdict(list)
  for j,(u,v,c) in enumerate(vs):g0[u].append(j);g1[v].append(j);byc[c].append(j)
  data[pat]=(vs,g0,g1,byc)
 found=[]
 for (x,y),c in R.items():
  if c>6:continue
  for pat,(vs,g0,g1,byc) in data.items():
   p=0 if x<0 or pat[0] else 4;q=0 if y<0 or pat[1] else 4
   ix=set()
   for cc,js in byc.items():
    if c+cc+p+q<=12:ix.update(js)
   if p:
    for k in D[x]:ix.update(g0.get(k,()))
   if q:
    for k in D[y]:ix.update(g1.get(k,()))
   for j in ix:
    u,v,d=vs[j];p0=D[x].get(u,4) if p else 0;q0=D[y].get(v,4) if q else 0
    if c+d+p0+q0<=12:found.append((x,y,c,u,v,d,p0,q0))
 assert sorted(found)==sorted(map(tuple,oldsurv[str(m)]))
 assert all((s[0]>=0 or s[3]>=0) and (s[1]>=0 or s[4]>=0) for s in found)
 allres[m]=sorted(found)
assert {m:len(s) for m,s in allres.items()}=={20:32,21:14,22:12}
print('INDEPENDENT ALL SURVIVORS', {m:len(s) for m,s in allres.items()},flush=True)
# Actual paid path enumeration from independent all-ternary literal arrays.
K=19683;rev=lambda k:(k%K)*K+k//K
raw=pin('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib','bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677').read_bytes()
pot=dict(struct.iter_unpack('<QB',zlib.decompress(raw)))
P=((np.arange(K)[:,None]//(3**np.arange(8,-1,-1)))%3).astype(np.int16)
V=P.copy();V[:,1:]+=P[:,:-1];V[:,:-1]+=P[:,1:]
E=lambda k:pot.get(rev(k),0)-pot.get(k,0)
@lru_cache(maxsize=60000)
def literal(k,cap):
 a,b=divmod(k,K);Z=P+P[a]+V[b];out=[]
 for g in range(3):
  z=Z.copy();z[:,-1]+=g
  ok=(z>=2).all(axis=1);w=int(P[b,0])+(z-2).sum(axis=1)
  for i in np.flatnonzero(ok&(2*(w-1)<=cap-E(k)+4)):
   k2=b*K+int(i);cost=2*(int(w[i])-1)+E(k)-E(k2);assert cost>=0
   if cost<=cap:out.append((k2,g,cost))
 return tuple(out)
@lru_cache(maxsize=256)
def reachable(root0,cap):
 d={root0:0};heap=[(0,root0)];A=defaultdict(set)
 while heap:
  c,u=heappop(heap)
  if d[u]!=c:continue
  for v,g,z in literal(u,cap-c):
   A[u].add((v,g,z))
   if c+z<d.get(v,cap+1):d[v]=c+z;heappush(heap,(c+z,v))
 return set(d),A
def physical(l,r,cap):
 # One known end suffices. If both known, use the left graph only,
 # enforce right endpoint explicitly. No reliance on graph intersection.
 if l>=0:
  nodes,A=reachable(l,cap)
  return A,{l},{rev(r)} if r>=0 else nodes
 nodes,A=reachable(r,cap);Z=defaultdict(set)
 for u,es in A.items():
  for v,g,c in es:Z[rev(v)].add((rev(u),g,c))
 return Z,set(map(rev,nodes)),{rev(r)}
def pad(A,starts,n,cap):
 out={(u,0) for u in starts}
 for _ in range(n):
  out={(v,c+z) for u,c in out for v,g,z in A.get(u,()) if c+z<=cap}
 return out
def tails(A,ends,n,cap):
 B=defaultdict(set)
 for u,es in A.items():
  for v,g,z in es:B[v].add((u,g,z))
 return pad(B,ends,n,cap)
@lru_cache(maxsize=8)
def corebank(h):return np.array(list(product(range(3),repeat=h)),dtype=np.int16)
@lru_cache(maxsize=100000)
def cnext(h,prev,cur,x,y,cap):
 q=np.array(cur,dtype=np.int16);z=np.array(prev,dtype=np.int16)+q
 z[1:]+=q[:-1];z[:-1]+=q[1:];z[0]+=x;z[-1]+=y
 a=corebank(h);v=a+z;ok=(v>=2).all(axis=1);paid=2*(v-2).sum(axis=1)
 return tuple((tuple(map(int,a[i])),int(paid[i])) for i in np.flatnonzero(ok&(paid<=cap)))
def independently(m,a,b,r,s):
 lt,lb,c,rt,rb,d,_,_=s;cap=12-c-d;h=m-18;shift=b-a
 A,ai,ae=physical(lt,rt,cap);B,bi,be=physical(lb,rb,cap)
 aa=pad(A,ai,shift,cap);bb=tails(B,be,shift,cap)
 tail={}
 for v,z in bb:tail[v]=min(tail.get(v,100),z)
 phase=(r-m-shift)%5
 zero=phase==0 and any(u in ae and v in tail and c0+tail[v]<=cap for u,c0 in aa for v in bi)
 # Full first-state enumeration, actual core ghost tags, no core-prefix constraints.
 C=[tuple(map(int,p)) for p in corebank(h)];by=defaultdict(list)
 for q in C:by[q[0],q[-1]].append(q)
 f=set()
 for u,c0 in aa:
  for v in bi:
   for u2,g,px in A.get(u,()):
    for v2,j,py in B.get(v,()):
     left=cap-c0-px-py
     if left<0:continue
     for q in by[g,j]:
      for p in C:
       for w,e in cnext(h,p,q,int(P[u%K,-1]),int(P[v%K,-1]),left):
        f.add((u2,v2,q,w,c0+px+py+e))
 # Exact finite frontier recurrence, no length cap. Phase included in equality.
 history={};layers=[];accepted=[];n=1
 while f:
  key=(n%5,frozenset(f))
  if key in history:repeat=[history[key],n];break
  history[key]=n;layers.append(len(f))
  if n%5==phase and any(u in ae and v in tail and c0+tail[v]<=cap for u,v,p,q,c0 in f):accepted.append(n)
  f={(u2,v2,q,w,c0+px+py+e)
    for u,v,p,q,c0 in f for u2,g,px in A.get(u,()) if g==q[0]
    for v2,j,py in B.get(v,()) if j==q[-1] and c0+px+py<=cap
    for w,e in cnext(h,p,q,int(P[u%K,-1]),int(P[v%K,-1]),cap-c0-px-py)}
  n+=1
  assert sum(layers)+len(f)<2000000,'UNKNOWN_RESOURCE'
 return dict(zero=zero,accepted=accepted,layers=layers,repeat=repeat if f else None)
# Reproduce original two graph directions and exact core results, then
# independently test full language without graph intersection.
for name,h in [('b12-coupled','a7afeda693ec39b88006adde1790db5946a23dec2a3f69f2356070244a00c24e'),('b12-length20','4d7408dfb13ec72a7b1d0fcc60e34982f1e1c0ea9cd6a3e64f1408e47bea4b20')]:
 src=pin('programs/2026-12-08-rectangle-'+name+'.py',h)
 subprocess.run([sys.executable,'-B',str(src)],check=True)
orig=json.loads(Path('rectangle-b12-coupled.json').read_bytes());orig20=json.loads(Path('rectangle-b12-length20.json').read_bytes())['20']
reports={}
for m,(a,b,L,r) in cfg.items():
 rows=[]
 for s in allres[m]:
  j=oldsurv[str(m)].index(list(s))
  z=independently(m,a,b,r,s);rows.append(dict(survivor=s,**z))
  assert z['zero']==orig[str(m)][j]['zero']
  assert bool(z['accepted'])==orig[str(m)][j]['positive']
  if m==20:assert z['accepted']==orig20[j]['accepted'] and z['repeat']==orig20[j]['repeat']
  assert not z['repeat'] or not any(k>=z['repeat'][0] for k in z['accepted'])
  if m==20:assert set(z['accepted'])<={1}
  else:assert not z['accepted']
 print('INDEPENDENT ALL LENGTHS',m,'states',sum(sum(z['layers']) for z in rows),'nonempty',[z['accepted'] for z in rows if z['accepted']],'zero',sum(z['zero'] for z in rows),flush=True)
 reports[m]=rows
# Literal square22 case. Zero length requires exact both-known key reversal;
# all eight remaining combinations have two opposite high corners and two
# min T2 corners. Independently reconstruct every minimum triangle state.
zero=[z['survivor'] for z in reports[22] if z['zero']]
assert len(zero)==8 and all(s[2]==s[5]==6 and sum(k<0 for k in (s[0],s[1],s[3],s[4]))==2 and (s[0]<0)==(s[4]<0) for s in zero)
F={(a,b,(),()):0 for a,b,c in read('rectangle-narrow-corner-t0.bin') if c==0}
for t in range(2):
 G={}
 for (a,b,p,q),c in F.items():
  for u in product(range(3),repeat=t+1):
   if any(p[i]+(q[i-1] if i>0 else int(P[a//K,-1]))+(q[i] if i<t-1 else int(P[b//K,-1]))+u[i]+u[i+1]!=2 for i in range(t)):continue
   for a2,g,c0 in literal(a,0):
    if g!=u[0]:continue
    for b2,j,c1 in literal(b,0):
     if j==u[-1]:G[a2,b2,u,p]=0
 F=G
 assert {(a,b) for a,b,p,q in F}=={(a,b) for a,b,c in read(f'rectangle-narrow-corner-t{t+1}.bin') if c==0}
assert len(F)==2
src=pin('programs/2026-12-08-rectangle-narrow-minimum-triangles.py','28afaa9ca113bc0927d06b51922d8fcb46995562f79f9fd0292620d4391c6903')
subprocess.run([sys.executable,'-B',str(src)],check=True)
T=json.loads(Path('rectangle-narrow-minimum-triangles.json').read_bytes())[2]
assert set(F)=={(a,b,tuple(p),tuple(q)) for a,b,p,q,c in T}
# Independent full vectorized core enumeration, all unspecified ternary cells.
square_checks=0
for (a,b,p,q),(x,y,s,t) in product(F,repeat=2):
 A=np.full((4,4),-1,dtype=np.int16)
 A[0,0]=q[0];A[0,1]=p[0];A[1,0]=p[1]
 A[3,3]=t[0];A[3,2]=s[0];A[2,3]=s[1]
 todo=np.flatnonzero(A.ravel()<0);N=3**len(todo)
 Z=np.broadcast_to(A.ravel(),(N,16)).copy()
 Z[:,todo]=(np.arange(N)[:,None]//3**np.arange(len(todo)))%3;Z=Z.reshape(-1,4,4)
 cross=Z.copy();cross[:,1:]+=Z[:,:-1];cross[:,:-1]+=Z[:,1:];cross[:,:,1:]+=Z[:,:,:-1];cross[:,:,:-1]+=Z[:,:,1:]
 cross[:,0,1:3]+=P[list(divmod(a,K)),-1];cross[:,-1,1:3]+=P[list(divmod(x,K))[::-1],-1]
 cross[:,1:3,0]+=P[list(divmod(b,K)),-1];cross[:,1:3,-1]+=P[list(divmod(y,K))[::-1],-1]
 cross[:,0,0]=cross[:,0,-1]=cross[:,-1,0]=cross[:,-1,-1]=2
 assert not (cross==2).all(axis=(1,2)).any()
 square_checks+=N
assert square_checks==236196
print('SQUARE22 INDEPENDENT',square_checks,flush=True)
# Census from frozen exact finite representatives. Independent count by residue.
def closed(m,n):
 return (m==20 and n%5==3 and n>=28) or (m==21 and n%5==1 and n>=26) or (m==22 and n%5==2)
old=[tuple(x) for x in prior['remaining']];removed=[x for x in old if closed(*x)];remaining=[x for x in old if not closed(*x)]
assert len(old)==402 and len(set(old))==402 and len(removed)==87 and len(remaining)==315
assert Counter(m for m,n in removed)=={20:33,21:20,22:34}
assert Counter(m for m,n in remaining)=={18:183,20:49,21:35,22:47,23:1}
res=dict(status='PASS',scope='Exact U for width20 n=3 mod5 n>=28; width21 n=1 mod5 n>=26; width22 all n=2 mod5 including square22',path_reports=path_reports,survivors={m:len(s) for m,s in allres.items()},independent_languages=reports,literal_strip_calls=literal.cache_info().misses,literal_core_calls=cnext.cache_info().misses,square22_checks=square_checks,old_kernel=402,new_kernel=315,newly_exact=87,newly_reducible=0,exact_removed=removed,remaining=remaining,widths=dict(Counter(m for m,n in remaining)))
Path('rectangle-b12-coupled-proof.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print('COMPLETE',len(removed),len(remaining),res['widths'],'literal calls',res['literal_strip_calls'],res['literal_core_calls'],flush=True)
