"""Independent finite physical collar + two-end exact core proof.
All raw candidate masks compared literally, not just counts.
"""
from pathlib import Path
import numpy as np,struct,json,zlib,hashlib
from collections import defaultdict,Counter
from itertools import product
from functools import lru_cache
from heapq import heappush,heappop
def pin(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h,(str(p),h);return p
K=19683;S=K*K;rev=lambda k:(k%K)*K+k//K
D=dict(struct.iter_unpack('<QB',zlib.decompress(pin('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib','bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677').read_bytes())))
E=lambda k:D.get(rev(k),0)-D.get(k,0)
powers=3**np.arange(8,-1,-1)
P=((np.arange(K)[:,None]//powers)%3).astype(np.int16)
V=P.copy();V[:,1:]+=P[:,:-1];V[:,:-1]+=P[:,1:]
PP=[tuple(map(int,p)) for p in P];VV=[tuple(map(int,p)) for p in V]
src=pin('programs/2026-12-08-rectangle-width18-proof.py','3cc9c55199a139de045048e5f526973756b0f1ba1069cd999c1d09cf7ed7dcde').read_text(encoding='utf-8')
exec(compile(src[src.index('# Independent exact all tagged edges'):src.index('tight=pin(')],'independent-tag-mask-edges','exec'),globals())
root='evidence/rectangle-narrow-pair-proof-20261208/inputs/'
C=[];H=[];J=[]
for t,h in enumerate(('faf63f9e51cfbe153d9008e675f34a3be9d288d155d80f5c5b54633506604a3b','ae6a969a189fecebfe8d63494566410bcc521153aa6048f5c73567c4fa8337d3','69892cf1ab23a87b250de0813c8d93667f47c9865e5ec489ca20a87c6e912f7b')):
 c={(a,b):v for a,b,v in struct.iter_unpack('<IIB',pin(root+f'rectangle-narrow-corner-t{t}.bin',h).read_bytes())};C.append(c)
 a=defaultdict(dict);b=defaultdict(dict)
 for (x,y),z in c.items():a[x][y]=z;b[y][x]=z
 H.append(a);J.append(b)
meta=json.loads(pin('rectangle-final-nine-banks.json','9fccacb705fc8f7d2c3366da43009da3f2001d77b45d113ff59779649b6669b1').read_bytes())
payload=zlib.decompress(pin('rectangle-final-nine-banks.zlib','1e7fe80dccccd672f3e27fdf27e0564f8e06b056ada4c72eae9d31dbbc2a59d0').read_bytes())
def bank(name,label):
 m,n=map(int,name.split('x'));z=meta[name][label];v=payload[z['start']:z['start']+z['size']]
 assert hashlib.sha256(v).hexdigest()==z['sha256']
 a={v[i:i+m*n] for i in range(0,len(v),m*n)};assert len(a)==z['count'];return a
# Independent forward recursion on literal tagged edges. If only right
# endpoint known, reverse the physical whole path, not its individual keys.
@lru_cache(maxsize=160000)
def suffix(k,n,cap,target):
 if n==0:return (((k,),(),0),) if target<0 or k==target else ()
 return tuple(((k,)+ss,(g,)+gg,c+z) for v,g,z in edges(k,cap) for ss,gg,c in suffix(v,n-1,cap-z,target))
def paths(l,r,cap,n):
 if l==r==-1:return (None,)
 if l>=0:return suffix(l,n,cap,rev(r) if r>=0 else -1)
 return tuple((tuple(rev(k) for k in ss[::-1]),gg[::-1],c) for ss,gg,c in suffix(r,n,cap,-1))
def literal(k):
 return np.r_[P[k//K],P[k%K]].astype(np.uint8)
def localxy(m,n,side,i,j):return (m-1-i if side>=2 else i)*n+(n-1-j if side%2 else j)
def faces(m,n,t,side,axis):
 return [localxy(m,n,side,i,8+t+z) if axis==0 else localxy(m,n,side,8+t+z,i) for z in range(2) for i in range(9)]
def put(F,idx,values):
 idx=np.asarray(idx);v=np.asarray(values,dtype=np.uint8)
 if np.any((F[idx]!=3)&(F[idx]!=v)):return False
 F[idx]=v;return True
def pathput(F,m,n,t,bot,path):
 if path is None:return True
 ss,gg,c=path
 assert all(x%K==y//K for x,y in zip(ss,ss[1:]))
 cols=[ss[0]//K]+[x%K for x in ss]
 rr=np.arange(9) if not bot else np.arange(m-1,m-10,-1)
 jj=np.arange(8+t,8+t+len(cols))
 if not put(F,(rr[:,None]*n+jj).ravel(),P[cols].T.ravel()):return False
 if gg and not put(F,(m-10 if bot else 9)*n+np.arange(9+t,9+t+len(gg)),gg):return False
 return True
def valid(F,m,n):
 a=np.minimum(F,2).reshape(m,n).astype(np.int16);s=a.copy();s[1:]+=a[:-1];s[:-1]+=a[1:];s[:,1:]+=a[:,:-1];s[:,:-1]+=a[:,1:]
 return (s>=2).all()
def endjoin(x,y,a,b,cap):
 if x<0:
  return [(rev(v),v,6+c) for v,c in H[b][y].items() if c+6<=cap]
 if y<0:
  return [(v,rev(v),6+c) for v,c in H[a][x].items() if c+6<=cap]
 z=H[b][y]
 return [(v,rev(v),c+z[rev(v)]) for v,c in H[a][x].items() if rev(v) in z and c+z[rev(v)]<=cap]
old12='evidence/rectangle-b12-coupled-proof-20261208/inputs/'
old14='evidence/rectangle-b14-proof-20261208/inputs/'
ss12=json.loads(pin(old12+'rectangle-b12-survivors.json','9a98f6e57b96d6fc12937199983b93555ffaf09191c41cad3e1646e1d185f0af').read_bytes())
len12=json.loads(pin(old12+'rectangle-b12-length20.json','a13d8fc465877db835e9fa84508b00808f864368631580b1e1bc531a5a1ef1ad').read_bytes())['20']
ss14={}
for m,h in [(20,'20572977bf20a5bab6a3470db8d3fc3e54097652af127b348c0fa6908eb0273a'),(21,'615f8ae1832d51d6634982ced580d67659073adfbb9e9cf604f53c3002ba301e'),(22,'f95198416c1a805db397da56a2e1b7e5d7316db250f39f e3cb76ed49d369dfdd'.replace(' ',''))]:
 ss14[m]=json.loads(pin(old14+f'rectangle-b14-independent-{m}.json',h).read_bytes())
def selected(m,n,a,b,B):
 if B==12:
  if m==21:return ss12['21']
  assert (m,n)==(20,23)
  return [s for s,z in zip(ss12['20'],len12) if n-m-b+a in z['accepted']]
 ell=n-m;out=[]
 for z in ss14[m]:
  s=z['s'];one=s[0]==s[3]==-1 or s[1]==s[4]==-1
  if (ell in z['accepted'] if one else ((ell==b-a and z['zero']) or ell-(b-a) in z['accepted'])):out.append(s)
 return out
def regenerate(m,n,a,b,B):
 out=set();ss=selected(m,n,a,b,B);checks=0
 for lt,lb,c,rt,rb,d,lx,ly in ss:
  cap=B-c-d;ell=n-m
  for x,y in product(paths(lt,rt,cap-ly,ell),paths(lb,rb,cap-lx,ell)):
   paid=(x[2] if x else 0)+(y[2] if y else 0)
   if paid>cap:continue
   F=np.full(m*n,3,dtype=np.uint8)
   if not pathput(F,m,n,a,False,x) or not pathput(F,m,n,b,True,y) or not valid(F,m,n):continue
   for (v,w,c0),(u,z,d0) in product(endjoin(lt,lb,a,b,B-d-paid),endjoin(rb,rt,a,b,B-c-paid)):
    if max(c,c0)+max(d,d0)+paid>B:continue
    q=F.copy();checks+=1
    if not all(put(q,faces(m,n,t,i,1),literal(k)) for i,t,k in ((0,a,v),(1,b,z),(2,b,w),(3,a,u))):continue
    if not all(put(q,faces(m,n,t,i,0),literal(k)) for i,t,k in ((0,a,lt),(1,b,rt),(2,b,lb),(3,a,rb)) if k>=0):continue
    if valid(q,m,n):out.add(q.tobytes())
 return out,len(ss),checks
def geometry(m,n,a,b):
 core=[i*n+j for i in range(9,m-9) for j in range(9,n-9)];cs=set(core);h=m-18;w=n-18
 neighbors=[];missing=[]
 for i,j in product(range(m),range(n)):
  q=[x*n+y for x,y in ((i,j),(i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=x<m and 0<=y<n]
  neighbors.append(q);missing.append(5-len(q))
 R=[];coef=[];face=[];ts=(a,b,b,a)
 for s,t in enumerate(ts):
  r={(i,j) for i,j in product(range(9),repeat=2)}
  r|={(i,j) for i in range(9) for j in range(9,9+t)}
  r|={(i,j) for i in range(9,9+t) for j in range(9)}
  r|={(9+i,9+j) for i in range(t) for j in range(t) if i+j<=t-2}
  r={localxy(m,n,s,i,j) for i,j in r};R.append(r)
  c=np.array([2*(len(set(q)&r)+(missing[k] if k in r else 0)) for k,q in enumerate(neighbors)],dtype=np.int16)%10
  coef.append(c)
  face.append([faces(m,n,t,s,z) for z in range(2)])
 assert len(set.union(*R))==sum(map(len,R))
 outside=[[q for q in neighbors[k] if q not in cs] for k in core]
 extra=np.array([k not in set.union(*R) for k in core],dtype=np.int16).reshape(h,w)
 # Actual uncharged side strip receiver centers, both physical endpoints.
 middle=[]
 for bot,t,t2 in ((False,a,b),(True,b,a)):
  rr=np.arange(9) if not bot else np.arange(m-1,m-10,-1)
  for j in range(9+t,n-9-t2):
   col=(rr*n+j).tolist();alln=[neighbors[k] for k in col]
   middle.append((col,alln,[(rr*n+j-1).tolist()+col,col+(rr*n+j+1).tolist()]))
 assert len(middle)==2*(n-m)
 return dict(m=m,n=n,h=h,w=w,R=R,core=core,cs=cs,outside=outside,extra=extra,coef=coef,face=face,ts=ts,middle=middle)
def readkey(F,ids):
 a=F[ids];return -1 if np.any(a==3) else int(a[:9]@powers)*K+int(a[9:]@powers)
def parameters(F,g):
 h,w=g['h'],g['w'];core=g['core'];cs=g['cs'];R=g['R'];lo=[];base=[];terms=[];ks=[]
 for i,t in enumerate(g['ts']):
  x,y=[readkey(F,q) for q in g['face'][i]];ks.append((x,y))
  if x<0 or y<0:lo.append(30);base.append(None);terms.append(np.zeros((h,w),dtype=np.int16));continue
  l=30+C[t].get((x,y),6);lo.append(l)
  cc=g['coef'][i].copy();cc0=cc.copy();cc0[core]=0
  assert not np.any((F==3)&(cc0!=0))
  base.append((int(np.minimum(F,2)@cc0)-4*len(R[i])-4*t-E(x)-E(y))%10)
  terms.append(cc[core].reshape(h,w))
 paid=0
 for col,alln,ee in g['middle']:
  if any(np.any(F[q]==3) for q in alln):continue
  A,B=[readkey(F,q) for q in ee];assert A>=0 and B>=0
  z=2*(int(F[col[0]])+sum(int(F[q].sum())-2 for q in alln)-1)+E(A)-E(B)
  assert z>=0;paid+=z
 known=np.array([sum(int(F[k]) for k in q if F[k]!=3) for q in g['outside']],dtype=np.int16).reshape(h,w)
 unknown=np.array([sum(F[k]==3 for k in q) for q in g['outside']],dtype=np.int16).reshape(h,w)
 return lo,base,terms,paid,known,unknown,ks
@lru_cache(maxsize=8)
def profiles(h):
 Q=((np.arange(3**h)[:,None]//3**np.arange(h-1,-1,-1))%3).astype(np.int16)
 V=Q.copy();V[:,1:]+=Q[:,:-1];V[:,:-1]+=Q[:,1:]
 return Q,V
def two_end(F,g,B,par):
 lo,base,terms,paid,known,unknown,ks=par
 h,w=g['h'],g['w'];Q,V=profiles(h);N=len(Q);f=F[g['core']].reshape(h,w)
 allowed=[np.flatnonzero(((f[:,j]==3)|(Q==f[:,j])).all(axis=1)) for j in range(w)]
 LR=[]
 for side in range(2):
  j=0 if side==0 else w-2;X,Y=allowed[j:j+2]
  c=np.zeros((N,N),dtype=np.int16)
  for i in (0,2) if side==0 else (1,3):
   if base[i] is None:c+=lo[i];continue
   assert not np.any(np.delete(terms[i],[j,j+1],axis=1))
   z=base[i]+(Q@terms[i][:,j])[:,None]+(Q@terms[i][:,j+1])[None,:]
   c+=lo[i]+(z-lo[i])%10
  LR.append(c)
 left,right=LR;minl=int(left[np.ix_(allowed[0],allowed[1])].min());minr=int(right[np.ix_(allowed[-2],allowed[-1])].min())
 budget=120+B-paid
 if minl+minr>budget:return False
 # Independent ordinary row-pair min-plus: end charges on first and last
 # pair of columns, not residue states. Unknown outside-core neighbors are
 # relaxed by exact minimum possible excess; all actual constraints retained
 # whenever all neighbors known.
 INF=1000;dp=np.full((N,N),INF,dtype=np.int16);dp[0,allowed[0]]=0
 for j in range(w):
  pp,qq=np.where(dp<INF);nn=allowed[j+1] if j+1<w else np.array([0])
  if len(pp)==0:return False
  z=Q[pp,None,:]+V[qq,None,:]+Q[None,nn,:]+known[:,j]
  ok=(z+2*unknown[:,j]>=2).all(axis=2)
  c=dp[pp,qq,None]+2*(np.maximum(0,z-2)*g['extra'][:,j]).sum(axis=2)
  if j==0:c+=left[qq[:,None],nn]
  if j==w-2:c+=right[qq[:,None],nn]
  lim=budget-(minr if j<w-2 else 0)
  use=ok&(c<=lim);ii,kk=np.where(use)
  dp=np.full((N,N),INF,dtype=np.int16)
  np.minimum.at(dp,(qq[ii],nn[kk]),c[ii,kk])
 return bool(np.any(dp<=budget))
def literal_small(F,g,B,par):
 lo,base,terms,paid,known,unknown,ks=par
 assert all(x is not None for x in base)
 h,w=g['h'],g['w'];f=F[g['core']];u=np.flatnonzero(f==3)
 N=3**len(u);assert N<=531441
 a=np.broadcast_to(f,(N,len(f))).copy().astype(np.int16)
 a[:,u]=(np.arange(N,dtype=np.int64)[:,None]//3**np.arange(len(u)))%3
 a=a.reshape(-1,h,w);s=a.copy();s[:,1:]+=a[:,:-1];s[:,:-1]+=a[:,1:];s[:,:,1:]+=a[:,:,:-1];s[:,:,:-1]+=a[:,:,1:]
 s+=known;ok=(s+2*unknown>=2).all(axis=(1,2))
 other=paid+2*(np.maximum(0,s-2)*g['extra']).sum(axis=(1,2))
 v=[l+(b+(a*t).sum(axis=(1,2))-l)%10 for l,b,t in zip(lo,base,terms)]
 ok&=(other+sum(v)<=120+B)
 rows=[]
 for j in np.flatnonzero(ok):
  tasks=[];z=a[j]
  for i,t in enumerate(g['ts']):
   x,y=ks[i];f=z if i==0 else z[:,::-1] if i==1 else z[::-1,:] if i==2 else z[::-1,::-1]
   p=tuple(int(f[r,t-1-r]) for r in range(t));q=tuple(int(f[r,t-2-r]) for r in range(max(0,t-1)))
   key=min((t,x,y,p,q),(t,y,x,p[::-1],q[::-1]));tasks.append((key,int(v[i][j])))
  rows.append((tuple(tasks),int(other[j]),120+B))
 return rows,N
# Balanced 20x20: all adjacent triples of cheap projected T1 corners,
# and all adjacent cheap pairs at total <=2, are impossible even before
# high pricing; two opposite high is the only remaining branch.
C1=C[1];triples=0;adjacent=0;opps=[]
for a,vs in H[1].items():
 for (b,c),(d,e) in product(vs.items(),H[1].get(rev(a),{}).items()):
  if c+e<=2:adjacent+=1
  for f,q in J[1].get(rev(b),{}).items():
   if c+e+q+C1.get((rev(f),rev(d)),6)<=14:triples+=1
assert triples==adjacent==0
L=[(a,b,c) for (a,b),c in C1.items() if c<=2];g=geometry(20,20,1,1);rows=[];cc=0
for a,b,c in L:
 for x,y,d in L:
  if c+d>2:continue
  k,l=(rev(a),rev(y)),(rev(x),rev(b))
  if k in C1 or l in C1:continue
  keys=((a,b),k,l,(x,y));cc+=1
  F=np.full(400,3,dtype=np.uint8)
  for i,(x0,y0) in enumerate(keys):
   assert put(F,faces(20,20,1,i,0),literal(x0)) and put(F,faces(20,20,1,i,1),literal(y0))
  par=parameters(F,g)
  # Sum of exact physical receiver equations and all 81 core fills,
  # independent of the primary balanced congruence routine.
  q,N=literal_small(F,g,14,par);rows.extend(q)
assert cc==6772 and len(rows)==96
results={'20x20':rows};stats={'20x20':dict(opposite=cc,triples=triples,adjacent=adjacent,core_variants=len(rows),literal_core_checks=cc*81)}
print('INDEPENDENT BALANCED SQUARE20',stats['20x20'],flush=True)
for name,rec in meta.items():
 if name=='20x20':continue
 m,n=map(int,name.split('x'));a,b,B=rec['a'],rec['b'],rec['B']
 raw,count,checks=regenerate(m,n,a,b,B)
 assert raw==bank(name,'raw'),(name,len(raw),rec['raw']['count'])
 print('INDEPENDENT ALL COLLARS',name,len(raw),count,checks,flush=True)
 gg=geometry(m,n,a,b);filt=set();rows=[];controls=0
 for i,F0 in enumerate(sorted(raw)):
  F=np.frombuffer(F0,dtype=np.uint8);par=parameters(F,gg)
  if two_end(F,gg,B,par):
   filt.add(F0)
   q,N=literal_small(F,gg,B,par);assert q;rows.extend(q);controls+=N
  if (i+1)%20000==0:print('INDEPENDENT CORE',name,i+1,len(filt),flush=True)
 assert filt==bank(name,'filtered'),(name,len(filt),rec['filtered']['count'])
 results[name]=rows
 stats[name]=dict(raw=len(raw),selected=count,join_checks=checks,filtered=len(filt),core_variants=len(rows),literal_core_checks=controls)
 print('INDEPENDENT FULL CORE',name,stats[name],flush=True)
primary=json.loads(pin('rectangle-final-conditional-tasks.json','c1c7b959108a6a22e0356208d42261fa36c904168108fd131f345f7830570073').read_bytes())
def rowkey(r):
 return (tuple((tuple([*k[:3],tuple(k[3]),tuple(k[4])]),l) for k,l in r['tasks']),r['other'],r['budget'])
for name,rr in results.items():
 if name not in primary['cases']:assert not rr;continue
 assert Counter(rr)==Counter(rowkey(r) for r in primary['cases'][name]),name
assert sum(len(v) for v in results.values())==116
result=dict(status='PASS',scope='All nine exact finite-domain necessary masks, complete independent core exclusion, 116 remaining local corner rows',stats=stats,independent_edge_calls=edges.cache_info().misses,conditional_rows={k:len(v) for k,v in results.items()})
Path('rectangle-final-nine-independent-collars.json').write_text(json.dumps(result,indent=2))
print('COMPLETE INDEPENDENT FINITE CORE',result,flush=True)
