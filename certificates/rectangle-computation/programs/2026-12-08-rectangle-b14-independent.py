"""Independent B14 coupled automata: exact min-plus with packed states,
literal vectorized core receiver tables, independent tagged strip generation.
Resource guard not used as a proof; exact whole frontiers or empty only."""
from pathlib import Path
import numpy as np,struct,zlib,json,hashlib,sys
from collections import defaultdict,Counter
from functools import lru_cache
from heapq import heappush,heappop
def pin(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h,(str(p),h);return p
K=19683;S=K*K;rev=lambda k:(k%K)*K+k//K
D=dict(struct.iter_unpack('<QB',zlib.decompress(pin('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib','bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677').read_bytes())))
E=lambda k:D.get(rev(k),0)-D.get(k,0)
P=((np.arange(K)[:,None]//3**np.arange(8,-1,-1))%3).astype(np.int16)
V=P.copy();V[:,1:]+=P[:,:-1];V[:,:-1]+=P[:,1:]
PP=[tuple(map(int,p)) for p in P];VV=[tuple(map(int,p)) for p in V]
src=pin('programs/2026-12-08-rectangle-width18-proof.py','3cc9c55199a139de045048e5f526973756b0f1ba1069cd999c1d09cf7ed7dcde').read_text(encoding='utf-8')
exec(compile(src[src.index('# Independent exact all tagged edges'):src.index('tight=pin(')],'independent-bitmask-strip','exec'),globals())
@lru_cache(maxsize=256)
def core(h):
 Q=((np.arange(3**h)[:,None]//3**np.arange(h-1,-1,-1))%3).astype(np.int16);V=Q.copy();V[:,1:]+=Q[:,:-1];V[:,:-1]+=Q[:,1:]
 return Q,V,[(int(q[0]),int(q[-1])) for q in Q]
@lru_cache(maxsize=100000)
def first(h,x,y,g,j,cap):
 Q,V,tags=core(h);out=[]
 for q,(gt,gb) in enumerate(tags):
  if gt!=g or gb!=j:continue
  base=Q+V[q];base[:,0]+=x;base[:,-1]+=y
  costs=2*np.maximum(0,base-2).sum(axis=1)
  for v in np.flatnonzero(costs<=cap):out.append((q,int(v),int(costs[v])))
 return tuple(out)
@lru_cache(maxsize=150000)
def nxt(h,p,q,x,y,cap):
 Q,V,tags=core(h);z=Q+Q[p]+V[q];z[:,0]+=x;z[:,-1]+=y
 paid=2*(z-2).sum(axis=1)
 return tuple((int(i),int(paid[i])) for i in np.flatnonzero((z>=2).all(axis=1)&(paid<=cap)))
def pad(A,I,n,cap):
 f={u:0 for u in I}
 for _ in range(n):
  g={}
  for u,c in f.items():
   for v,_,z in A.get(u,()):
    if c+z<=cap:g[v]=min(g.get(v,cap+1),c+z)
  f=g
 return f
def tail(A,F,n,cap):
 R=defaultdict(list)
 for u,ee in A.items():
  for v,g,z in ee:R[v].append((u,g,z))
 return pad(R,F,n,cap)
def solve(m,a,b,r,s):
 lt,lb,c,rt,rb,d,lx,ly=s;cap=14-c-d;h=m-18;shift=b-a;H=3**h
 A,ai,ae=strip(lt,rt,cap-ly);B,bi,be=strip(lb,rb,cap-lx)
 aa=pad(A,ai,shift,cap);bb=tail(B,be,shift,cap);phase=(r-m-shift)%5
 zero=phase==0 and any(u in ae and v in bb and c0+bb[v]<=cap for u,c0 in aa.items() for v in bi)
 tags=core(h)[2];HH=H*H;f={}
 for u,c0 in aa.items():
  x=PP[u%K][-1]
  for v in bi:
   y=PP[v%K][-1]
   for u2,g,px in A.get(u,()):
    for v2,j,py in B.get(v,()):
     left=cap-c0-px-py
     if left<0:continue
     prefix=(u2*S+v2)*HH
     for q,w,z in first(h,x,y,g,j,left):
      key=prefix+q*H+w;cost=c0+px+py+z
      if cost<f.get(key,cap+1):f[key]=cost
 history=[];layers=[];accepted=[];n=1;repeat=None
 while f:
  for t,g in history:
   if t%5==n%5 and len(g)==len(f) and g==f:
    repeat=[t,n];break
  if repeat:break
  history.append((n,f));layers.append(len(f))
  if n%5==phase:
   for key,c0 in f.items():
    u,v=divmod(key//HH,S)
    if u in ae and v in bb and c0+bb[v]<=cap:
     accepted.append(n);break
  g={}
  for key,c0 in f.items():
   uv,pq=divmod(key,HH);u,v=divmod(uv,S);p,q=divmod(pq,H);gt,gb=tags[q];x=PP[u%K][-1];y=PP[v%K][-1]
   for u2,z,px in A.get(u,()):
    if z!=gt:continue
    for v2,j,py in B.get(v,()):
     left=cap-c0-px-py
     if j!=gb or left<0:continue
     prefix=(u2*S+v2)*HH+q*H
     for w,e in nxt(h,p,q,x,y,left):
      key2=prefix+w;cost=c0+px+py+e
      if cost<g.get(key2,cap+1):g[key2]=cost
  f=g;n+=1
  assert sum(layers)+len(f)<12000000,'UNKNOWN_RESOURCE'
 return dict(zero=zero,accepted=accepted,layers=layers,repeat=repeat,cap=cap)
def single(s,m,r):
 a,b,c,x,y,d,p,q=s;cap=14-c-d
 if a<0:a,b,x,y,p,q=b,a,y,x,q,p
 assert b==y==-1
 A,ai,ae=strip(a,x,cap);f={u:0 for u in ai};history=[];accepted=[];layers=[];n=0;repeat=None
 while f:
  for t,g in history:
   if n%5==t%5 and f==g:repeat=[t,n];break
  if repeat:break
  history.append((n,f));layers.append(len(f))
  if n%5==(r-m)%5 and any(u in ae for u in f):accepted.append(n)
  f=pad(A,f.keys(),0,cap) if False else {v:min(c0+e for u,c0 in f.items() for w,_,e in A.get(u,()) if w==v and c0+e<=cap) for v in {w for u,c0 in f.items() for w,_,e in A.get(u,()) if c0+e<=cap}}
  n+=1
 return dict(accepted=accepted,layers=layers,repeat=repeat)
def canon(s,a,b):
 lt,lb,c,rt,rb,d,p,q=s
 opts=[s,(rb,rt,d,lb,lt,c,q,p)]
 if a==b:opts.extend([(lb,lt,c,rb,rt,d,q,p),(rt,rb,d,lt,lb,c,p,q)])
 return min(opts)
if __name__=='__main__':
 data=json.loads(Path('rectangle-b14-survivors.json').read_bytes());allout={}
 for m,a,b,r in [(20,0,2,0),(21,1,2,2),(22,2,2,1)]:
  if len(sys.argv)>1 and m!=int(sys.argv[1]):continue
  orig={tuple(z['s']):z for z in json.loads(Path(f'rectangle-b14-coupled-{m}.json').read_bytes())};cache={};out=[]
  for i,s in enumerate(data[str(m)]):
   s=tuple(s);key=canon(s,a,b)
   if len(sys.argv)>2 and s!=(9633771,-1,6,-1,9633771,6,0,0):continue
   if key not in cache:
    cache[key]=single(key,m,r) if key[0]==key[3]==-1 or key[1]==key[4]==-1 else solve(m,a,b,r,key)
   z=cache[key];primary=orig[s]
   if 'unknown' not in primary:
    assert z['accepted']==primary['accepted'] and z['zero']==primary['zero'],(m,s,z,primary)
   if primary.get('unknown')=='same-strip-wildcard':
    assert z['repeat'] is None and z['accepted']==([10] if m==20 else [16])
   elif primary.get('unknown')=='resource':print('RESOURCE RESOLVED',m,s,z,flush=True)
   else:assert not z['repeat'] or not any(k>=z['repeat'][0] for k in z['accepted'])
   out.append(dict(s=s,**z))
   if (i+1)%1000==0:print('INDEPENDENT B14',m,i+1,len(cache),edges.cache_info().misses,flush=True)
  print('INDEPENDENT SUMMARY',m,len(cache),Counter((tuple(z['accepted']),str(z['repeat'])) for z in out),flush=True)
  Path(f'rectangle-b14-independent-{m}'+('-resource' if len(sys.argv)>2 else '')+'.json').write_text(json.dumps(out,indent=2))
