"""B14 exact paired core language, all lengths and actual shared receivers.
Same-strip unknown handled separately; no acceptance assumed from relaxation.
"""
from pathlib import Path
import json,importlib.util,sys
from itertools import product
from functools import lru_cache
from collections import Counter,defaultdict
p=Path('programs/2026-12-08-rectangle-b12-coupled.py')
spec=importlib.util.spec_from_file_location('paired',p);M=importlib.util.module_from_spec(spec);spec.loader.exec_module(M)
K=M.K;P=M.P
@lru_cache(maxsize=2048)
def strip(l,r,cap):return M.strip(l,r,cap)
@lru_cache(maxsize=256)
def corebank(h):
 C=list(product(range(3),repeat=h));by=defaultdict(list)
 for g in C:by[g[0],g[-1]].append(g)
 return C,by
@lru_cache(maxsize=200000)
def first(h,x,y,g,j,cap):
 C,by=corebank(h);out=set()
 for cur in by[g,j]:
  for prev in C:
   for nxt,z in M.core_next(h,prev,cur,x,y,cap):
    out.add((cur,nxt,z))
 return tuple(out)
def solve(m,a,b,r,s):
 lt,lb,c,rt,rb,d,lx,ly=s;cap=14-c-d;h=m-18;shift=b-a
 if lt==rt==-1 or lb==rb==-1:return dict(unknown='same-strip-wildcard')
 T,TA,ti,te=strip(lt,rt,cap-ly);U,UA,ui,ue=strip(lb,rb,cap-lx)
 ti=M.finite_prefix(TA,ti,shift,cap);ue=M.finite_tail(UA,ue,shift,cap)
 phase=(r-m-shift)%5
 zero=phase==0 and any(u in te and v in ue and c0+ue[v]<=cap for u,c0 in ti.items() for v in ui)
 f={}
 for u,c0 in ti.items():
  x=P[u%K][-1]
  for v in ui:
   y=P[v%K][-1]
   for u2,g,pay in TA.get(u,()):
    for v2,j,qay in UA.get(v,()):
     left=cap-c0-pay-qay
     if left<0:continue
     for cur,nxt,z in first(h,x,y,g,j,left):
      k=u2,v2,cur,nxt;f[k]=min(f.get(k,cap+1),c0+pay+qay+z)
 history={};layers=[];accepted=[];n=1
 while f:
  key=(n%5,frozenset(f.items()))
  if key in history:repeat=[history[key],n];break
  history[key]=n;layers.append(len(f))
  if n%5==phase and any(u in te and v in ue and c0+ue[v]<=cap for (u,v,p,g),c0 in f.items()):accepted.append(n)
  nxt={}
  for (u,v,p,g),c0 in f.items():
   x=P[u%K][-1];y=P[v%K][-1]
   for u2,gt,pay in TA.get(u,()):
    if gt!=g[0]:continue
    for v2,gb,qay in UA.get(v,()):
     left=cap-c0-pay-qay
     if gb!=g[-1] or left<0:continue
     for w,z in M.core_next(h,p,g,x,y,left):
      key=u2,v2,g,w
      nxt[key]=min(nxt.get(key,cap+1),c0+pay+qay+z)
  f=nxt;n+=1
  if len(f)>500000 or sum(layers)>2000000:return dict(unknown='resource',layers=layers,cap=cap)
 return dict(zero=zero,accepted=accepted,layers=layers,repeat=repeat if f else None,cap=cap,graph=[len(T),len(U)])
cfg={20:(0,2,0),21:(1,2,2),22:(2,2,1)}
src=json.loads(Path('rectangle-b14-survivors.json').read_bytes());out={}
for m,(a,b,r) in cfg.items():
 if len(sys.argv)>1 and m!=int(sys.argv[1]):continue
 cache={};rows=[]
 for i,s in enumerate(src[str(m)]):
  lt,lb,c,rt,rb,d,lx,ly=s
  key=min(tuple(s),(rb,rt,d,lb,lt,c,ly,lx))
  if a==b:key=min(key,(lb,lt,c,rb,rt,d,ly,lx),(rt,rb,d,lt,lb,c,lx,ly))
  if key not in cache:cache[key]=solve(m,a,b,r,key)
  z=cache[key];rows.append(dict(s=s,**z))
  if z.get('accepted') or z.get('unknown') or i%1000==0:print('B14',m,i,s,z,flush=True)
 out[m]=rows
 print('SUMMARY',m,'canonical',len(cache),Counter('UNKNOWN:'+z['unknown'] if 'unknown'in z else (z['zero'],tuple(z['accepted']),str(z['repeat'])) for z in rows),flush=True)
 Path(f'rectangle-b14-coupled-{m}.json').write_text(json.dumps(rows,indent=2))
