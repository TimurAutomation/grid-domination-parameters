"""Independent literal cap32 joint bank/triangle and all-length four-corner equality proof."""
from pathlib import Path
import hashlib,json,numpy as np,struct
from itertools import product
from collections import Counter
from functools import lru_cache
def pin(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h;return p
src=pin('programs/2026-12-08-rectangle-joint-corner-cap32.py','9fc881cfb4519f3dbc8d015a682b6a56b5b88987eba45a7035be6c9f960b6e9b')
code=src.read_text(encoding='utf-8').replace('del bank','bank0=bank.copy();del bank')
exec(compile(code,str(src),'exec'),globals())
assert len(C)==1742 and Counter(C.values())=={30:6,31:174,32:1562}
ref=C.copy()
# Recover actual representative for each simultaneous pair of face keys.
reps={}
for f,c in bank0:
 z=cross(f)
 if np.any(z[:8,:8]<2):continue
 base=2*(int(f[0].sum())+int(f[:,0].sum())+int(np.maximum(0,z-2).sum()))
 if base-8>32 or c+half(f.T)>32:continue
 a=int(f[:,-1]@pw);b=int(f[-1,:]@pw)
 x=(a,tuple(map(int,np.maximum(0,2-z[:8,-1]))))
 y=(b,tuple(map(int,np.maximum(0,2-z[-1,:8]))))
 k=(min(x,y),max(x,y),max(0,2-int(z[-1,-1])))
 if k not in reps or base<reps[k][0]:reps[k]=(base,f)
assert {k:v[0] for k,v in reps.items()}==groups
# Independent actual cross sums, no quotient charge formula in scoring.
ind={};literal_checks=0
for base,f in reps.values():
 z=cross(f);a=int(f[:,-1]@pw);b=int(f[-1,:]@pw)
 x=B8+z[:8,-1][None,:];y=B8+z[-1,:8][None,:]
 xx=np.where((x>=2).all(axis=1),2*(x-2).sum(axis=1)-evec(a),1000000)
 yy=np.where((y>=2).all(axis=1),2*(y-2).sum(axis=1)-evec(b),1000000)
 outer=2*(int(f[0].sum())+int(f[:,0].sum())+int((z[:8,:8]-2).sum()))
 cc=int(z[-1,-1]);jm=np.array([[2*(cc+i+j-2) if cc+i+j>=2 else 1000000 for j in range(3)] for i in range(3)])
 ym=np.array([yy[kk].min() for kk in lastsets])
 for u in np.flatnonzero(outer+xx+(jm+ym[None,:]).min(axis=1)[last]<=32):
  v0=outer+xx[u]+yy+jm[last[u],last]
  for v in np.flatnonzero(v0<=32):
   zz=z.copy();zz[:,-1]+=B[u];zz[-1,:]+=B[v]
   assert zz.min()>=2
   k1=a*K+int(u);k2=b*K+int(v)
   charge=2*(int(f[0].sum())+int(f[:,0].sum())+int((zz-2).sum()))-int(evec(a)[u])-int(evec(b)[v])
   assert charge==v0[v]
   for k in ((k1,k2),(k2,k1)):ind[k]=min(ind.get(k,1000000),charge)
   literal_checks+=1
assert ind==ref
print('INDEPENDENT BANK',len(ind),literal_checks,flush=True)
bank_checks=literal_checks
del reps,groups,bank0,ref,ind
src=pin('programs/2026-12-08-rectangle-triangle-cap32.py','5b490f24907f88173ea4382d9def4e9bfc5f0e85cdb5676fab9ae6f76e0863ab')
exec(compile(src.read_text(encoding='utf-8'),str(src),'exec'),globals())
assert len(C)==1742 and len(banks[4])==22
triangle=result.copy()
@lru_cache(maxsize=4000)
def direct(k,g,cap):
 a,b=divmod(k,K);z=B[a]+v[b];z[-1]+=g
 Z=B+z[None,:];ok=(Z>=2).all(axis=1)
 ww=int(B[b,0])+(Z-2).sum(axis=1)
 out=[]
 for p0 in np.flatnonzero(ok&(ww<=(cap+2-E(k)+4)//2)):
  kk=b*K+int(p0);c0=int(2*(ww[p0]-1)+E(k)-E(kk))
  assert c0>=0
  if c0<=cap:out.append((kk,c0))
 return tuple(out)
front={(a,b,(),()):c for (a,b),c in C.items()}
receiver_checks=0;ind_rows=[]
for k in range(4):
 nfront={}
 for (a,b,p,q),c in front.items():
  for u in product(range(3),repeat=k+1):
   cost=0;valid=True
   for i in range(k):
    up=q[i-1] if i>0 else profiles[a//K][-1]
    left=q[i] if i<k-1 else profiles[b//K][-1]
    e=p[i]+up+left+u[i]+u[i+1]-2
    receiver_checks+=1
    if e<0:valid=False;break
    cost+=2*e
    if cost+c>2:valid=False;break
   if not valid:continue
   for a2,x in direct(a,u[0],2-c-cost):
    for b2,y in direct(b,u[-1],2-c-cost-x):
     v0=c+cost+x+y
     if v0>2:continue
     key=(a2,b2,u,p);nfront[key]=min(nfront.get(key,3),v0)
 front=nfront
 ind_rows.append(dict(states=len(front),costs=dict(Counter(front.values()))))
 assert len(front)==rows[k]['states'] and Counter(front.values())==rows[k]['costs']
assert front=={(r['a'],r['b'],tuple(r['p']),tuple(r['q'])):r['c'] for r in banks[4]}
edge_checks=direct.cache_info().misses
print('INDEPENDENT TRIANGLE',ind_rows,'edge controls',edge_checks,'receiver checks',receiver_checks,flush=True)
src=pin('programs/2026-12-08-rectangle-equality-perimeter.py','218f943cc3980f8428a810c94db46bf200801d54cb2ae47425e56322afbfb93a')
exec(compile(src.read_text(encoding='utf-8'),str(src),'exec'),globals())
perimeter=result.copy()
assert start==3 and period==5
assert [(r['m'],r['n'],r['count']) for r in rows]==[(3,3,64)]
# Independent propagation of full reach sets by vectorized edge filter.
f2=[np.array([x],dtype=np.uint32) for x in ends]
for l in range(9):
 h=hist[l if l<len(hist) else start+(l-start)%period]
 assert all(set(map(int,x))==set(y) for x,y in zip(f2,h))
 f2=[np.unique(e['dst'][np.isin(e['src'],x)]) for x in f2]
# Independent literal four-loop closure on all finite signatures.
ind_cycles=[]
for m,n in product(range(8),repeat=2):
 hh,vv=rel[n][0],rel[m][1]
 ct=sum(int(hh[a,b] and vv[a,c] and vv[b,d] and hh[c,d]) for a,b,c,d in product(range(len(pairs)),repeat=4))
 if ct:ind_cycles.append((m,n,ct))
assert ind_cycles==[(3,3,64)]
# Current exact representative set, reconstructed independently from frozen thresholds.
prior=json.loads(pin('evidence/rectangle-independent-paid-run-20261208/inputs/rectangle-independent-paid-run.json','46226ab6d7b60bcef18c5c72021d44d1e49213e712090e02e231f1631d02a0b6').read_bytes())
nar=json.loads(pin('evidence/rectangle-narrow-period-20261208/inputs/rectangle-narrow-period.json','9b576967e64ceba83e731a96ab9b9b902f91cb9f938f4d91ae91f177ac3a745f').read_bytes())
oldres=json.loads(pin('evidence/rectangle-triangle-corner-proof-20261208/inputs/rectangle-triangle-corner-proof.json','b05fbdd98cfcb9224bb9564833dfdb0528555b825ecfc50a8b240fda0a7f242e').read_bytes())
L={r['m']:r['good_run'] for r in nar['widths']}
def budget(m,n):return 14-2*((2*m*n+2*m+2*n)%5)-10*int(m%5==n%5==4)
def oldlim(m,b):return 18+b+(b+1)*L[m] if m<27 else prior['deletion']['thresholds'][b]
def oldlive(m,n,b):return b>=0 and (m<27 or m<prior['insertion']['thresholds'][b]) and n<oldlim(m,b)
def gain(m,n):return oldres['gain_table'][min(m,26)-18][min(n,26)-18]
def retained(m,n):
 b=budget(m,n)
 if m%5==n%5==4 or not oldlive(m,n,b):return False
 g=gain(m,n);c=b-g
 if c<0:return False
 if m>=27 and m>=8+prior['insertion']['thresholds'][c]:return False
 if n>=26 and g:
  lim=26+c+(c+1)*L[m] if m<27 else 8+prior['deletion']['thresholds'][c]
  if n>=lim:return False
 return True
old=np.zeros((5,5),dtype=np.int64);new=old.copy();removed=[]
for m in range(18,210):
 for n in range(m,max(226,18+14+15*L.get(m,0))):
  if not retained(m,n):continue
  old[m%5,n%5]+=1
  if m>=26 and (m%5==4 or n%5==4):
   assert m%5!=n%5
   removed.append((m,n))
  else:new[m%5,n%5]+=1
assert np.array_equal(old,oldres['counts']) and old.sum()==3913
# independent count by retained residue progression
other=np.zeros_like(new)
for m in range(18,210):
 for r in range(5):
  if m%5==r==4:continue
  b=budget(m,r)
  if b<0 or (m>=27 and m>=prior['insertion']['thresholds'][b]):continue
  lim=oldlim(m,b)
  for n in range(m+(r-m)%5,min(26,lim),5):
   other[m%5,r]+=int(b>=gain(m,n))
  if m>=26 and (m%5==4 or r==4):continue
  g=gain(m,26);c=b-g
  if c<0 or (m>=27 and m>=8+prior['insertion']['thresholds'][c]):continue
  if g:lim=min(lim,26+c+(c+1)*L[m] if m<27 else 8+prior['deletion']['thresholds'][c])
  first=max(26,m);first+=(r-first)%5
  other[m%5,r]+=max(0,(lim-1-first)//5+1)
assert np.array_equal(other,new) and int(new.sum())+len(removed)==3913
result=dict(status='PASS',scope='All m,n>=26 with at least one dimension 4 mod5: exact U, using prior both4 theorem. New one4 strict exclusion.',initial_joint_keys=1742,independent_literal_bank_checks=bank_checks,independent_triangle_rows=ind_rows,independent_edge_controls=edge_checks,independent_receiver_checks=receiver_checks,full_t4_state_equality=True,perimeter=perimeter,independent_cycle_counts=ind_cycles,old_kernel=3913,new_kernel=int(new.sum()),newly_exact=len(removed),newly_reducible=0,counts=new.tolist(),exact_removed=removed,independent_arithmetic_count=True)
Path('rectangle-equality-perimeter-proof.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print({k:v for k,v in result.items() if k not in ('perimeter','exact_removed','counts')},flush=True)
