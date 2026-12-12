"""Independent literal cap33 joint bank/triangle and all-length four-corner equality proof."""
from pathlib import Path
import hashlib,json,numpy as np,struct
from itertools import product
from collections import Counter
from functools import lru_cache
def pin(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h;return p
src=pin('programs/2026-12-08-rectangle-joint-corner-cap33.py','aabe019aaf8850abd0dac33eeb4409a4dcc7d6cd52586772eedb33e01d36d635')
code=src.read_text(encoding='utf-8').replace('del bank','bank0=bank.copy();del bank')
exec(compile(code,str(src),'exec'),globals())
assert len(C)==10936 and Counter(C.values())=={30:6,31:174,32:1562,33:9194}
ref=C.copy()
# Recover actual representative for each simultaneous pair of face keys.
reps={}
for f,c in bank0:
 z=cross(f)
 if np.any(z[:8,:8]<2):continue
 base=2*(int(f[0].sum())+int(f[:,0].sum())+int(np.maximum(0,z-2).sum()))
 if base-8>33 or c+half(f.T)>33:continue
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
 for u in np.flatnonzero(outer+xx+(jm+ym[None,:]).min(axis=1)[last]<=33):
  v0=outer+xx[u]+yy+jm[last[u],last]
  for v in np.flatnonzero(v0<=33):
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
src=pin('programs/2026-12-08-rectangle-triangle-cap33.py','b11d8e8b330a71a2ac30cc50ad5d8b64e73682713eebc24fde3fa33f62892a2f')
exec(compile(src.read_text(encoding='utf-8'),str(src),'exec'),globals())
assert len(C)==10936 and len(banks[4])==140
triangle=result.copy()

# Independent sparse mask enumeration borrowed from peer QAS: every eligible
# successor is in the intersection of nine digit lower masks and a sum mask.
def mask(x):return int.from_bytes(np.packbits(x,bitorder='little').tobytes(),'little')
digit_masks=[[mask(B[:,i]>=k) for k in range(3)] for i in range(9)]
tot=B.sum(axis=1);sum_masks=[mask(tot<=k) for k in range(19)]
@lru_cache(maxsize=12000)
def direct(k,g,cap):
 a,b=divmod(k,K);z=B[a]+v[b];z[-1]+=g
 lo=np.maximum(0,2-z)
 base=int(B[b,0]+np.maximum(0,z-2).sum())
 wmax=(cap+2-E(k)+4)//2
 t=wmax-base+int(lo.sum())
 if wmax<base:return ()
 mm=sum_masks[min(t,18)]
 for i in range(9):mm&=digit_masks[i][int(lo[i])]
 out=[]
 while mm:
  bit=mm&-mm;mm^=bit;p0=bit.bit_length()-1
  zz=z+B[p0];assert zz.min()>=2
  kk=b*K+p0;c0=2*(int(B[b,0]+(zz-2).sum())-1)+E(k)-E(kk)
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
    if cost+c>3:valid=False;break
   if not valid:continue
   for a2,x in direct(a,u[0],3-c-cost):
    for b2,y in direct(b,u[-1],3-c-cost-x):
     v0=c+cost+x+y
     if v0>3:continue
     key=(a2,b2,u,p);nfront[key]=min(nfront.get(key,4),v0)
 front=nfront
 ind_rows.append(dict(states=len(front),costs=dict(Counter(front.values()))))
 assert len(front)==rows[k]['states'] and Counter(front.values())==rows[k]['costs']
assert front=={(r['a'],r['b'],tuple(r['p']),tuple(r['q'])):r['c'] for r in banks[4]}
edge_checks=direct.cache_info().misses
print('INDEPENDENT MASK TRIANGLE',ind_rows,'edge controls',edge_checks,'receiver checks',receiver_checks,flush=True)
# The prior exact cap32 frontier must be a literal subset, not just counts.
prev=json.loads(pin('evidence/rectangle-equality-perimeter-proof-20261208/inputs/rectangle-triangle-cap32.json','e0072d654a7aac6c6f978543c3317ba2597e70abeb6238c7514abbc22d218026').read_bytes())
assert json.loads(json.dumps([r for r in banks[4] if r['c']==2]))==prev['banks']['4']
src=pin('programs/2026-12-08-rectangle-perimeter-budget2.py','18d594dd38da0542af8c678501753b28fff87fbc02b3ce7f3ebee8b614f0d5b1')
exec(compile(src.read_text(encoding='utf-8'),str(src),'exec'),globals())
perimeter=result.copy()
assert closed==[(0,1),(2,3)] and L==[[4,4,8]]
# Independently verify four-corner min-plus formula by an explicit pair of
# independent middle-corner choices at every opposite corner pair.
for rec in rows:
 m,n=rec['m'],rec['n'];A=H[(n-26)%5];B0=V[(m-26)%5]
 U=np.min(A[:,:,None]+q[None,:,None]+B0[None,:,:],axis=1)
 V0=np.min(B0[:,:,None]+q[None,:,None]+A[None,:,:],axis=1)
 assert int((U+V0+q[:,None]+q[None,:]).min())==rec['lower']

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
  if m>=26 and (m%5==4 or n%5==4 or tuple(sorted((m%5,n%5))) in closed):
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
  if m>=26 and (m%5==4 or r==4 or tuple(sorted((m%5,r))) in closed):continue
  g=gain(m,26);c=b-g
  if c<0 or (m>=27 and m>=8+prior['insertion']['thresholds'][c]):continue
  if g:lim=min(lim,26+c+(c+1)*L[m] if m<27 else 8+prior['deletion']['thresholds'][c])
  first=max(26,m);first+=(r-first)%5
  other[m%5,r]+=max(0,(lim-1-first)//5+1)
assert np.array_equal(other,new) and int(new.sum())+len(removed)==3913

oldB0=json.loads(pin('evidence/rectangle-equality-perimeter-proof-20261208/inputs/rectangle-equality-perimeter-proof.json','7dd9f77f1fa3a13074ffaf8eb057353fec87218de1a13e68986c5b20c6a5c7dc').read_bytes())
oldset=set(map(tuple,oldB0['exact_removed']));newset=set(removed)
assert oldset<=newset
newly=newset-oldset
assert len(newly)+int(new.sum())==oldB0['new_kernel']
result=dict(status='PASS',scope='All m,n>=26, unordered residues (0,1),(2,3) exact U. Existing one4 and earlier exact domains retained.',initial_joint_keys=10936,independent_literal_bank_checks=bank_checks,independent_triangle_rows=ind_rows,independent_edge_controls=edge_checks,independent_receiver_checks=receiver_checks,full_t4_state_equality=True,perimeter=perimeter,old_kernel=oldB0['new_kernel'],new_kernel=int(new.sum()),newly_exact=len(newly),newly_reducible=0,counts=new.tolist(),exact_removed=sorted(newly),independent_arithmetic_count=True)
Path('rectangle-perimeter-budget2-proof.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print({k:v for k,v in result.items() if k not in ('perimeter','exact_removed','counts')},flush=True)
