"""Exact reflection-fold quotient for all three-row open grids.
Full normalized vector equality is the sole all-length stopping certificate.
Matched frozen formulas and literal physical lift controls; unknown stays unknown."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import numpy as np
import hashlib,json,re,time
INF=2**29
oldfile=Path('demand-families-ALL-LENGTH-12-FAMILIES-20261208.md')
assert hashlib.sha256(oldfile.read_bytes()).hexdigest()=='6b51286e7c8001c98a066cbcce692ab3e023709de59f819b433e94eb8676eb09'
old={}
for m,q,s in re.findall(r'^- \((\d+),(\d+)\): ([\d, ]+)$',oldfile.read_text(encoding='utf-8'),re.M):
    if int(m)==3:old[int(q)]=[int(x) for x in s.split(',')]
pars={3:(1,5,11),4:(7,9,26),5:(14,5,18),6:(27,3,13),7:(12,1,5),8:(9,4,23),9:(23,9,58),10:(88,36,259)}
assert set(old)==set(pars)
def old_value(q,n):
    a,t,b=pars[q]
    if n<a:return old[q][n-1]
    k,r=divmod(n-a,t);return old[q][a+r-1]+k*b

def lift(cols,q):
    # Alternate odd-column excess across ALL odd sites, not column parity.
    flip=1;rows=[]
    for s,b in cols:
        d=flip*(s%2)
        if s%2:flip=-flip
        rows.append(((s+d)//2,b,(s-d)//2))
    arr=np.array(rows,dtype=np.int64)
    assert np.min(arr)>=0 and np.max(arr)<=q
    z=arr.copy();z[1:]+=arr[:-1];z[:-1]+=arr[1:];z[:,1:]+=arr[:,:-1];z[:,:-1]+=arr[:,1:]
    return rows,int(z.min()),int(arr.sum())
def valid(cols,q):
    for j,(s,b) in enumerate(cols):
        a=cols[j-1] if j else (0,0)
        c=cols[j+1] if j+1<len(cols) else (0,0)
        if a[0]+s+c[0]+2*b<2*q or a[1]+b+c[1]+s<q:return False
    return True
# Entire finite matched aggregate input universe for two small demands.
controls=0;valid_controls=0
for q in (1,2):
    P=list(product(range(2*q+1),range(q+1)))
    for n in (1,2,3):
        for cols in product(P,repeat=n):
            ok=valid(cols,q)
            rows,r,w=lift(cols,q)
            assert (r>=q)==ok
            assert w==sum(s+b for s,b in cols)
            # Independent brute split of every outer sum (not just alternating).
            all_opts=[[(x,b,s-x) for x in range(max(0,s-q),min(q,s)+1)] for s,b in cols]
            found=False
            for f in product(*all_opts):
                if all(f[j][i]+(f[j-1][i] if j else 0)+(f[j+1][i] if j+1<n else 0)+(f[j][i-1] if i else 0)+(f[j][i+1] if i<2 else 0)>=q for j in range(n) for i in range(3)):
                    found=True;break
            assert found==ok
            controls+=1;valid_controls+=ok
print('literal split exhaustive',controls,'valid',valid_controls,flush=True)

def domain(q):
    a,b=2*q+1,q+1
    P=np.array(list(product(range(a),range(b))),dtype=np.int32)
    K=len(P);mass=P.sum(axis=1)
    ns=np.maximum(0,2*q-(P[:,0]+2*P[:,1])[:,None]-P[:,0][None,:])
    nb=np.maximum(0,q-(P[:,0]+P[:,1])[:,None]-P[:,1][None,:])
    need=ns*b+nb
    assert np.max(need)<K
    return P,mass,need
def init(mass):
    K=len(mass);dp=np.full((K,K),INF,dtype=np.int32);dp[0]=mass
    return dp
def step(dp,q,mass,need):
    K=len(mass);a,b=2*q+1,q+1
    z=dp.T.copy().reshape(K,a,b)
    # Orthant minima: two axes only, all predecessor choices preserved.
    z[:]=np.flip(np.minimum.accumulate(np.flip(z,axis=1),axis=1),axis=1)
    z[:]=np.flip(np.minimum.accumulate(np.flip(z,axis=2),axis=2),axis=2)
    return np.minimum(np.take_along_axis(z.reshape(K,K),need,axis=1)+mass,INF).astype(np.int32)
def alternate(dp,q,P,mass,need):
    K=len(P);a,b=2*q+1,q+1
    z=dp.T.copy().reshape(K,a,b)
    for j in range(b-2,-1,-1):np.minimum(z[:,:,j],z[:,:,j+1],out=z[:,:,j])
    for i in range(a-2,-1,-1):np.minimum(z[:,i,:],z[:,i+1,:],out=z[:,i,:])
    out=np.minimum(z.reshape(K,K)[np.arange(K)[:,None],need]+mass,INF).astype(np.int32)
    for B,C in product(sorted(set([0,K-1,K//2,K//3,2*K//3])),repeat=2):
        s,b0=P[B];ss,bb=P[C]
        ok=(P[:,0]+s+ss+2*b0>=2*q)&(P[:,1]+b0+bb+s>=q)
        assert np.any(ok)
        want=min(INF,int(dp[ok,B].min())+int(mass[C]))
        assert int(out[B,C])==want
    return out
def literal_witness(q,n,P,mass,need):
    K=len(P);dp=init(mass);hist=[dp]
    for _ in range(1,n):dp=step(dp,q,mass,need);hist.append(dp)
    last=step(dp,q,mass,need)[:,0]
    B=int(last.argmin());best=int(last[B]);C=0;cols=[]
    for j in range(n,0,-1):
        cols.append(tuple(map(int,P[B])))
        s,b0=P[B];ss,bb=P[C]
        ok=(P[:,0]+s+ss+2*b0>=2*q)&(P[:,1]+b0+bb+s>=q)
        v=np.where(ok,hist[j-1][:,B],INF)
        A=int(v.argmin());assert int(v[A])<INF
        if j>1:
            assert int(hist[j-2][:,A].min())<=int(v[A])-int(mass[B])
        C,B=B,A
    assert B==0
    cols=cols[::-1];assert valid(cols,q)
    phys,minimum,weight=lift(cols,q)
    assert minimum>=q and weight==best
    return dict(n=n,aggregate=cols,physical=phys,weight=best,minimum=minimum)
def solve(q,limit):
    start_time=time.perf_counter()
    P,mass,need=domain(q);K=len(P);dp=init(mass)
    seen={};vals=[];checks=0
    for n in range(1,limit+1):
        vals.append(int(step(dp,q,mass,need)[:,0].min()))
        if q in old:assert vals[-1]==old_value(q,n),(q,n,vals[-1],old_value(q,n))
        if n>=3:
            assert int(dp.max())<INF
            lo=int(dp.min());h=hashlib.sha256((dp-lo).tobytes()).hexdigest()
            if h in seen:
                j,base=seen[h];prev=init(mass)
                for _ in range(1,j):prev=step(prev,q,mass,need)
                c=lo-base;p=n-j
                assert p>0 and c>0 and np.array_equal(dp,prev+c)
                a1=alternate(prev,q,P,mass,need);a2=alternate(dp,q,P,mass,need)
                assert np.array_equal(a1+c,a2) and np.array_equal(a1,step(prev,q,mass,need)) and np.array_equal(a2,step(dp,q,mass,need))
                checks+=50
                y=[p*vals[k-1]-c*k for k in range(j,j+p)]
                for t in range(1,p+1):
                    if p%t==0 and c*t%p==0 and all(y[k]==y[(k+t)%p] for k in range(p)):break
                b=c*t//p;a=j
                while a>1 and vals[a+t-2]-vals[a-2]==b:a-=1
                seed=vals[:a+t-1];assert len(seed)==a+t-1
                for k,v in enumerate(vals,1):
                    if k<a:w=seed[k-1]
                    else:l,r=divmod(k-a,t);w=seed[a+r-1]+l*b
                    assert w==v
                witness=literal_witness(q,11,P,mass,need)
                wn=11
                k0,r0=divmod(wn-a,t) if wn>=a else (0,0)
                assert witness['weight']==(seed[wn-1] if wn<a else seed[a+r0-1]+k0*b)
                if q in old:
                    assert (a,t,b)==pars[q],(q,a,t,b,pars[q])
                return dict(q=q,status='EXACT',profiles=K,pair_states=K*K,raw_pair_states=(q+1)**6,
                            full=[j,p,c],scalar=[a,t,b],seed=seed,exact_gap=str(F(c,p)-F(5*q,7)),
                            equality_sha=h,checks=checks,witness=witness,elapsed_s=time.perf_counter()-start_time)
            seen[h]=(n,lo)
        nxt=step(dp,q,mass,need)
        if n<=3:
            assert np.array_equal(nxt,alternate(dp,q,P,mass,need));checks+=25
        dp=nxt
    return dict(q=q,status='UNKNOWN',profiles=K,pair_states=K*K,raw_pair_states=(q+1)**6,
                observed=vals,checks=checks,elapsed_s=time.perf_counter()-start_time)
out=dict(status='PASS',literal_controls=controls,literal_valid=valid_controls,rows=[])
for q in (3,4,5,6,7,8,9,10,17,24):
    z=solve(q,160 if q<=10 else 600)
    out['rows'].append(z)
    Path('rectangle-three-row-folded.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
    print('q',q,z['status'],'states',z['pair_states'],'full',z.get('full'),'scalar',z.get('scalar'),'gap',z.get('exact_gap'),'seconds',round(z['elapsed_s'],3),flush=True)
print('PASS; UNKNOWN rows remain unknown; no extrapolated demand period')
