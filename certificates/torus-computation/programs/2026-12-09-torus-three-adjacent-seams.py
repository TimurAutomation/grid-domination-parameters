"""Independent literal replay of three adjacent half-length common-seam theorem.
All-parameter result follows from analytic row formulas, not tested range.
"""
from pathlib import Path
from itertools import product
import json

def short(a):
    h=(a-1)//2;B={(-j)%a for j in range(h)};out=[0]*(2*a)
    for u in range(a):
        for j in range(a):
            if (j not in B)==(u%2==0):
                x=(u+2*j-2)%(2*a);y=(u-2*j+2)%(2*a)
                assert not(out[y]>>x&1)
                out[y]|=1<<x
    return out

def long(a):
    h=(a-1)//2;L=a+2;out=[0]*(2*L)
    for y in range(2*L):
        b,r=divmod(y,L)
        J=range(r,2*h+1,2) if r%2==0 else range(1,r,2)
        for j in J:
            x=(2*(j+b)-y)%(2*a)
            assert not(out[y]>>x&1)
            out[y]|=1<<x
    return out

def transpose(rows,w):
    return [sum(((r>>x)&1)<<y for y,r in enumerate(rows)) for x in range(w)]

def rot(x,k,m):
    k%=m
    return ((x<<k)|(x>>(m-k)))&((1<<m)-1)

def align(a,kind):
    m=2*a
    if kind==0:
        t=transpose(long(a-2),2*(a-2))
        # reverse the y direction, start with original row0; shift x by -1.
        assert t[0]==1
        assert t[-1]==sum(1<<(3+4*j) for j in range((a-1)//2))
        r=[rot(t[-j%len(t)],-1,m) for j in range(len(t))]
    else:
        t=short(a) if kind==1 else long(a)
        i=2*a-3 if kind==1 else 2*a+1
        r=t[i:]+t[:i]
    assert r[:2]==[1<<(m-1),sum(1<<(2+4*j) for j in range((a-1)//2))]
    assert len(r)==2*(a-2+2*kind)
    assert sum(x.bit_count() for x in r)==(a*(a-2+2*kind)+1)//2
    return r

def literal(a,rows):
    m=2*a;n=len(rows);mask=(1<<m)-1
    # Use original weighted (3,2) signal, not only parity cover.
    for y in range(n):
        S=rows[y]
        for x in range(m):
            if S>>x&1:assert (x+y)%2==1
        near=[S,rot(S,1,m),rot(S,-1,m),rows[(y-1)%n],rows[(y+1)%n]]
        far=[rot(S,2,m),rot(S,-2,m),rows[(y-2)%n],rows[(y+2)%n],
             rot(rows[(y-1)%n],1,m),rot(rows[(y-1)%n],-1,m),
             rot(rows[(y+1)%n],1,m),rot(rows[(y+1)%n],-1,m)]
        strong=0
        for z in near:strong|=z
        one=two=0
        for z in far:two|=one&z;one|=z
        assert strong|two==mask
        # Independently check the ordinary opposite-color neighbor condition.
        even=sum(1<<x for x in range(m) if (x+y)%2==0)
        assert (near[1]|near[2]|near[3]|near[4])&even==even

def explicit_metric(a,rows):
    m=2*a;n=len(rows);T=[(x,y)for y,r in enumerate(rows)for x in range(m)if r>>x&1]
    for x,y in product(range(m),range(n)):
        d=[min((x-u)%m,(u-x)%m)+min((y-v)%n,(v-y)%n)for u,v in T]
        assert min(d)<=1 or sum(z==2 for z in d)>=2

def make(a,b,k,blocks):
    assert (b-k*(a-2))%2==0
    z=(b-k*(a-2))//2;assert 0<=z<=2*k
    t=z//2;s=z%2
    ids=[2]*t+[1]*s+[0]*(k-t-s)
    # Deliberately reverse order to check that no particular order is needed.
    r=[x for i in reversed(ids) for x in blocks[i]]
    assert len(r)==2*b and 2*sum(x.bit_count()for x in r)==a*b+k
    return r

controls=0;metric=0;arithmetic=0;bands=[]
for a in range(5,102,2):
    B=[align(a,i)for i in range(3)]
    for r in B:
        literal(a,r);controls+=1
        if a<=13:explicit_metric(a,r);metric+=1
    for k in (2,3,4,5,7):
        for b in range(k*(a-2),k*(a+2)+1,2):
            r=make(a,b,k,B);literal(a,r);controls+=1
            if a<=9 and k in (2,3):explicit_metric(a,r);metric+=1
            if k in (2,3) and (k==2 or a>=11):
                bands.append([a,b,(a*b+k)//2])
    h=(a-1)//2
    for b in range(h*(a-2),h*(a-2)+10*a+1):
        k=(b+a+1)//(a+2)
        if (k-b)%2:k+=1
        assert k*(a-2)<=b<=k*(a+2)
        # Exact monochromatic lower = ceil(ab/2+b/(2(a+2))).
        num=a*b*(a+2)+b;den=2*(a+2)
        assert (a*b+k)//2==(num+den-1)//den
        arithmetic+=1
    # Finite exceptions before threshold are governed by the explicit interval criterion.
    for b in range(3,h*(a-2)):
        ks=[k for k in range(1,b//(a-2)+1) if (k-b)%2==0 and k*(a-2)<=b<=k*(a+2)]
        if ks:
            k0=(b+a+1)//(a+2)
            if (k0-b)%2:k0+=1
            assert k0==min(ks)
        arithmetic+=1
assert all(2*a>=10 for a,b,v in bands)
out=dict(status='PASS',scope='Analytic common seam for a odd>=5, exact monochromatic domain when k(a-2)<=b; unrestricted bands k2 and k3 (a>=11), general mixed second affine remains OPEN',literal_controls=controls,independent_metric_controls=metric,arithmetic_controls=arithmetic,unrestricted_band_examples=bands)
Path('torus-three-adjacent-seams.json').write_text(json.dumps(out,indent=2))
print('PASS',controls,'literal',metric,'metric',arithmetic,'arithmetic',len(bands),'exact band controls',flush=True)
