"""Exact arithmetic replay of asymmetric four-depth partition from existing proofs.
No solver, no new SAT/optimization search. Compare old/new bounds on original domain."""
from fractions import Fraction as F
from itertools import product
from math import ceil
from pathlib import Path
import json,hashlib
prior=Path('evidence/rectangle-backextension-replay-20261207/inputs/rectangle-backextension-replay.json')
assert hashlib.sha256(prior.read_bytes()).hexdigest()=='f07dbd6b0b4898ee93ba132fa01d6b601ca0e7f60c27de2b52133015e008b6e1'
data=json.loads(prior.read_text())
assert data['all_anchors_pass'] and data['all_controls_pass'] and data['mutation_rejected']
coeff={4:(F(7,11),F(25,11)),5:(F(8,11),F(38,11)),6:(F(5,6),F(3)),7:(F(10,11),F(42,11)),9:(F(1),F(4))}
def values(m,n):
 # top,bottom,left,right. Any zero length allowed; paired endpoint reversal cancels.
 for a,b,c,d in product(coeff,repeat=4):
  if a+b>m or c+d>n:continue
  la,ra=coeff[a];lb,rb=coeff[b];lc,rc=coeff[c];ld,rd=coeff[d]
  k=(int(a==9)+int(b==9))*(int(c==9)+int(d==9))
  w=(la+lb)*(n-c-d)+(lc+ld)*(m-a-b)-ra-rb-rc-rd+15*k
  yield w,(a,b,c,d)
def old_w(m,n):
 z=[]
 for a in (4,5,6,7):
  for b in (4,5,6,7):
   if m<2*a+1 or n<2*b+1:continue
   la,ra=coeff[a];lb,rb=coeff[b]
   z.append(2*la*(n-2*b)+2*lb*(m-2*a)-2*ra-2*rb)
 if min(m,n)>=19:z.append(F(2*(m+n)-28))
 return max(z)
def profile(k):
 d=[F(3)]*k; r=[F(1)]*k
 for i in range(1,k):
  f=1/d[i-1];d[i]-=f;r[i]-=f*r[i-1]
 a=[F(0)]*k;a[-1]=r[-1]/d[-1]
 for i in range(k-2,-1,-1):a[i]=(r[i]-a[i+1])/d[i]
 return a
def old_dual(m,n):
 a,b=profile(m),profile(n)
 L=n*sum(a)+m*sum(b)-F(m*n,5)-2*sum(max(0,F(1,5)-x) for x in a)-2*sum(max(0,F(1,5)-x) for x in b)
 return ceil(2*L+F(8,25))
def summary(m,n):
 w,dep=max(values(m,n));ow=old_w(m,n)
 lower=max(ceil((2*m*n+w)/5),old_dual(m,n))
 old=max(ceil((2*m*n+ow)/5),old_dual(m,n))
 upper=(2*m*n+2*m+2*n)//5-int(m%5==n%5==4)
 assert lower>=old and lower<=upper,(m,n,lower,upper)
 return dict(m=m,n=n,old_lower=old,new_lower=lower,upper=upper,gain=lower-old,depths=dep,waste_bound=str(w))
# Original exact witnesses establish consistency at all frozen anchors and extensions.
for r in data['anchors']+data['controls']:
 m,n=r['m'],r['n'];w,dep=max(values(m,n))
 assert ceil((2*m*n+w)/5)<=r['actual']
# Full coefficient and exact rounding controls for every residue, zero lengths inclusive.
for m,n in product(range(18,23),repeat=2):
 w,_=max(values(m,n))
 assert w>=2*(m+n)-28
 X=2*m*n+2*m+2*n
 assert (X//5-int(m%5==n%5==4))-ceil(F(X-28,5))<=5
# A larger asymmetric bound must contain the old symmetric family (a,a,b,b).
for m,n in product(range(11,25),repeat=2):
 w,_=max(values(m,n));assert w>=old_w(m,n)
examples=[summary(m,n) for m in range(11,19) for n in (m,50,100,200,1000)]
slopes=[]
for m in range(11,19):
 old=max(2*coeff[a][0] for a in (4,5,6,7) if 2*a+1<=m)
 new=max(coeff[a][0]+coeff[b][0] for a,b in product(coeff,repeat=2) if a+b<=m)
 slopes.append(dict(width=m,old_boundary_slope=str(old),new_boundary_slope=str(new),gamma_lower_slope=str((2*m+new)/5),gamma_upper_slope=str(F(2*m+2,5))))
res=dict(status='PASS',examples=examples,slopes=slopes,anchor_controls=len(data['anchors'])+len(data['controls']),exact_zero_length_controls=25,symmetric_dominance_controls=196,strict_lower_improvements=sum(r['gain']>0 for r in examples),boundary='Analytic disjoint partition and signed endpoint lemma supplied separately; finite evaluations check arithmetic and existing feasible witnesses only.')
Path('rectangle-asymmetric-bound-replay.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(json.dumps({k:v for k,v in res.items() if k!='examples'}))
print(json.dumps([r for r in examples if r['n'] in (200,1000)]))
