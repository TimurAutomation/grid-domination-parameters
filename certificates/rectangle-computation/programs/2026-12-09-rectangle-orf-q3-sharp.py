"""Exact independent q3 corner extension to sharp cost30.
All computations integer; prior potential pinned; no optimizer.
"""
from pathlib import Path
from itertools import product
from collections import Counter
from functools import lru_cache
import struct,zlib,hashlib,subprocess,json
P=Path('evidence/rectangle-q3-perimeter-20261209/inputs/rectangle-q3-h7-potential.zlib')
assert hashlib.sha256(P.read_bytes()).hexdigest()=='2a87d05544bbe4b9dafed6918d0bac132deb40480d9a0224b43adc87193f1f03'
raw=zlib.decompress(P.read_bytes())
assert hashlib.sha256(raw).hexdigest()=='865606183214e5cb921e44f98eceff4690bcc634850d743548dc89e476ef3241'
Path('q3-pot.raw').write_bytes(raw)
D=dict(struct.iter_unpack('<QB',raw));K=4**7
assert len(D)==274064
subprocess.run(['rustc','--edition=2021','-O','programs/2026-12-09-rectangle-orf-q3-corner-census.rs','-o','q3-corner-census.exe'],check=True,timeout=25)
subprocess.run([str(Path('q3-corner-census.exe').resolve())],check=True,timeout=90)
lines=Path('q3-low-corners.txt').read_text().splitlines()
assert hashlib.sha256(('\n'.join(sorted(lines))+'\n').encode()).hexdigest()=='0c4d6e18185eea4da44f976737b84412b46266a4d04d5ce1345dc99eebbb3b9f'
def code(a):
 v=0
 for x in a:v=4*v+x
 return v
def d(a,b):return D.get(code(a)*K+code(b),0)
@lru_cache(None)
def arm(A,B,g,cap):
 # Complete original feasible next profiles under nonnegative reduced charge cap.
 s=[A[i]+B[i]+(B[i-1] if i else 0)+(B[i+1] if i<6 else g) for i in range(7)]
 lo=[max(0,3-x) for x in s]
 base=B[0]+sum(s[i]+lo[i]-3 for i in range(7))
 E=d(B,A)-d(A,B);lim=1+(cap-E+3)//2-base
 if lim<0:return ()
 out=[]
 def dfs(i,v,r):
  if i==7:
   C=tuple(v);w=base+lim-r
   rp=w-1-d(A,B)+d(B,C);rm=w-1-d(C,B)+d(B,A)
   assert min(rp,rm)>=0
   if rp+rm<=cap:
    assert min(s[i]+C[i] for i in range(7))>=3
    assert w==B[0]+sum(s[i]+C[i]-3 for i in range(7))
    out.append((C,rp+rm))
   return
  for x in range(min(r,3-lo[i])+1):dfs(i+1,v+[lo[i]+x],r-x)
 dfs(0,[],lim)
 return tuple(out)
def core_cost(F,T,L):
 k=len(F);e=0
 for i,j in product(range(k),repeat=2):
  s=F[i][j]+(F[i-1][j] if i else T[j][6])+(F[i+1][j] if i+1<k else 0)+(F[i][j-1] if j else L[i][6])+(F[i][j+1] if j+1<k else 0)
  if i<k-1 and j<k-1 and s<3:return 999
  e+=max(0,s-3)
 return 2*e
def grow(F,T,L,cap):
 k=len(F)
 if k==0:
  for x in range(4):yield ((x,),)
  return
 R=[];C=[]
 # At the old outer row/column except its corner a single new bit
 # completes the actual receiver. At the old corner two bits complete it.
 for j in range(k-1):
  s=F[k-1][j]+(F[k-2][j] if k>=2 else T[j][6])+(F[k-1][j-1] if j else L[k-1][6])+F[k-1][j+1]
  lo=max(0,3-s);hi=min(3,3-s+cap//2)
  if lo>hi:return
  R.append(range(lo,hi+1))
 for i in range(k-1):
  s=F[i][k-1]+(F[i-1][k-1] if i else T[k-1][6])+F[i+1][k-1]+(F[i][k-2] if k>=2 else L[i][6])
  lo=max(0,3-s);hi=min(3,3-s+cap//2)
  if lo>hi:return
  C.append(range(lo,hi+1))
 s=F[-1][-1]+(F[-2][-1] if k>=2 else T[-1][6])+(F[-1][-2] if k>=2 else L[-1][6])
 for r in product(*R):
  for c in product(*C):
   for x,y,z in product(range(4),repeat=3):
    if 3<=s+x+y<=3+cap//2:
     rr=r+(x,z);cc=c+(y,)
     yield tuple(tuple(row)+(cc[i],) for i,row in enumerate(F))+(rr,)
stats=Counter()
def search(F,T,L,A,B,P,Q,cost,base):
 k=len(F);stats[k]+=1
 if k==4:raise AssertionError('actual relaxed strict corner extension exists')
 cap=29-base-cost
 assert cap>=0
 for N in grow(F,T,L,cap):
  TT=T+(B,);LL=L+(Q,)
  ce=core_cost(N,TT,LL)
  if ce>cap:continue
  for C,r in arm(A,B,N[0][-1],cap-ce):
   for R,z in arm(P,Q,N[-1][0],cap-ce-r):
    search(N,TT,LL,B,C,Q,R,cost+r+z,base)
# Full literal verification of all low corner words and their charge.
hist=Counter()
for line in lines:
 _,c,w,s=line.split();c,w=int(c),int(w);assert len(s)==63
 cols=[tuple(map(int,s[j*7:(j+1)*7])) for j in range(8)]
 Q=tuple(map(int,s[56:]));A,B=cols[6:8];P=tuple(a[6] for a in cols[:7])
 F={(i,j):cols[j][i] for i in range(7) for j in range(8)}
 F.update({(7,j):Q[j] for j in range(7)})
 sums=[sum(F.get((i+a,j+b),0) for a,b in ((0,0),(1,0),(-1,0),(0,1),(0,-1))) for i,j in product(range(7),repeat=2)]
 assert min(sums)>=3
 assert w==sum(x-3 for x in sums)+sum(F[i,0]+F[0,i] for i in range(7))
 assert c==2*w-(d(B,A)-d(A,B))-(d(Q,P)-d(P,Q))
 hist[c]+=1
 search((),(),(),A,B,P,Q,0,c)
assert hist=={26:8,27:86,28:416,29:2324}
assert stats=={0:2834,1:402,2:114,3:16}
# Original upper table arithmetic: exact same object and all residue classes.
F={(1,4):8,(2,4):4,(4,1):8,(4,2):4,(4,4):6}
for (a,b),e in F.items():
 X=3*a*b+2*(a+b)
 assert (X+e)%5==0 and (X+4+4)//5==(X+e)//5
out=dict(status='PASS',base_corner_histogram=dict(hist),base_corner_min=26,extension_nodes=dict(stats),depth4_survivors=0,sharp_corner_charge=30,min_side=22,original_lower='ceil((3mn+2(m+n)+4)/5)',exact_classes={f'{a},{b}':e for (a,b),e in F.items()},low_word_sha256='0c4d6e18185eea4da44f976737b84412b46266a4d04d5ce1345dc99eebbb3b9f',literal_corner_controls=len(lines),independent_expert_review=False)
Path('rectangle-orf-q3-sharp.json').write_text(json.dumps(out,indent=2));print(out,flush=True)
