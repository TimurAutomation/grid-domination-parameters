"""Independent square18 verification: complete original corner cases and
backward exact eight-row transfer with fixed physical row and inward ghost."""
from pathlib import Path
import numpy as np,json,struct,zlib,hashlib,subprocess,sys
from collections import defaultdict,Counter
from itertools import product
def pin(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h,(str(p),h);return p
K=19683;rev=lambda k:(k%K)*K+k//K
raw=pin('evidence/rectangle-narrow-pair-proof-20261208/inputs/rectangle-narrow-corner-t0.bin','faf63f9e51cfbe153d9008e675f34a3be9d288d155d80f5c5b54633506604a3b').read_bytes()
C={(a,b):c for a,b,c in struct.iter_unpack('<IIB',raw)}
assert len(C)==225069 and all(C[b,a]==c for (a,b),c in C.items())
P=((np.arange(K)[:,None]//3**np.arange(8,-1,-1))%3).astype(np.int16)
S=P.sum(axis=1)
pot=dict(struct.iter_unpack('<QB',zlib.decompress(pin('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib','bc5e79155f85c5680c408a63389b2a2d8a70df2698691bbc61d33965ef30b677').read_bytes())))
E=lambda k:pot.get(rev(k),0)-pot.get(k,0)
def valid(a,b):
 A,B=P[list(divmod(a,K))];Q,G=P[list(divmod(b,K))]
 return A[-1]==Q[-1] and A[-1]+A[-2]+Q[-2]+B[-1]+G[-1]>=2
def shift(a,b):
 return -324+2*int(S[a%K]+S[b%K]-S[a//K]-S[b//K])-E(a)-E(b)
def high(a,b):return 36+(shift(a,b)-36)%10
# Independent bucket join: choose the two adjacent cheap corners on
# top by their common horizontal seam, then bottom keys.
H=defaultdict(list);V=defaultdict(list)
for (a,b),c in C.items():H[a].append((b,c));V[b].append((a,c))
one={};opp={};adj={};counts=Counter()
for a,aa in H.items():
 for (b,c),(d,x) in product(aa,H.get(rev(a),())):
  if c+x<=2:
   key=rev(b),rev(d);adj[key]=min(adj.get(key,100),c+x);counts['adjacent']+=1
  for e,y in V.get(rev(b),()):
   if c+x+y>14:continue
   key=rev(e),rev(d)
   if c<=3 and c+x+y+C.get(key,100)<=14:counts['allcheap']+=1
   if c+x+y<=8:
    counts['onehigh_pre']+=1
    if valid(*key):
     counts['onehigh_valid']+=1
     if high(*key)+c+x+y<=44:one[key]=min(one.get(key,100),c+x+y)
cheap=[(a,b,c) for (a,b),c in C.items() if c<=2]
for a,b,c in cheap:
 for e,d,y in cheap:
  if c+y>2:continue
  counts['opposite_pre']+=1
  k,l=(rev(a),rev(d)),(rev(e),rev(b))
  if valid(*k) and valid(*l):
   counts['opposite_valid']+=1
   if high(*k)+high(*l)+c+y<=74:opp[k,l]=min(opp.get((k,l),100),c+y)
assert dict(counts)=={'onehigh_pre':7698,'onehigh_valid':1656,'opposite_pre':51144,'opposite_valid':3068,'adjacent':10}
assert (len(one),len(opp),len(adj))==(1616,194,10)
old=json.loads(Path('rectangle-square18-modular.json').read_bytes())
assert one=={(a,b):c for a,b,c in old['one']}
assert opp=={((a,b),(c,d)):e for a,b,c,d,e in old['opposite']}
assert adj=={(a,b):c for a,b,c in old['adjacent']}
print('INDEPENDENT BRANCHES',dict(counts),len(one),len(opp),len(adj),flush=True)
# Independently enumerate all physical residual codes: each digit encodes
# (weight, residual), residual cannot exceed deficit without omitted ghost.
W=np.array([0,0,0,1,1,2],dtype=np.int16);R=np.array([0,1,2,0,1,0],dtype=np.int16);D=np.array([0,3,5],dtype=np.int64)
M=8;CODES=[np.array([0],dtype=np.int64)]
for k in range(1,M+1):
 c=(CODES[-1][:,None]*6+np.arange(6)[None,:]).ravel()
 d=(c[:,None]//6**np.arange(k-1,-1,-1))%6
 w=W[d];r=R[d];s=w.copy();s[:,1:]+=w[:,:-1];s[:,:-1]+=w[:,1:]
 CODES.append(c[(r<=np.maximum(0,2-s)).all(axis=1)])
assert [len(x) for x in CODES]==[1,6,23,95,389,1595,6538,26802,109872]
ops={}
for i in range(M):
 t=M-i
 pre=np.repeat(CODES[i],len(CODES[t]));su=np.tile(CODES[t],len(CODES[i]))
 p=pre%6;head=su//6**(t-1);rest=su%6**(t-1)
 ow=W[head];orr=R[head];pw=W[p] if i else np.zeros_like(p)
 rs=np.searchsorted(CODES[t-1],rest);assert np.array_equal(CODES[t-1][rs],rest)
 for ghost in (range(3) if i==M-1 else (0,)):
  arr=[]
  for c in range(3):
   use=np.flatnonzero(c>=orr).astype(np.int32)
   new=pre*6+D[c]+np.maximum(0,2-c-ow-pw-ghost)
   if i:new=(pre-p+D[pw]+np.maximum(0,R[p]-c))*6+D[c]+np.maximum(0,2-c-ow-pw-ghost)
   ix=np.searchsorted(CODES[i+1],new);assert np.array_equal(CODES[i+1][ix],new)
   dst=ix*len(CODES[t-1])+rs
   arr.append((use,dst[use].astype(np.int32)))
  ops[i,ghost]=(len(pre),arr)
ds=(CODES[M][:,None]//6**np.arange(M-1,-1,-1))%6
term=np.where((R[ds]==0).all(axis=1),0,10000).astype(np.int16)
def reverse(g,q,l):
 for i in range(M-1,-1,-1):
  size,arr=ops[i,q if i==M-1 else 0]
  out=np.full(size,10000,dtype=np.int16)
  for c,(use,dst) in enumerate(arr):
   if i==M-1 and c<l:continue
   out[use]=np.minimum(out[use],g[dst]+c)
  g=out
 return g
def low(q,e,j,right=0):
 return max(0,2-int(q[j]+e[j]+(q[j-1] if j else 0)+(q[j+1] if j+1<len(q) else right)))
def start(a,b,q,e):
 A,B=P[list(divmod(a,K))]
 if A[-1]!=q[-1] or A[-2]<low(q,e,8,int(B[-1])):return None
 z=A[:8]+B[:8]+A[1:]
 z[1:]+=A[:7]
 digits=D[A[:8]]+np.maximum(0,2-z)
 key=int(digits@6**np.arange(7,-1,-1));i=int(np.searchsorted(CODES[8],key))
 assert CODES[8][i]==key
 return i,int(A[:8].sum()+q.sum())
# Reverse physical scanning direction from right inward face to actual
# left exterior. Backward min-plus for free columns j=0..7 provides
# exact continuation value for every residual state after fixed right col.
cases=set(one)|{k for kl in opp for k in kl}
keys={min((a,b),(b,a)) for a,b in cases}
groups=defaultdict(list)
for a,b in keys:groups[b].append(a)
Q={};J={}
for i,(b,aa) in enumerate(sorted(groups.items())):
 q,e=P[list(divmod(b,K))];g=term.copy()
 for j in range(8):g=reverse(g,int(q[j]),low(q,e,j))
 for a in aa:
  z=start(a,b,q,e)
  mass=30000 if z is None or g[z[0]]>=10000 else int(g[z[0]])+z[1]
  c=10*mass+shift(a,b);Q[a,b]=Q[b,a]=c
 if (i+1)%30==0:print('BACKWARD CORNERS',i+1,len(Q),flush=True)
for a,b in {min((a,b),(b,a)) for a,b in adj}:
 q=np.r_[P[a//K],P[b//K][::-1]];e=np.r_[P[a%K],P[b%K][::-1]]
 g=term.copy()
 for j in range(17,-1,-1):g=reverse(g,int(q[j]),low(q,e,j))
 mass=int(g[0]+q.sum()) if g[0]<10000 else 30000
 c=10*mass-648+2*int(S[a%K]+S[b%K]-S[a//K]-S[b//K])-E(a)-E(b)
 J[a,b]=J[b,a]=c
orig=json.loads(Path('rectangle-square18-cond-result.json').read_bytes())
assert Q=={(a,b):c for a,b,c in orig['costs']}
assert J=={(a,b):c for a,b,c in orig['adj_costs']}
gaps=[min(Q[k]+c-44 for k,c in one.items()),min(Q[k]+Q[l]+c-74 for (k,l),c in opp.items()),min(J[k]+c-74 for k,c in adj.items())]
assert gaps==[10,20,20]
print('INDEPENDENT ALL CONDITIONAL MINIMA',len(keys),len(groups),len(J)//2,gaps,flush=True)
prior=json.loads(pin('evidence/rectangle-width18x23-proof-20261208/inputs/rectangle-width18x23-proof.json','dae80f6262c8594d5478c21c2937fa0f21cf1fb9aac436bb4f5bae046d942e9c').read_bytes())
remain=[x for x in prior['remaining'] if x!=[18,18]]
assert len(remain)==131 and len(prior['remaining'])==132
res=dict(status='PASS',scope='Original square18 gamma2=144; all width18 exact.',gamma=144,branch_counts=dict(counts),high_candidates=[len(one),len(opp),len(adj)],conditional_cases=len(keys),conditional_groups=len(groups),adjacent_cases=len(J)//2,strict_gaps=gaps,independent_minima_match=True,old_kernel=132,new_kernel=131,newly_exact=1,newly_reducible=0,remaining=remain,widths=dict(Counter(m for m,n in remain)))
Path('rectangle-square18-proof.json').write_text(json.dumps(res,indent=2))
print('COMPLETE SQUARE18',res['gamma'],res['new_kernel'],res['widths'],flush=True)
