"""Solver-free independent original-geometry proof replay for width7."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
D=json.loads(Path(__file__).with_name('torus7-exact.json').read_text(encoding='utf-8'))
B={tuple(w) for w in D['forbidden']};assert len(B)==178 and Counter(map(len,B))=={6:83,7:91,8:4}
# Literal clipped receiver signal lanes, computed by cyclic physical row distance.
M=[[m for m in range(128) if m.bit_count()==k] for k in range(8)]
L={d:[sum(sum(max(0,min(2,3-d-min((y-x)%7,(x-y)%7))) for x in range(7) if m>>x&1)<<(5*y) for y in range(7)) for m in range(128)] for d in (0,1,2)}
# All initial states, no symmetry reduction; exact open-window mask propagation.
tested=0
for w in sorted(B):
 S=set(product(*(M[k] for k in w[:4])))
 for k in w[4:]:
  T=set()
  for a,b,c,d in S:
   h=L[2][a]+L[1][b]+L[0][c]+L[1][d]
   vals=[(h>>(5*y))&31 for y in range(7)]
   if 0 in vals:continue
   req=sum(1<<y for y,s in enumerate(vals) if s==1)
   for e in M[k]:
    if e&req==req:T.add((b,c,d,e))
   tested+=1
  S=T
  if not S:break
 assert not S,w
# Independent automaton state set, all transitions by explicit suffix dictionary.
S=list(map(tuple,D['states']));P=D['potential'];ix={s:i for i,s in enumerate(S)}
expected=set(product(range(8),repeat=4))|{w[:i] for w in B for i in range(5,len(w))}
assert len(S)==len(ix)==len(P)==4285 and set(S)==expected
assert all(type(x)==int for x in P)
edges=0
for u,s in enumerate(S):
 for x in range(8):
  t=s+(x,);a,b,c,d,e=t[-5:]
  if a+4*b+8*c+4*d+e<14:continue
  suffixes=[t[-k:] for k in range(5,len(t)+1)]
  if any(z in B for z in suffixes):continue
  v=ix[max((z for z in [t[-4:]]+suffixes if z in ix),key=len)]
  assert x-1+P[u]-P[v]>=0
  edges+=1
W={int(n):w for n,w in D['bases'].items()};assert set(W)==set(range(5,18))
def good(w):
 n=len(w)
 for y in range(n):
  for x in range(7):
   v=sum(max(0,min(2,3-abs(j)-min((x-w[(y+j)%n])%7,(w[(y+j)%n]-x)%7))) for j in range(-2,3))
   assert v>=2
for n,w in W.items():
 assert len(w)==n and all(0<=x<7 for x in w);good(w)
 if n>=9:assert w[-4:]==[0,0,3,5]
 # every transition checked with the exact common preceding state, including seams
 if n>=9:
  st=[0,0,3,5]
  for e in w:
   z=st+[e]
   assert all(sum(max(0,min(2,3-abs(j-2)-min((x-a)%7,(a-x)%7))) for j,a in enumerate(z))>=2 for x in range(7))
   st=z[1:]
  assert st==[0,0,3,5]
for n in range(9,101):
 k=9+(n-9)%9;w=W[k]+W[9]*((n-k)//9);assert len(w)==n;good(w)
assert min(P)==-3 and max(P)==0
print('PASS independent all',len(B),'forbidden words;',tested,'literal mask states;',edges,'exact count transitions; 13 base cycles and 92 pumped covers',flush=True)
