"""Width seven exact all-length certificate; finite automaton of forbidden count words."""
from itertools import product
from collections import deque,Counter
from functools import lru_cache
from pathlib import Path
import json
B="""000260 000261 0002620 000270 0002710 001060 001061 001062 0010630 001070 001071 0010720 0011200 0011201 0011202 0011203 0011204 0011205 0011206 0012005 0012006 0012007 002006 002007 0021100 0030025 0030106 010160 010161 0101620 010170 0101710 011021 011022 011023 011024 011025 0110260 0111016 0111021 0130105 0170020 0170101 0171010 0172000 020060 020061 0200620 020070 0200710 02012011 02012012 0202006 021014 0211015 0220105 0260020 0260101 0261010 0262000 0270100 030023 030024 0300250 030030 030031 030103 030104 030105 0301060 0320104 0350101 0360100 040022 0401023 050101 0501022 0501031 0510112 0520030 060020 060100 060101 0601030 061010 0610111 062000 0620110 070020 070100 070101 071010 072000 101050 101051 101052 1010530 101060 101061 1010620 101070 1010710 1011101 1011102 1011103 1011104 1011105 1011106 1012005 1012006 102006 1021100 11021020 111015 1110160 120110 1201110 130023 130030 130103 130104 1301050 150101 160020 160100 160101 161010 162000 170100 2011101 2021100 21021020 2110150 220040 220104 2201050 220110 250101 260100 301030 301031 3011101 3021100 320030 320031 3201040 320110 401022 4010230 401030 401031 4011101 4021100 410120 420030 420110 5002100 5002101 5010220 501030 5010310 5011101 5021100 510111 5101120 5200300 520110 600200 600201 6002020 6002100 6002101 6010300 6011101 6021100 6101110 700200 7002100"""
bad={tuple(map(int,w)) for w in B.split()}
assert Counter(map(len,bad))=={6:83,7:91,8:4}
# independently check the seed bans here with original bitmask predicate.
M=[[x for x in range(128) if x.bit_count()==k] for k in range(8)]
R=lambda x,k:((x<<k)|(x>>(7-k)))&127
@lru_cache(None)
def need(a,b,c,d):
 strong=c|R(c,1)|R(c,6)|b|d;one=two=0
 for w in (a,R(b,1),R(b,6),R(d,1),R(d,6),R(c,2),R(c,5)):
  two|=one&w;one|=w
 req=127&~(strong|two)
 return -1 if req&~one else req
MR=[[[x for x in M[k] if x&q==q] for q in range(128)] for k in range(8)]
for w in sorted(bad):
 S={s for s in product(*(M[k] for k in w[:4])) if (x:=next((x for x in s if x),0))==min(R(x,k) for k in range(7))}
 for k in w[4:]:
  S={s[1:]+(e,) for s in S if (q:=need(*s))>=0 for e in MR[k][q]}
  if not S:break
 assert not S,w
# All last-four count states and every longer proper prefix of a forbidden word.
S=list(product(range(8),repeat=4))+sorted({w[:k] for w in bad for k in range(5,len(w))})
ix={s:i for i,s in enumerate(S)};assert len(S)==len(ix)==4285
G=[[] for s in S]
for u,w in enumerate(S):
 a,b,c,d=w[-4:]
 for e in range(8):
  if a+4*b+8*c+4*d+e<14:continue
  t=w+(e,)
  if any(t[i:] in bad for i in range(len(t)-4)):continue
  v=next(ix[t[i:]] for i in range(len(t)-3) if t[i:] in ix)
  G[u].append((v,e-1))
P=[0]*len(S);Q=deque(range(len(S)));inq=set(Q);steps=0
while Q:
 u=Q.popleft();inq.remove(u)
 for v,c in G[u]:
  if P[v]>P[u]+c:
   P[v]=P[u]+c;steps+=1;assert steps<1000000
   if v not in inq:Q.append(v);inq.add(v)
assert all(c+P[u]-P[v]>=0 for u,L in enumerate(G) for v,c in L)
assert (min(P),max(P))==(-3,0)
bases={
5:[0,2,5,1,4],6:[0,2,5,2,0,4],7:[0,2,4,6,1,3,5],8:[0,2,5,0,3,5,1,4],
9:[1,3,6,2,4,0,0,3,5],10:[1,1,4,6,2,4,0,0,3,5],11:[1,4,0,3,6,2,4,0,0,3,5],
12:[1,0,4,3,0,6,2,4,0,0,3,5],13:[1,4,0,2,5,2,6,2,4,0,0,3,5],
14:[1,0,4,3,6,1,4,6,2,4,0,0,3,5],15:[1,1,4,6,2,4,0,3,6,2,4,0,0,3,5],
16:[1,0,4,3,6,1,4,0,3,6,2,4,0,0,3,5],17:[1,0,4,3,0,6,2,4,0,3,6,2,4,0,0,3,5]}
def valid(w):
 for j in range(len(w)):
  a,b,c,d,e=[1<<w[(j+i)%len(w)] for i in range(-2,3)];q=need(a,b,c,d)
  assert q>=0 and q&e==q
for n,w in bases.items():
 assert len(w)==n;valid(w)
 if n>=9:assert w[-4:]==[0,0,3,5]
for n in range(9,101):
 k=9+(n-9)%9;w=bases[k]+bases[9]*((n-k)//9);assert len(w)==n;valid(w)
print('PASS',len(bad),'forbidden words;',len(S),'automaton states;',sum(map(len,G)),'exact edges; potential',min(P),max(P),'; all-length witnesses',flush=True)
Path('width7-recomputed.json').write_text(json.dumps({'forbidden':sorted(bad),'states':S,'potential':P,'bases':bases},separators=(',',':')),encoding='utf-8')
