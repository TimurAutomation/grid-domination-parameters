"""Exact finite bridge check for an all-radius analytic distance formula.
The proof of reduction to this finite domain is in RESULT.md, not inferred from BFS.
Independent literal retained-point adjacency. No external packages.
"""
from fractions import Fraction
from itertools import product
from collections import Counter
import json
from pathlib import Path
D=((0,1),(1,0),(0,-1),(-1,0))
def cyc(a,b):
    return min((a-b)%4,(b-a)%4)
def distance(x,y,a):
    X,Y=abs(x),abs(y)
    if X==Y==0:return cyc(0,a)
    h=1 if x>0 else 3
    v=0 if y>0 else 2
    if X>Y:return 3*X+Y-2+cyc(0,h)+cyc((h+2)%4,a)
    if Y>X:return 3*Y+X-2+cyc(0,v)+cyc((v+2)%4,a)
    return 4*X-1+min(cyc(0,h)+cyc((v+2)%4,a),cyc(0,v)+cyc((h+2)%4,a))
# literal geometry: retain exactly the four points 3*(x,y)+D[a].
vertices={(3*x+dx,3*y+dy):(x,y,a) for x,y,a in product(range(-4,5),range(-4,5),range(4)) for dx,dy in (D[a],)}
assert len(vertices)==324
edges=[]
for (x,y),u in vertices.items():
    for dx,dy in product((-1,0,1),repeat=2):
        if (dx,dy)==(0,0):continue
        w=(x+dx,y+dy)
        if w in vertices and (x,y)<w: edges.append((u,vertices[w]))
assert edges
def failures(f):
    return [(u,v) for u,v in edges if abs(f(*u)-f(*v))>1]
assert not failures(distance)
assert distance(0,0,0)==0
assert all(distance(*v)>0 for v in vertices.values() if v!=(0,0,0))
# negative: omit equal-case optimal first direction, or wrong major cost
def bad_equal(x,y,a):
    if abs(x)==abs(y)>0:
        h=1 if x>0 else 3;v=0 if y>0 else 2
        return 4*abs(x)-1+cyc(0,h)+cyc((v+2)%4,a)
    return distance(x,y,a)
def bad_major(x,y,a):
    return distance(x,y,a)+(abs(x)-abs(y) if abs(x)>abs(y) else 0)
neg=[len(failures(bad_equal)),len(failures(bad_major))]
assert all(neg)
# Polynomial arithmetic, exact generating function numerator cross-multiplication.
def add(*polys):
    c=Counter()
    for p in polys:
        for i,k in p.items():c[i]+=k
    return {i:k for i,k in c.items() if k}
def mul(*polys):
    out={0:1}
    for p in polys:
        c=Counter()
        for i,a in out.items():
            for j,b in p.items():c[i+j]+=a*b
        out={i:k for i,k in c.items() if k}
    return out
C={0:1,1:2,2:1};A={0:1,3:-1};B={0:1,4:-1}
# origin C, unequal C^2*z*(1+z^4)/(A B), equal 2*(1+z)*C*z^3/B
num=add(mul(C,A,B),mul(C,C,{1:1,5:1}),mul({0:2,1:2},C,{3:1},A))
# shell sequence generating function:
# 1+(3z+5z^2)/(1-z^3)+8z^3(1+z+z^2)/(1-z^3)^2
ref=add(mul(A,A),mul({1:3,2:5},A),{3:8,4:8,5:8})
assert mul(num,A)==mul(ref,B),(num,ref)
# Verify closed ball residues via exact polynomial differences, for ALL k.
# B(3k)=12k^2+4k+1; B(3k+1)=12k^2+12k+4;
# B(3k+2)=12k^2+20k+9. Differences are a_j by coefficient equality.
def sub(p,q):return add(p,{i:-v for i,v in q.items()})
P=[{2:12,1:4,0:1},{2:12,1:12,0:4},{2:12,1:20,0:9}]
def shift_minus1(p):
    from math import comb
    return add(*({j:v*comb(i,j)*(-1)**(i-j) for j in range(i+1)} for i,v in p.items()))
assert sub(P[0],shift_minus1(P[2]))=={1:8}
assert sub(P[1],P[0])=={1:8,0:3}
assert sub(P[2],P[1])=={1:8,0:5}
result={"status":"PASS","finite_box":[-4,4],"vertices":len(vertices),"literal_edges":len(edges),"negative_violations":neg,"numerator":num,"reference_numerator":ref,"ball_residue_polynomial_differences":"EXACT","scope":"Finite symbolic-reduction edge premise plus polynomial identities; universal bridge analytic in RESULT; not Lean or independent formal comparator."}
print(json.dumps(result,sort_keys=True))
