"""Exact check of the periodic (3,3) broadcast construction."""
from collections import Counter
R={(0,15,1),(0,15,3),(0,30,1),(0,30,3),(3,6,2),(3,21,0),(3,36,0),(6,12,1),(6,42,3),(9,3,3),(9,18,0),(9,33,2),(12,9,1),(12,24,0),(12,39,2),(15,0,0),(15,0,2),(15,15,3),(15,30,0),(18,21,0),(18,36,1),(21,12,3),(21,27,1),(21,42,1),(24,3,3),(24,18,3),(24,33,1),(27,9,3),(27,24,2),(30,0,0),(30,0,2),(30,15,2),(30,30,1),(33,6,0),(33,21,2),(33,36,3),(36,12,0),(36,27,2),(36,42,1),(39,3,1),(39,33,3),(42,9,2),(42,24,2),(42,39,0)}
D=((0,1),(1,0),(0,-1),(-1,0))
V={(x,y,i) for x in range(15) for y in range(15) for i in range(4)}
T={z for z in V if ((6*z[0]+3*z[1])%45,(-3*z[0]+6*z[1])%45,z[2]) in R}
def neighbors(z):
    x,y,i=z;dx,dy=D[i]
    return {(x,y,(i-1)%4),(x,y,(i+1)%4),((x+dx)%15,(y+dy)%15,(i+2)%4)}
hist=Counter()
for v in V:
    n1=neighbors(v)
    n2=set().union(*(neighbors(w) for w in n1))-n1-{v}
    assert len(n1)==3 and len(n2)==5
    hist[3*(v in T)+2*len(n1&T)+len(n2&T)]+=1
assert len(R)==44 and len(T)==220 and hist=={3:540,4:340,5:20}
print("220 towers; 900 receivers; reception histogram",dict(hist))
