"""exact necessary corner encodings and candidate upper exploration.
All SAT/UNSAT through pinned common solver; no floating value accepted as lower."""
import sys,json,hashlib
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
sys.path.insert(0,str(Path.cwd()))
from lib.sat_certificate import solve_checked
base=Path('evidence/rectangle-corner-waste-20261207/inputs/rectangle-corner-waste-certificate.json')
assert hashlib.sha256(base.read_bytes()).hexdigest()=='5c18e513bd030d12bb5c3d8ab067fb50b294c5c828949d1f88a9644bd521b32e'
Y=json.loads(base.read_text())['dual_numerators']; h=9
R=[(i,j) for i in range(h) for j in range(h)]
X=R+[(h,j) for j in range(h)]+[(i,h) for i in range(h)]
idx={x:i for i,x in enumerate(X)}
hood=lambda x: [u for u in X if abs(u[0]-x[0])+abs(u[1]-x[1])<=1]
class CNF:
    def __init__(self):self.n=2*len(X);self.rows=[]
    def new(self):self.n+=1;return self.n
    def add(self,*l):self.rows.append(list(l))
    def threshold(self,lits,k):
        # t[j] means at least j inputs true, implication in both directions.
        # Constants represented by None (false) and 0 (true) internally only.
        prev=[0]+[None]*k
        for lit in lits:
            cur=[0]
            for j in range(1,k+1):
                a,b=prev[j],prev[j-1]
                if a is None and b is None:cur.append(None);continue
                t=self.new()
                # t iff a or (b and lit); symbolic constants simplified
                def clause(*xs):
                    if any(x is True for x in xs):return
                    self.add(*(x for x in xs if x is not False))
                def pos(x):return False if x is None else True if x==0 else x
                def neg(x):return True if x is None else False if x==0 else -x
                clause(neg(a),t);clause(neg(b),-lit,t)
                clause(-t,pos(a),pos(b));clause(-t,pos(a),lit)
                cur.append(t)
            prev=cur
        return prev
    def leq(self,lits,k):
        if len(lits)<=k:return
        t=self.threshold(lits,k+1)[k+1]
        assert isinstance(t,int) and t>0
        self.add(-t)
def encoding(cap):
    c=CNF()
    v={x:[2*i+1,2*i+2] for i,x in enumerate(X)}
    for a,b in v.values():c.add(a,-b)
    budget=[]
    dual_budget=355*cap-3316
    for x in R:
        lits=[a for y in hood(x) for a in v[y]]
        t=c.threshold(lits,len(lits))
        c.add(t[2])
        for k in range(3,len(lits)+1):
            budget.append(t[k])
            if Y[x[0]][x[1]]*(k-2)>dual_budget:c.add(-t[k])
    for x in X:
        cc=sum(x in hood(y) for y in R)+(int(x[0]==0)+int(x[1]==0) if x in R else 0)
        slack=355*cc-sum(Y[i][j] for i,j in R if x in hood((i,j)))
        assert slack>=0
        for j,a in enumerate(v[x],1):
            if slack*j>dual_budget:c.add(-a)
        if x in R:
            budget.extend(v[x]*(int(x[0]==0)+int(x[1]==0)))
    c.leq(budget,cap)
    return c,v
results=[]
for cap in (10,11,12,13):
    c,v=encoding(cap)
    out=solve_checked(Path.cwd(),Path('cap'+str(cap)),clauses=c.rows,nvars=c.n,scope=f'Exact 9x9 corner receiver waste <= {cap}; two exterior sides, free one-cell inner boundary',conflicts=100000,timeout=12)
    rec={'cap':cap,'nvars':c.n,'clauses':len(c.rows),'state':out['state'],'solver':out['solver']}
    if out['state']=='ENCODED_SAT_VERIFIED':
        model=set(x for x in out['model'] if x>0)
        f={x:sum(a in model for a in v[x]) for x in X}
        assert all(sum(f[y] for y in hood(x))>=2 for x in R)
        waste=sum(sum(f[y] for y in hood(x))-2+(int(x[0]==0)+int(x[1]==0))*f[x] for x in R)
        assert waste<=cap;rec.update(waste=waste,witness=[[i,j,f[i,j]] for i,j in X])
    results.append(rec)
    print(json.dumps(rec),flush=True)
    if out['state']=='ENCODED_SAT_VERIFIED':break
Path('rectangle-corner-integer-results.json').write_text(json.dumps(results,indent=2),encoding='utf-8')
