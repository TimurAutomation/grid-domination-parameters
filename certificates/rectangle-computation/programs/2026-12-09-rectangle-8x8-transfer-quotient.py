"""8x8 full lattice via block recurrence, avoid 64x64 Smith transform."""
from pathlib import Path
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_decomp
from fractions import Fraction as F
import hashlib,json
p=Path('evidence/rectangle-symmetric-face-20261209/inputs/rectangle-symmetric-face.json')
r=next(r for r in json.loads(p.read_bytes())['rows'] if r['m']==8)
m=n=8;N=64;B=Matrix([[int(abs(i-j)<=1) for j in range(m)] for i in range(m)])
P=[Matrix.zeros(m),Matrix.eye(m)]
for j in range(n):P.append(-B*P[-1]-P[-2])
# f_{n+1}=P[n+1] f_1 + sum P[n+1-j] r_j.
H=P[n+1];S,U,V=smith_normal_decomp(H,domain=ZZ);assert U*H*V==S and abs(U.det())==abs(V.det())==1
idx=[i for i in range(m) if abs(S[i,i])>1];mods=[abs(int(S[i,i])) for i in idx]
assert mods==[3,3,51,8721]
E=Matrix.hstack(*(P[n+1-j] for j in range(1,n+1)))
# Row-major physical order, not column-major recurrence.
R=U*E;R=Matrix([[int(R[i,j*m+k]) for k in range(m) for j in range(n)] for i in idx])
A=Matrix([[int(abs(i//n-j//n)+abs(i%n-j%n)<=1) for j in range(N)] for i in range(N)])
assert all(int((R*A)[i,j])%h==0 for i,h in enumerate(mods) for j in range(N))
base=[sum(map(int,R.row(i)))%h for i,h in enumerate(mods)]
assert all(27*x%h==0 for x,h in zip(base,mods))
weights=[int(27*F(x)) for x in r['dual']];assert min(weights)>0 and sum(weights)==400
assert all(x==1 for x in A*Matrix(list(map(F,r['dual']))))
gens={}
for j,w in enumerate(weights):
 sig=tuple(-int(R[i,j])%h for i,h in enumerate(mods))
 if sig not in gens or w<gens[sig][0]:gens[sig]=(w,j)
lines=[' '.join(map(str,mods)),' '.join(map(str,base)),str(len(gens))]
for s,(w,j) in sorted(gens.items()):lines.append(' '.join(map(str,(*s,w,j))))
Path('rectangle-8x8-transfer-quotient.txt').write_text('\n'.join(lines)+'\n',encoding='ascii')
out=dict(status='PASS',mods=mods,base=base,rows=[[int(v) for v in row] for row in R.tolist()],weights=weights,generators=[[list(k),w,j] for k,(w,j) in sorted(gens.items())],group_size=__import__('math').prod(mods),ray=r['ray'],rho=r['rho'])
Path('rectangle-8x8-transfer-quotient.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
print('PASS group',out['group_size'],'generators',len(gens),'base',base,flush=True)
