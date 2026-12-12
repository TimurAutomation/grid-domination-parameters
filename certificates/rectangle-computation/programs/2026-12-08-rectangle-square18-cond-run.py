from pathlib import Path
import json,struct,zlib,subprocess
from collections import Counter
K=19683;rev=lambda k:(k%K)*K+k//K
D=dict(struct.iter_unpack('<QB',zlib.decompress(Path('evidence/rectangle-sparse-h9-20261207/inputs/rectangle-h9-sparse-potential.zlib').read_bytes())))
E=lambda k:D.get(rev(k),0)-D.get(k,0)
S=[sum((k//3**i)%3 for i in range(9)) for k in range(K)]
d=json.loads(Path('rectangle-square18-modular.json').read_bytes())
cases={tuple(x[:2]) for x in d['one']}|{tuple(x[:2]) for x in d['opposite']}|{tuple(x[2:4]) for x in d['opposite']}
keys={min((a,b),(b,a)) for a,b in cases}
adj={min((a,b),(b,a)) for a,b,c in d['adjacent']}
Path('rectangle-square18-cond-in.txt').write_text('\n'.join(f'0 {a//K} {b//K} {b%K} {a%K}' for a,b in sorted(keys))+'\n'+'\n'.join(f'1 {a} {b}' for a,b in sorted(adj))+'\n')
exe=str(Path('rectangle-square18-conditional.exe').resolve())
subprocess.run(['rustc','--edition=2021','-O','programs/2026-12-08-rectangle-square18-conditional.rs','-o',exe],check=True)
subprocess.run([exe,'rectangle-square18-cond-in.txt','rectangle-square18-cond-out.txt'],check=True)
Q={};J={}
for l in Path('rectangle-square18-cond-out.txt').read_text().splitlines():
 t=list(map(int,l.split()))
 if t[0]==0:
  _,a,b,e,f,m=t;k=a*K+f;v=b*K+e
  c=10*m-324+2*(S[f]+S[e]-S[a]-S[b])-E(k)-E(v)
  Q[k,v]=Q[v,k]=c
 else:
  _,a,b,m=t
  c=10*m-648+2*(S[a%K]+S[b%K]-S[a//K]-S[b//K])-E(a)-E(b)
  J[a,b]=J[b,a]=c
assert all(Q[a,b]>=30 for a,b in cases)
out1=[z+[Q[tuple(z[:2])]] for z in d['one'] if Q[tuple(z[:2])]+z[-1]<=44]
out2=[z+[Q[tuple(z[:2])],Q[tuple(z[2:4])]] for z in d['opposite'] if Q[tuple(z[:2])]+Q[tuple(z[2:4])]+z[-1]<=74]
out3=[z+[J[tuple(z[:2])]] for z in d['adjacent'] if J[tuple(z[:2])]+z[-1]<=74]
print('ONE',len(out1),out1[:10],'low gap',min(Q[tuple(z[:2])]+z[-1]-44 for z in d['one']))
print('OPPOSITE',len(out2),out2[:10],'low gap',min(Q[tuple(z[:2])]+Q[tuple(z[2:4])]+z[-1]-74 for z in d['opposite']))
print('ADJ',len(out3),out3,'low gap',min(J[tuple(z[:2])]+z[-1]-74 for z in d['adjacent']))
Path('rectangle-square18-cond-result.json').write_text(json.dumps(dict(one=out1,opposite=out2,adjacent=out3,keys=len(keys),adj_keys=len(adj),costs=[[a,b,c] for (a,b),c in sorted(Q.items())],adj_costs=[[a,b,c] for (a,b),c in sorted(J.items())]),indent=2))
