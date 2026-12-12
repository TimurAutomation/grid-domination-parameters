"""A05 final exact closure: independent finite geometry and conditioned minima.
All nine original strict cases excluded, then combine already exact theorems.
No new infinite tail or numerical extrapolation."""
from pathlib import Path
import hashlib,json,subprocess,sys
def pin(p,h):
 p=Path(p);assert hashlib.sha256(p.read_bytes()).hexdigest()==h,(str(p),h);return p
for name,h in [('collars','e398818764587fa67dfc2d02470a184d03af947d85301da3a8a72a35170ba47f'),('minima','d9935095176e9a5af8b9ecf858cfff785438f4deb79d8b0a94e62952904a999e')]:
 p=pin(f'programs/2026-12-08-rectangle-final-nine-independent-{name}.py',h)
 subprocess.run([sys.executable,'-B',str(p)],check=True)
A=json.loads(Path('rectangle-final-nine-independent-collars.json').read_bytes());B=json.loads(Path('rectangle-final-nine-independent-minima.json').read_bytes())
assert A['status']==B['status']=='PASS'
prior=json.loads(pin('evidence/rectangle-b14-proof-20261208/inputs/rectangle-b14-proof.json','90c673d513af4e4bd3b98c4dd1b7f3c5efe2a135a3a8110458096e7811e5b982').read_bytes())
exact=[]
for m,n in prior['remaining']:
 name=f'{m}x{n}';assert name in A['stats']
 if A['conditional_rows'][name]:assert B['gaps'][name]['minimum']>0
 else:assert A['stats'][name]['filtered']==0
 X=2*m*n+2*m+2*n;U=X//5-int(m%5==n%5==4)
 exact.append(dict(m=m,n=n,gamma=U,method='conditional exact mass' if A['conditional_rows'][name] else 'complete physical core exclusion'))
assert len(exact)==9
# Reproduce the primary forward Rust exact minima with the independently
# reconstructed 17 task keys. The frozen original output is not sole evidence.
src=pin('programs/2026-12-08-rectangle-final-conditional.rs','f06cd693fb0e9e7396de2de9b6569aa902077fdcd8ac9d0f9df65c9618e1e7ad')
tasks=json.loads(pin('rectangle-final-conditional-tasks.json','c1c7b959108a6a22e0356208d42261fa36c904168108fd131f345f7830570073').read_bytes())['tasks'];K=19683
for t in (1,2):
 p=Path(f'rectangle-final-native-t{t}.txt');rr=[z for z in tasks if z['key'][0]==t]
 p.write_text('\n'.join(' '.join(map(str,(i,a//K,b//K,b%K,a%K,*p0,*q0))) for i,z in enumerate(rr) for _,a,b,p0,q0 in [z['key']])+'\n')
 exe=str(Path(f'rectangle-final-native-t{t}.exe').resolve())
 subprocess.run(['rustc','--edition=2021','-O','--cfg',f't{t}',str(src),'-o',exe],check=True)
 q=Path(f'rectangle-final-native-t{t}-out.txt');subprocess.run([exe,str(p),str(q)],check=True)
 got=dict(tuple(map(int,l.split())) for l in q.read_text().splitlines());ref={i:z['mass'] for i,z in enumerate(x for x in B['minima'] if x['key'][0]==t)}
 assert got==ref
pin('demand-two-EXACT-DEFICIT-FRONTIER-20261208.md','a68b8009873af9db1daece5d235f5571dd8e0cb428eef951060b6709c425a11d')
pin('demand-two-EXACT-COUPLED-STRICT-20261208.md','ee164bcfaaf14dbf6af0b0e0763f139bde761486ae3e6106358fbbcaa0a0d8c8')
result=dict(status='PASS',scope='Demand-two rectangle theorem proved for every min>=11; all nine final exact U. No residual.',old_kernel=9,new_kernel=0,newly_exact=9,newly_reducible=0,exact=exact,collar_proof=A,conditional_proof=B,forward_backward_all_minima_equal=True,formula={'m11':{'base':'floor(24n/5)+4','subtract_one_n':[14,15,17,19,20,24,25,29]},'m12':{'base':'floor(26n/5)+4','subtract_one_n':[21]},'m13_to17':{'base':'U','subtract_one_n':{'13':[13,15,18,20],'14':[15,17,22],'15':[15,20,21],'16':[16,17,19],'17':[17]}},'m18_plus':'U','U':'floor((2mn+2m+2n)/5)-[m=n=4 mod5]'},expert_acceptance='Separate; not claimed')
Path('rectangle-demand-two-final-closure.json').write_text(json.dumps(result,indent=2))
print('COMPLETE A05 EXACT ALL ORIGINAL SIZES',exact,'remaining',0,flush=True)
