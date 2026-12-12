"""Exact generalized residual frontier for original 3xn demand10.
Reuse proven state transition and compare all old 150 observed full-pair optima."""
from pathlib import Path
import json,hashlib,subprocess
src=Path('programs/2026-12-08-rectangle-deficit-frontier-generic.rs')
old=Path('evidence/rectangle-demand-open-recurrence-20261208/inputs/rectangle-demand-open-recurrence.json')
assert hashlib.sha256(old.read_bytes()).hexdigest()=='584ffa5b11135e45e524f801f1064dca76ec8002e26f693781c7ada170e8f8e9'
rec=next(x for x in json.loads(old.read_bytes())['records'] if x['width']==3 and x['demand']==10)
assert rec['state']=='UNKNOWN'
subprocess.run(['rustc','--edition=2021','-O',str(src),'-o','deficit-demand10.exe'],check=True)
out=Path('deficit-q10-width3.txt')
subprocess.run([str(Path('deficit-demand10.exe').resolve()),'3','2000','600',str(out)],check=True)
lines=[x.split() for x in out.read_text().splitlines()]
v=[int(x[2]) for x in lines if x[0]=='VALUE']
assert len(v)>=len(rec['observed']) or lines[-1][0]=='EXACT'
end=lines[-1];r=None
if end[0]=='EXACT':
 j,p,c,n=map(int,end[1:]);assert n==j+p==len(v)
 assert v[n-1]==v[j-1]+c
 r=dict(start=j,period=p,increment=c)
def get(n):
 if n<=len(v):return v[n-1]
 assert r
 k,a=divmod(n-r['start'],r['period']);return v[r['start']+a-1]+k*r['increment']
assert all(get(n)==x for n,x in enumerate(rec['observed'],1))
res=dict(status='PASS',width=3,demand=10,states=int(lines[0][3]),max_split=int(lines[0][5]),values=v,recurrence=r,prior_full_pair_checks=len(rec['observed']),certificate_sha256=hashlib.sha256(out.read_bytes()).hexdigest(),boundary='Exact arbitrary lengths only if full normalized frontier equality; diagnostic UNKNOWN otherwise.')
Path('rectangle-demand10-deficit.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(dict(states=res['states'],recurrence=r,prior_full_pair_checks=res['prior_full_pair_checks']),flush=True)
