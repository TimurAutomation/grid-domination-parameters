"""Exact local pure-row price variants, same literal DP with relaxed outside-band coverage."""
from pathlib import Path
import runpy,subprocess,tempfile,struct,itertools as I
root=Path(__file__).resolve().parent
a=runpy.run_path(str(root/'reflected-slack.py'))
a['F'].__globals__['a']=a['struct'].unpack('<4224h',a['raw'])
terms=[]
for x,y in I.product(range(-3,4),repeat=2):
 for k,fn,support in [(1,a['star'],a['star_support']),(3,a['sq'],a['square_support'])]:
  if not a['within'](a['center2'](x,y,k),0,0,0,0,r=1):continue
  pp=sorted((x+u,y+v) for u,v in support if (x+y+u+v)%2)
  bp=[(x+u,y+v) for u,v in support if (x+y+u+v)%2==0]
  h=max(abs(q) for p,q in bp)
  if k==3:h=max(h,abs(y+1),abs(y+2))
  ij=[((p+q-1)//2,(p-q-1)//2) for p,q in pp]
  assert all(-3<=i<=2 and -3<=j<=2 for i,j in ij)
  pos=[(j+3,i+3) for i,j in ij]
  val=[]
  for mask in range(1<<len(pp)):
   T={p for i,p in enumerate(pp) if mask>>i&1}
   val.append(fn(lambda u,v:(u,v) in T,x,y))
  terms.append((h,pos,val))
assert len(terms)==24
with tempfile.TemporaryDirectory(prefix='torus-rowprice-') as d:
 exe=Path(d)/'price.exe'
 subprocess.run(['rustc','--edition=2021','-O',str(root/'pure-row-price.rs'),'-o',str(exe)],check=True,timeout=60)
 for h in (2,3,4):
  T=[(pos,val) for t,pos,val in terms if t<=h]
  cover=[sum(1<<(u+2) for u in range(-2,3) if abs(u-v)<=h) for v in range(-2,3)]
  data=bytearray(cover+[len(T)])
  for pos,val in T:
   data.append(len(pos))
   for i,j in pos:data.extend((i,j))
   data.extend(struct.pack('<'+'h'*len(val),*val))
  result=subprocess.run([str(exe)],input=data,capture_output=True,check=True,timeout=90)
  print('HALFHEIGHT',h,'terms',len(T),result.stdout.decode().strip(),flush=True)
