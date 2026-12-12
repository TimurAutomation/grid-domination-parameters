"""Exact span-conditioned geometric waste profiles.
One width computation gives ALL lengths with first/last occupied B rows;
no independent width-by-length enumeration, no solver/timeout.
"""
from pathlib import Path
import hashlib,subprocess,tempfile,json
root=Path(__file__).resolve().parent
src=root/'2026-12-10-torus-cut52-shape.rs'
b=src.read_bytes()
assert hashlib.sha256(b).hexdigest()=='1764379cb77390c6c486bbe411d9fc78e241395b92092b87964bcc83b1246a02'
rust=b.decode().split('fn main(){')[0]+r'''
impl Geo {
 fn profiles_all(&self,out:&mut impl Write) {
  // Seed the first interior row ONLY; last chosen row nonempty at every reported length.
  let mut old=vec![INF;1usize<<self.b(1)];let mut active=vec![];
  for v in 1..old.len(){old[v]=4*self.row(1,v).count_ones()as i16;active.push(v);}
  for j in 1..=self.l-2{
   if j>=2{
    let b=self.b(j);let tailmask=mask(self.len(j-3,j-1));let ym=self.parity_mask(j-2);
    let mut dst=vec![INF;1usize<<self.len(j-3,j)];let mut next=Vec::new();
    let row=&self.profiles[(j+4)as usize];
    for &s in &active{
     let(mid,seen,twice)=self.support(j,s);
     let tail=(s&tailmask)<<b;let base=ym&(mid|twice);
     for(v,&p4)in row.iter().enumerate(){
      let t=tail|v;if t==0{continue;} // 4 consecutive empty rows cannot connect endpoints
      let z=old[s]+4*p4.count_ones()as i16-(base|(ym&seen&p4)).count_ones()as i16;
      if dst[t]==INF{next.push(t);}if z<dst[t]{dst[t]=z;}
     }
    }
    old=dst;active=next;
   }
   let mut best=INF;
   for &s in &active{
    if s&mask(self.b(j))==0{continue;}
    let mut z=old[s];let mut t=s;
    // Finish by 3 zero rows, last receiver row j+1; original box span l=j+2.
    for y in j+1..=j+3{
     z+=self.charge(y,t,0);
     t=(t&mask(self.len(y-3,y-1)))<<self.b(y);
    }
    best=best.min(z);
   }
   writeln!(out,"SPAN {} {} {} {} {}",self.w,j+2,self.p,best,active.len()).unwrap();
  }
 }
}
fn main(){
 let stdout=io::stdout();let mut out=io::BufWriter::new(stdout.lock());
 for w in 3..=12 {for p in 0..2{Geo::new(w,36-w,p).profiles_all(&mut out);out.flush().unwrap();}}
}
'''
with tempfile.TemporaryDirectory(prefix='torus-span-profile-') as tmp:
    path=Path(tmp)/'shape.rs';path.write_text(rust);exe=path.with_suffix('.exe')
    subprocess.run(['rustc','--edition=2021','-O',str(path),'-o',str(exe)],check=True)
    lines=subprocess.check_output([str(exe)],text=True).splitlines()
rows={}
for line in lines:
    _,d,l,p,w,states=line.split();d,l,p,w,states=map(int,(d,l,p,w,states))
    rows[d,l,p]=dict(d=d,l=l,phase=p,waste=w,states=states)
assert len(rows)==sum((36-d-2)*2 for d in range(3,13))
# Independent brute force for small boxes, actual occupied endpoints and no four empty rows.
from itertools import product
D=((2,0),(-2,0),(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1))
checks=0
for d,l,p in product(range(3,7),range(3,8),range(2)):
    I=[(x,y) for x in range(1,d-1) for y in range(1,l-1) if (x+y)%2==p]
    if len(I)>13:continue
    V=[(x,y) for x in range(d) for y in range(l) if (x+y)%2==p]
    best=30000
    for z in range(1<<len(I)):
        B={v for i,v in enumerate(I) if z>>i&1}
        if not B or min(y for x,y in B)!=1 or max(y for x,y in B)!=l-2:continue
        yy={y for x,y in B}
        if any(not (yy&set(range(j,j+4))) for j in range(1,l-5)):continue
        U={v for v in V if v in B or sum((v[0]+x,v[1]+y) in B for x,y in D)>=2}
        best=min(best,4*len(B)-len(U))
    assert best==rows[d,l,p]['waste'],(d,l,p,best,rows[d,l,p])
    checks+=1
out=[]
for a in (7,9):
    n=4*a+12
    # no remote anchor: l>=n-8-(a+1)
    # 1 anchor, w>=2 => E<=2, actual box + one anchor + at most 4 additional rows.
    for mode,s,minimum,cap in [('no_remote',36,n-8-(a+1),4),('one_remote_waste_ge2',27,n-5-2*(a+1),4)]:
        candidates=[r for r in rows.values() if r['l']>=minimum and r['d']+r['l']<=s and r['waste']<=cap]
        out.append(dict(a=a,mode=mode,min_length=minimum,count=len(candidates),survivors=candidates))
print(json.dumps(dict(status='PASS',checks=checks,cases=out),indent=2),flush=True)
Path('torus-span-waste-profile.json').write_text(json.dumps(dict(status='PASS',checks=checks,cases=out,rows=list(rows.values())),indent=2))
