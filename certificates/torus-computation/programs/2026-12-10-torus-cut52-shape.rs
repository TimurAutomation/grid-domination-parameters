// Exact nonempty planar shape DP, all candidate words with waste <=1.
// No solver. Each state retains the last four actual selected-B row masks.
use std::io::{self,Write};
const INF:i16=30000;
fn mask(k:usize)->usize{(1usize<<k)-1}
struct Geo{w:i32,l:i32,p:i32,profiles:Vec<Vec<u32>>,bits:Vec<usize>}
impl Geo{
 fn new(w:i32,l:i32,p:i32)->Self{
  let mut profiles=Vec::new();let mut bits=Vec::new();
  for y in -4..=l+1 {
   let xs:Vec<i32>=if y>0&&y<l-1{(1..w-1).filter(|x|(x+y).rem_euclid(2)==p).collect()}else{vec![]};
   let mut row=vec![0u32;1usize<<xs.len()];
   for i in 0..row.len(){for (j,&x) in xs.iter().enumerate(){if i>>j&1!=0{row[i]|=1u32<<x;}}}
   bits.push(xs.len());profiles.push(row);
  }
  Self{w,l,p,profiles,bits}
 }
 fn b(&self,y:i32)->usize{self.bits[(y+4)as usize]}
 fn len(&self,a:i32,z:i32)->usize{(a..=z).map(|y|self.b(y)).sum()}
 fn row(&self,y:i32,v:usize)->u32{self.profiles[(y+4)as usize][v]}
 fn parts(&self,j:i32,mut s:usize)->[u32;4]{
  let mut q=[0;4];for r in (0..4).rev(){let y=j-4+r as i32;let b=self.b(y);q[r]=self.row(y,s&mask(b));s>>=b;}
  assert_eq!(s,0);q
 }
 fn support(&self,j:i32,s:usize)->(u32,u32,u32){
  let q=self.parts(j,s);let mut seen=0;let mut twice=0;
  for a in [q[0],q[1]<<1,q[1]>>1,q[2]<<2,q[2]>>2,q[3]<<1,q[3]>>1]{twice|=seen&a;seen|=a;}
  (q[2],seen,twice)
 }
 fn parity_mask(&self,y:i32)->u32{
  if y<0||y>=self.l{return 0;}
  (0..self.w).filter(|x|(x+y).rem_euclid(2)==self.p).fold(0,|m,x|m|(1u32<<x))
 }
 fn charge(&self,j:i32,s:usize,v:usize)->i16{
  let (mid,seen,twice)=self.support(j,s);let a=self.row(j,v);
  4*a.count_ones()as i16-(self.parity_mask(j-2)&(mid|twice|(seen&a))).count_ones()as i16
 }
 fn replay(&self,j:i32,t:usize,cap:i16,hist:&[Vec<i16>],word:&mut[usize],out:&mut impl Write,n:&mut usize){
  let b=self.b(j);let v=t&mask(b);word[j as usize]=v;let seed=4*self.row(j,v).count_ones()as i16;
  if v!=0&&t==v&&seed<=cap{
   word[..j as usize].fill(0);
   let mut line=format!("SHAPE {} {} {} ",self.w,self.l,self.p);
   for y in 1..self.l-1{let m=self.row(y,word[y as usize]);for x in 1..self.w-1{if m>>x&1!=0{line.push_str(&format!("{},{};",x,y));}}}
   writeln!(out,"{}",line).unwrap();*n+=1;
  }
  if j==0{return;}
  let tail=t>>b;
  for first in 0..(1usize<<self.b(j-4)){
   let s=(first<<self.len(j-3,j-1))|tail;let old=hist[j as usize][s];
   if old==INF{continue;}let c=self.charge(j,s,v);
   if old+c<=cap{self.replay(j-1,s,cap-c,hist,word,out,n);}
  }
 }
 fn run(&self,out:&mut impl Write)->(i16,usize){
  let mut hist=vec![vec![INF]];let mut active:Vec<usize>=vec![];
  for j in 0..=self.l+1{
   let a=hist.last().unwrap();let b=self.b(j);let vcap=1usize<<b;
   let tailmask=mask(self.len(j-3,j-1));let ym=self.parity_mask(j-2);
   let mut dst=vec![INF;1usize<<self.len(j-3,j)];let mut next=Vec::new();
   for v in 1..vcap{dst[v]=4*self.row(j,v).count_ones()as i16;next.push(v);}
   let row=&self.profiles[(j+4)as usize];
   for &s in &active{
    let (mid,seen,twice)=self.support(j,s);let tail=(s&tailmask)<<b;let base=ym&(mid|twice);
    let av=a[s];assert_ne!(av,INF);
    for (v,&p4) in row.iter().enumerate(){
     let t=tail|v;let h=(base|(ym&seen&p4)).count_ones()as i16;
     let z=av+4*p4.count_ones()as i16-h;
     if dst[t]==INF{next.push(t);}if z<dst[t]{dst[t]=z;}
    }
   }
   hist.push(dst);active=next;
  }
  let end=hist.last().unwrap();let min=active.iter().map(|&s|end[s]).min().unwrap();
  let mut n=0;let mut word=vec![0usize;(self.l+2)as usize];
  for &s in &active{if end[s]<=1{self.replay(self.l+1,s,1,&hist,&mut word,out,&mut n);}}
  writeln!(out,"RESULT {} {} {} {} {}",self.w,self.l,self.p,min,n).unwrap();(min,n)
 }
}
fn main(){
 let stdout=io::stdout();let mut out=io::BufWriter::new(stdout.lock());
 let expected=[(3,0),(3,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(1,20),(1,16),(1,78),(1,78),(0,356),(0,244),(0,638),(0,638),(0,1421),(0,986),(0,1994),(0,1994),(-1,3310),(0,2287)];
 let mut i=0;let mut total=0;
 for w in 3..=13{for p in 0..2{let r=Geo::new(w,26-w,p).run(&mut out);assert_eq!(r,expected[i]);total+=r.1;i+=1;}}
 assert_eq!(total,14060);writeln!(out,"PASS {}",total).unwrap();
}
