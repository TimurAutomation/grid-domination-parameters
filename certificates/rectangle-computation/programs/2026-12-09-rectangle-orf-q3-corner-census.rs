// Independent exhaustive q=3 seven-by-seven corner census, target C<30.
// Exact rational dual budget; no solver; all 4^7 first columns and all
// rowwise feasible completions within budget 85*17-924.
use std::collections::{BTreeMap,HashMap};
use std::io::{BufWriter,Write};
type P=[i32;7];
const K:u64=16384;
const Y:[[i32;7];7]=[[189,118,111,105,110,170,85],[118,7,91,99,40,51,85],[111,91,57,90,125,79,85],[105,96,96,54,91,85,85],[113,37,122,94,70,85,85],[170,57,76,85,85,85,85],[85,85,85,85,85,85,85]];
const CAP:i32=85*17-924;
fn code(a:P)->u64{a.iter().fold(0,|v,&x|v*4+x as u64)}
struct Scan{d:HashMap<u64,i32>,rc:[[i32;8];8],cols:[P;8],g:P,nodes:[u64;8],leaves:[u64;18],hist:BTreeMap<i32,u64>,out:BufWriter<std::fs::File>,best:i32}
impl Scan{
fn d(&self,a:P,b:P)->i32{*self.d.get(&(code(a)*K+code(b))).unwrap_or(&0)}
fn visit(&mut self,j:usize,cost:i32){
 if cost>CAP{return}self.nodes[j]+=1;
 if j==7{
  assert_eq!((cost+924)%85,0);let w=(cost+924)/85;assert!((11..=17).contains(&w));self.leaves[w as usize]+=1;
  let a=self.cols[6];let b=self.cols[7];let p=std::array::from_fn(|i|self.cols[i][6]);let q=self.g;
  let e=self.d(b,a)-self.d(a,b);let f=self.d(q,p)-self.d(p,q);let c=2*w-e-f;self.best=self.best.min(c);
  if c<30{*self.hist.entry(c).or_insert(0)+=1;write!(self.out,"LOW {} {} ",c,w).unwrap();for col in self.cols{for x in col{write!(self.out,"{}",x).unwrap()}}for x in self.g{write!(self.out,"{}",x).unwrap()}writeln!(self.out).unwrap();}
  return
 }
 self.fill(j,0,cost)
}
fn fill(&mut self,j:usize,i:usize,cost:i32){
 if cost>CAP{return}
 if i==7{self.visit(j+1,cost);return}
 let s=self.cols[j][i]+if j>0{self.cols[j-1][i]}else{0}+if i>0{self.cols[j][i-1]}else{0}+if i<6{self.cols[j][i+1]}else{0};
 // Every new variable is charged exactly once; receiver excess is
 // charged when its east and, at the last row, south ghost is assigned.
 for x in 0..=3{
  self.cols[j+1][i]=x;let z=cost+self.rc[i][j+1]*x;
  if i<6{if s+x>=3{self.fill(j,i+1,z+Y[i][j]*(s+x-3))}}
  else {for g in 0..=3{if s+x+g>=3{self.g[j]=g;self.fill(j,i+1,z+self.rc[7][j]*g+Y[i][j]*(s+x+g-3))}}}
 }
}
}
fn main(){
 let raw=std::fs::read("q3-pot.raw").unwrap();assert_eq!(raw.len(),274064*9);
 let mut d=HashMap::new();for v in raw.chunks_exact(9){let k=u64::from_le_bytes(v[..8].try_into().unwrap());assert!(k<K*K&&(1..=3).contains(&v[8]));assert!(d.insert(k,v[8] as i32).is_none());}
 let mut rc=[[0;8];8];for i in 0usize..8{for j in 0usize..8{let mut c=0;let mut y=0;for a in 0..7{for b in 0..7{if i.abs_diff(a)+j.abs_diff(b)<=1{c+=1;y+=Y[a][b]}}}if i<7&&j<7{c+=(i==0)as i32+(j==0)as i32}rc[i][j]=85*c-y;assert!(rc[i][j]>=0);}}
 assert_eq!(3*(Y.iter().flatten().sum::<i32>()-49*85),924);
 let mut s=Scan{d,rc,cols:[[0;7];8],g:[0;7],nodes:[0;8],leaves:[0;18],hist:BTreeMap::new(),out:BufWriter::new(std::fs::File::create("q3-low-corners.txt").unwrap()),best:999};
 for root in 0..K{let mut x=root;let mut c=0;for i in (0..7).rev(){s.cols[0][i]=(x%4)as i32;x/=4;c+=s.rc[i][0]*s.cols[0][i]}s.visit(0,c)}
 s.out.flush().unwrap();
 println!("nodes {:?}",s.nodes);println!("leaves {:?}",s.leaves);println!("hist {:?}, minimum {}",s.hist,s.best);
 assert_eq!(s.nodes,[16384,241898,2565400,5498316,6523264,8803782,10489586,11704132]);
 assert_eq!(&s.leaves[11..],[0,14,553,10919,140350,1337201,10215095]);
 assert_eq!(s.hist,BTreeMap::from([(26,8),(27,86),(28,416),(29,2324)]));assert_eq!(s.best,26);
}
