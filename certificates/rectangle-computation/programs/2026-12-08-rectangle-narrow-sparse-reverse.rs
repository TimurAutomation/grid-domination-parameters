
// Exact bounded physical predecessor enumeration, arbitrary ghosts or fixed tags.
use std::{collections::{HashMap,HashSet},fs,io::{Write,BufWriter},env};
const K:u32=19683;const S:u64=387420489;
type P=[u8;9];
fn rev(k:u32)->u32{(k%K)*K+k/K}
fn d0(d:&HashMap<u32,u8>,k:u32)->i16{*d.get(&k).unwrap_or(&0) as i16}
fn ee(d:&HashMap<u32,u8>,k:u32)->i16{d0(d,rev(k))-d0(d,k)}
fn hh(d:&HashMap<u32,u8>,k:u32)->i16{d0(d,rev(k))+d0(d,k)}
struct Search<'a>{d:&'a HashMap<u32,u8>,dist:HashMap<u64,u8>,q:Vec<Vec<u64>>,edges:u64,budget:u8}
impl<'a> Search<'a>{
 fn dfs(&mut self,i:usize,a:u32,b:u32,rem:i16,w:i16,lo:&P,hi:&P,dst:u32,phase:u64,dd:u8){
  if i==9{
   let src=a*K+b;let cost=2*(w-1)+ee(self.d,src)-ee(self.d,dst);
   assert!(cost>=(hh(self.d,src)-hh(self.d,dst)).abs());self.edges+=1;
   let v=dd as i16+cost;
   if v<=self.budget as i16{
    let n=phase*S+src as u64;let v=v as u8;
    if self.dist.get(&n).map_or(true,|&old|v<old){self.dist.insert(n,v);self.q[v as usize].push(n);}
   }
   return
  }
  for x in lo[i]..=hi[i]{
   let inc=(x-lo[i]) as i16;if inc>rem{break}
   self.dfs(i+1,3*a+x as u32,b,rem-inc,w+inc,lo,hi,dst,phase,dd);
  }
 }
}

fn main(){
 let args:Vec<String>=env::args().collect();assert_eq!(args.len(),6);
 let raw=fs::read(&args[1]).unwrap();assert_eq!(raw.len()%9,0);
 let mut d=HashMap::with_capacity(251064);
 for r in raw.chunks_exact(9){let k=u64::from_le_bytes(r[..8].try_into().unwrap()) as u32;assert!(k<S as u32);assert!(d.insert(k,r[8]).is_none());}assert_eq!(d.len(),251064);
 let raw=fs::read(&args[2]).unwrap();assert_eq!(raw.len()%4,0);
 let ends:Vec<u32>=raw.chunks_exact(4).map(|r|u32::from_le_bytes(r.try_into().unwrap())).collect();
 assert!(ends.windows(2).all(|p|p[0]<p[1]));
 let budget:u8=args[4].parse().unwrap();
 let rr=fs::read(&args[5]).unwrap();assert_eq!(rr.len()%4,0);
 let roots:Vec<u32>=rr.chunks_exact(4).map(|r|u32::from_le_bytes(r.try_into().unwrap())).collect();
 let target_set:HashSet<u32>=roots.iter().copied().collect();

 let p:Vec<P>=(0..K).map(|mut k|{let mut p=[0u8;9];for i in (0..9).rev(){p[i]=(k%3) as u8;k/=3;}p}).collect();
 let vv:Vec<[i16;9]>=p.iter().map(|b|std::array::from_fn(|i|b[i] as i16+if i>0{b[i-1] as i16}else{0}+if i<8{b[i+1] as i16}else{0})).collect();
 let mut out=BufWriter::new(fs::File::create(&args[3]).unwrap());
 let mut states=0u64;let mut total_edges=0u64;
 for &root in &ends{
  let mut z=Search{d:&d,dist:HashMap::new(),q:vec![vec![];budget as usize+1],edges:0,budget};
  z.dist.insert(rev(root)as u64,0);z.q[0].push(rev(root)as u64);
  for dd in 0..=budget{
   let mut j=0;
   while j<z.q[dd as usize].len(){
    let node=z.q[dd as usize][j];j+=1;if z.dist[&node]!=dd{continue}
    let dst=(node%S)as u32;let b=dst/K;let c=dst%K;let phase=(node/S+4)%5;
    let wmax=1+(budget as i16-dd as i16+4+ee(&d,dst))/2;
    let b8=p[b as usize][8];let c8=p[c as usize][8];
    let mut lo=[0u8;9];let mut hi=[2u8;9];let mut base=p[b as usize][0]as i16;
    for i in 0..8{let s=vv[b as usize][i]+p[c as usize][i]as i16;lo[i]=(2-s).max(0)as u8;base+=s+lo[i]as i16-2;}
    if base>wmax{continue}
    for a8 in 0..=2u8{
     let s=vv[b as usize][8]+c8 as i16+a8 as i16;
     let g=(2-s).max(0);
     let w=base+s+g-2;if w>wmax{continue}
     lo[8]=a8;hi[8]=a8;
     z.dfs(0,0,b,wmax-w,w,&lo,&hi,dst,phase,dd);
    }
   }
   z.q[dd as usize]=Vec::new();
  }

  for (&k,&c) in &z.dist{
   let src=(k%S)as u32;if !target_set.contains(&src){continue}
   out.write_all(&src.to_le_bytes()).unwrap();out.write_all(&root.to_le_bytes()).unwrap();out.write_all(&[((5-k/S)%5)as u8,c]).unwrap();
  }
  states+=z.dist.len()as u64;total_edges+=z.edges;
 }
 out.flush().unwrap();
 println!("REVERSE roots {} states {} edges {}",ends.len(),states,total_edges);
}

