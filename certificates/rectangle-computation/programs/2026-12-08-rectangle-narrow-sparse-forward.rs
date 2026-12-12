// Independent forward physical-profile search at bounded paid cost and length mod5.
use std::{collections::{HashMap,HashSet},fs,io::{Write,BufWriter},env};
const K:u32=19683;const S:u64=387420489;
type P=[u8;9];
fn rev(k:u32)->u32{(k%K)*K+k/K}
fn d0(d:&HashMap<u32,u8>,k:u32)->i16{*d.get(&k).unwrap_or(&0) as i16}
fn ee(d:&HashMap<u32,u8>,k:u32)->i16{d0(d,rev(k))-d0(d,k)}
fn hh(d:&HashMap<u32,u8>,k:u32)->i16{d0(d,rev(k))+d0(d,k)}
struct Reach<'a>{d:&'a HashMap<u32,u8>,dist:HashMap<u64,u8>,q:Vec<Vec<u64>>,edges:u64,cap:u8}
impl<'a> Reach<'a>{
 fn extend(&mut self,src:u32,b:u32,i:usize,p:u32,cost:i16,limit:i16,s:&[i16;9],phase:u64,paid:u8){
  if i==9{
   let dst=b*K+p;let delta=2*(cost-1)+ee(self.d,src)-ee(self.d,dst);
   assert!(delta>=(hh(self.d,src)-hh(self.d,dst)).abs());self.edges+=1;
   let v=paid as i16+delta;
   if v<=self.cap as i16{
    let key=phase*S+dst as u64;let v=v as u8;
    if self.dist.get(&key).map_or(true,|&old|v<old){self.dist.insert(key,v);self.q[v as usize].push(key);}
   }
   return
  }
  for x in 0..=2{
   let sum=s[i]+x;
   if i<8&&sum<2{continue}
   // Last receiver has a freely minimized ghost. For i<8 its deficit
   // must be satisfied by the actual successor profile.
   let pay=(sum-2).max(0);
   if cost+pay>limit{continue}
   self.extend(src,b,i+1,p*3+x as u32,cost+pay,limit,s,phase,paid)
  }
 }
}
fn main(){
 let args:Vec<String>=env::args().collect();assert_eq!(args.len(),6);
 let raw=fs::read(&args[1]).unwrap();assert_eq!(raw.len()%9,0);
 let mut d=HashMap::with_capacity(251064);
 for r in raw.chunks_exact(9){let k=u64::from_le_bytes(r[..8].try_into().unwrap())as u32;assert!(k<S as u32);assert!(d.insert(k,r[8]).is_none());}assert_eq!(d.len(),251064);
 let raw=fs::read(&args[2]).unwrap();assert_eq!(raw.len()%4,0);
 let ends:Vec<u32>=raw.chunks_exact(4).map(|r|u32::from_le_bytes(r.try_into().unwrap())).collect();
 assert!(ends.windows(2).all(|p|p[0]<p[1]));
 let cap:u8=args[4].parse().unwrap();
 let rr=fs::read(&args[5]).unwrap();assert_eq!(rr.len()%4,0);
 let roots:Vec<u32>=rr.chunks_exact(4).map(|r|u32::from_le_bytes(r.try_into().unwrap())).collect();
 let target_set:HashSet<u32>=ends.iter().copied().collect();

 let p:Vec<P>=(0..K).map(|mut k|{let mut p=[0u8;9];for i in(0..9).rev(){p[i]=(k%3)as u8;k/=3;}p}).collect();
 let mut out=BufWriter::new(fs::File::create(&args[3]).unwrap());let mut states=0u64;let mut total_edges=0u64;
 for &root in &roots{
  let mut z=Reach{d:&d,dist:HashMap::new(),q:vec![vec![];cap as usize+1],edges:0,cap};
  z.dist.insert(root as u64,0);z.q[0].push(root as u64);
  for paid in 0..=cap{
   let mut j=0;
   while j<z.q[paid as usize].len(){
    let key=z.q[paid as usize][j];j+=1;if z.dist[&key]!=paid{continue}
    let src=(key%S)as u32;let a=src/K;let b=src%K;let phase=(key/S+1)%5;
    let limit=1+(cap as i16-paid as i16+4-ee(&d,src))/2;
    let q=&p[b as usize];let s=std::array::from_fn(|r|p[a as usize][r]as i16+q[r]as i16+if r>0{q[r-1]as i16}else{0}+if r<8{q[r+1]as i16}else{0});
    z.extend(src,b,0,0,q[0]as i16,limit,&s,phase,paid);
   }
   z.q[paid as usize]=Vec::new();
  }

  for (&k,&c) in &z.dist{
   let dst=rev((k%S)as u32);if !target_set.contains(&dst){continue}
   out.write_all(&root.to_le_bytes()).unwrap();out.write_all(&dst.to_le_bytes()).unwrap();out.write_all(&[(k/S)as u8,c]).unwrap();
  }
  states+=z.dist.len()as u64;total_edges+=z.edges;
 }
 out.flush().unwrap();
 println!("FORWARD roots {} states {} edges {}",ends.len(),states,total_edges);
}

