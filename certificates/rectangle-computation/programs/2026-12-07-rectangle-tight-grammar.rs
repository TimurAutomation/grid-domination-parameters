// Exact enumeration of both-direction tight depth-nine strip edges.
// D sparse, H=D+D(reverse). All profiles base3, row0 exterior, row8 bulk.
use std::{collections::HashMap,fs::File,io::{Read,Write,BufWriter},env};
const K:u32=19683;
type P=[u8;9];
fn rev(k:u32)->u32{(k%K)*K+k/K}
fn digit(k:u32)->u8{(k%3) as u8}
fn profiles()->Vec<P>{(0..K).map(|mut k|{let mut p=[0u8;9];for i in (0..9).rev(){p[i]=(k%3) as u8;k/=3;}p}).collect()}
fn lookup(d:&HashMap<u32,u8>,k:u32)->u8{*d.get(&k).unwrap_or(&0)}
fn h(d:&HashMap<u32,u8>,k:u32)->u8{lookup(d,k)+lookup(d,rev(k))}
fn tag(a:u8,b:u8,c:u8,g:u8)->usize{(((a*3+b)*3+c)*3+g) as usize}
struct Out { w:BufWriter<File>,count:[u64;81],zero:u64,pos:u64 }
impl Out{
 fn edge(&mut self,a:u32,b:u32,c:u32,g:u8,z:bool){
  let t=tag(digit(a),digit(b),digit(c),g);
  let u=a*K+b;let v=b*K+c;
  self.w.write_all(&u.to_le_bytes()).unwrap();self.w.write_all(&v.to_le_bytes()).unwrap();self.w.write_all(&[t as u8]).unwrap();
  self.count[t]+=1;if z{self.zero+=1}else{self.pos+=1}
 }
}
fn zero_dfs(i:usize,a:u32,c:u32,b:u32,g:u8,s:&[i16;9],d:&HashMap<u32,u8>,allowed:&[bool;81],out:&mut Out){
 if i==9{
  if h(d,a*K+b)==0&&h(d,b*K+c)==0{out.edge(a,b,c,g,true)}
  return;
 }
 for x in 0..=2i16{let y=s[i]-x;if !(0..=2).contains(&y){continue}
  if i==8&&!allowed[tag(x as u8,digit(b),y as u8,g)]{continue}
  zero_dfs(i+1,3*a+x as u32,3*c+y as u32,b,g,s,d,allowed,out);
 }
}
fn pos_dfs(i:usize,c:u32,a:u32,b:u32,g:u8,remaining:i16,base:i16,initial:i16,lo:&P,srcd:u8,srch:u8,d:&HashMap<u32,u8>,allowed:&[bool;81],out:&mut Out){
 if i==9{
  let dst=b*K+c;let w=base+initial-remaining;
  if h(d,dst)==srch&&w==1+srcd as i16-lookup(d,dst) as i16{out.edge(a,b,c,g,false)}
  return;
 }
 for x in lo[i]..=2{let e=(x-lo[i]) as i16;if e>remaining{break}
  if i==8&&!allowed[tag(digit(a),digit(b),x,g)]{continue}
  pos_dfs(i+1,3*c+x as u32,a,b,g,remaining-e,base,initial,lo,srcd,srch,d,allowed,out);
 }
}
fn main(){
 let args:Vec<String>=env::args().collect();assert_eq!(args.len(),4);
 let mut raw=Vec::new();File::open(&args[1]).unwrap().read_to_end(&mut raw).unwrap();assert_eq!(raw.len()%9,0);
 let mut d=HashMap::with_capacity(raw.len()/9);
 for r in raw.chunks_exact(9){let k=u64::from_le_bytes(r[..8].try_into().unwrap());assert!(k<(K as u64)*(K as u64)&&r[8]>0&&r[8]<=4);assert!(d.insert(k as u32,r[8]).is_none());}
 assert_eq!(d.len(),251064);
 let mut tags=Vec::new();File::open(&args[2]).unwrap().read_to_end(&mut tags).unwrap();assert_eq!(tags.len(),81);
 let allowed:[bool;81]=std::array::from_fn(|i|tags[i]!=0);
 let p=profiles();let v:Vec<[i16;9]>=p.iter().map(|b|std::array::from_fn(|i|b[i] as i16+if i>0{b[i-1] as i16}else{0}+if i<8{b[i+1] as i16}else{0})).collect();
 let mut out=Out{w:BufWriter::new(File::create(&args[3]).unwrap()),count:[0;81],zero:0,pos:0};
 for b in 0..K {
  let b0=p[b as usize][0];
  if b0>1{continue}
  for g in 0..=2u8{
   if !(0..3).any(|a|(0..3).any(|c|allowed[tag(a,digit(b),c,g)])){continue}
   // If outer weight1 no excess; otherwise exactly one excess at one row.
   for r in 0..if b0==1{1}else{9}{
    let s:[i16;9]=std::array::from_fn(|i|2+if b0==0&&i==r{1}else{0}-v[b as usize][i]-if i==8{g as i16}else{0});
    if s.iter().any(|&x|!(0..=4).contains(&x)){continue}
    zero_dfs(0,0,0,b,g,&s,&d,&allowed,&mut out);
   }
  }
 }
 eprintln!("zero-H edges {}",out.zero);
 // Positive H: every source belongs to D union reverse(D). No full pair space.
 let mut keys:Vec<u32>=d.keys().flat_map(|&k|[k,rev(k)]).collect();keys.sort_unstable();keys.dedup();assert_eq!(keys.len(),489084);
 for k in keys{
  let a=k/K;let b=k%K;let ds=lookup(&d,k);let hs=h(&d,k);assert!(hs>0);let limit=1+ds as i16;
  if p[b as usize][0] as i16>limit{continue}
  for g in 0..=2u8{
   if !(0..3).any(|c|allowed[tag(digit(a),digit(b),c,g)]){continue}
   let mut lo=[0u8;9];let mut base=p[b as usize][0] as i16;let mut ok=true;
   for i in 0..9{
    let s=p[a as usize][i] as i16+v[b as usize][i]+if i==8{g as i16}else{0};
    lo[i]=(2-s).max(0) as u8;
    if lo[i]>2{ok=false;break}
    base+=(s+lo[i] as i16-2).max(0);
   }
   if !ok||base>limit{continue}
   let budget=limit-base;
   pos_dfs(0,0,a,b,g,budget,base,budget,&lo,ds,hs,&d,&allowed,&mut out);
  }
 }
 out.w.flush().unwrap();
 println!("zero={} positive={} total={}",out.zero,out.pos,out.zero+out.pos);
 println!("{:?}",out.count);
}
