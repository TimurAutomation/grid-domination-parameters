// All end pairs, lower first-step prices with complete sparse signed exceptions.
use std::{collections::{HashMap,HashSet},fs,io::{Write,BufWriter},env};
const K:u32=19683;
fn rev(k:u32)->u32{(k%K)*K+k/K}
fn ee(d:&HashMap<u32,i16>,k:u32)->i16{d.get(&rev(k)).copied().unwrap_or(0)-d.get(&k).copied().unwrap_or(0)}
fn read(p:&str)->Vec<(u32,u32,u8)>{
 fs::read(p).unwrap().chunks_exact(9).map(|r|(u32::from_le_bytes(r[..4].try_into().unwrap()),u32::from_le_bytes(r[4..8].try_into().unwrap()),r[8])).collect()
}
fn cost(k:u32,g:u8,d:&HashMap<u32,i16>,p:&Vec<[i16;9]>,v:&Vec<[i16;9]>,ex:&Vec<Vec<(u32,i16)>>,cache:&mut HashMap<(u32,u8),u8>)->u8{
 if let Some(&x)=cache.get(&(k,g)){return x}
 let (a,b)=((k/K)as usize,(k%K)as usize);
 let mut s:[i16;9]=std::array::from_fn(|i|p[a][i]+v[b][i]+if i==8{g as i16}else{0});
 let w=p[b][0]+s.iter().map(|x|(x-2).max(0)).sum::<i16>();
 let base=2*(w-1)+ee(d,k);let mut best=base;
 for x in s.iter_mut(){*x=(2-*x).max(0);}
 for &(c,e) in &ex[b]{
  let q=&p[c as usize];
  if (0..9).any(|i|q[i]<s[i]){continue}
  let extra=(0..9).map(|i|q[i]-s[i]).sum::<i16>();
  best=best.min(base+2*extra-e);
 }
 let out=best.max(0)as u8;cache.insert((k,g),out);out
}
fn main(){
 let a:Vec<String>=env::args().collect();
 let mut d=HashMap::new();
 for r in fs::read(&a[1]).unwrap().chunks_exact(9){let k=u64::from_le_bytes(r[..8].try_into().unwrap())as u32;assert!(d.insert(k,r[8]as i16).is_none());}assert_eq!(d.len(),251064);
 let p:Vec<[i16;9]>=(0..K).map(|mut k|{let mut p=[0;9];for i in(0..9).rev(){p[i]=(k%3)as i16;k/=3;}p}).collect();
 let v:Vec<[i16;9]>=p.iter().map(|q|std::array::from_fn(|i|q[i]+if i>0{q[i-1]}else{0}+if i<8{q[i+1]}else{0})).collect();
 let keys:HashSet<u32>=d.keys().flat_map(|&k|[k,rev(k)]).collect();
 let mut ex=vec![vec![];K as usize];
 for k in keys{let e=ee(&d,k);if e>0{ex[(k/K)as usize].push((k%K,e));}}
 let mut cache=HashMap::new();
 let mut w=BufWriter::new(fs::File::create(&a[4]).unwrap());
 let mut hist=[0u64;15];
 for (x,y,c) in read(&a[2]){
  if c>12{continue}
  let c=c.max(2);
  let u=cost(x,p[(y%K)as usize][8]as u8,&d,&p,&v,&ex,&mut cache);
  let z=cost(y,p[(x%K)as usize][8]as u8,&d,&p,&v,&ex,&mut cache);
  if c as u16+u as u16+z as u16>14{continue}
  hist[(c+u+z)as usize]+=1;
  w.write_all(&x.to_le_bytes()).unwrap();w.write_all(&y.to_le_bytes()).unwrap();w.write_all(&[c,u,z]).unwrap();
 }
 let mut high:HashMap<u32,u8>=HashMap::new();
 for (x,_,c) in read(&a[3]){
  let q=c+6;let v=high.entry(x).or_insert(q);*v=(*v).min(q);
 }
 for (x,c) in high{
  let u=(0..3).map(|g|cost(x,g,&d,&p,&v,&ex,&mut cache)).min().unwrap();
  if c as u16+u as u16>14{continue}
  hist[(c+u)as usize]+=2;
  for (a,b,q,r) in [(x,u32::MAX,u,0),(u32::MAX,x,0,u)]{
   w.write_all(&a.to_le_bytes()).unwrap();w.write_all(&b.to_le_bytes()).unwrap();w.write_all(&[c,q,r]).unwrap();
  }
 }
 w.write_all(&u32::MAX.to_le_bytes()).unwrap();w.write_all(&u32::MAX.to_le_bytes()).unwrap();w.write_all(&[12,0,0]).unwrap();hist[12]+=1;w.flush().unwrap();
 println!("FIRST BANK {:?}, cached {}",hist,cache.len());
}
