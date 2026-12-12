// Exact cell-by-cell deficit frontier for integer demand Q on open grids.
// No pair-of-columns materialization; states are segmented, locally valid (weight, residual).
use std::{collections::{VecDeque,hash_map::DefaultHasher},hash::{Hash,Hasher},env,fs::File,io::{Write,BufWriter},time::Instant};
const Q:usize=4;
const B:usize=(Q+1)*(Q+2)/2;
const M:usize=(Q+1)*(Q+1);
const fn digits(residual:bool)->[usize;B]{let mut a=[0;B];let mut k=0;let mut w=0;while w<=Q{let mut r=0;while r<=Q-w{a[k]=if residual{r}else{w};k+=1;r+=1;}w+=1;}a}
const W:[usize;B]=digits(false);
const R:[usize;B]=digits(true);
const INF:i16=30000;
fn digit(w:usize,r:usize)->usize{assert!(w+r<=Q);w*(Q+1)-w*w.saturating_sub(1)/2+r}
fn sub(x:usize,y:usize)->usize{x.saturating_sub(y)}
fn enumerate(m:usize)->Vec<Vec<u64>>{
 fn dfs(m:usize,c:u64,last:usize,prev_w:usize,i:usize,rows:&mut [Vec<u64>]){
  rows[i].push(c);
  if i==m{return}
  for x in 0..B{
   if i>0&&R[last]>sub(Q,W[last]+prev_w+W[x]){continue}
   if R[x]>sub(Q,W[x]+if i>0{W[last]}else{0}){continue}
   dfs(m,c*B as u64+x as u64,x,if i>0{W[last]}else{0},i+1,rows);
  }
 }
 let mut rows=vec![Vec::new();m+1];dfs(m,0,0,0,0,&mut rows);
 for a in &rows{assert!(a.windows(2).all(|p|p[0]<p[1]));}
 rows
}
#[derive(Clone,Copy)] struct Old{suffix:u32,w:u8,r:u8}
struct Maps{len:Vec<usize>,append:Vec<Vec<[u32;M]>>,remove:Vec<Vec<Old>>,end:Vec<usize>}
fn maps(m:usize)->Maps{
 let code=enumerate(m);let len:Vec<usize>=code.iter().map(|x|x.len()).collect();
 let mut append=Vec::new();let mut remove=vec![Vec::new()];
 for i in 0..m{
  let mut map=vec![[0u32;M];len[i]];
  for b in 0..=Q{for c in 0..=Q{
   let mut j=0;
   for (k,&a) in code[i].iter().enumerate(){
    let (a1,prevw)=if i==0{(0,0)}else{let x=(a%B as u64)as usize;(a-a%B as u64+digit(W[x],sub(R[x],c))as u64,W[x])};
    let v=a1*B as u64+digit(c,sub(Q,c+b+prevw))as u64;
    while j<len[i+1]&&code[i+1][j]<v{j+=1}
    assert!(j<len[i+1]&&code[i+1][j]==v);
    map[k][b*(Q+1)+c]=j as u32;
   }
  }}
  append.push(map);
 }
 for s in 1..=m{
  let power=(B as u64).pow((s-1)as u32);
  let mut prev=B;let mut j=0;let mut map=Vec::with_capacity(len[s]);
  for &a in &code[s]{
   let x=(a/power)as usize;let v=a%power;
   if x!=prev{j=0;prev=x}
   while j<len[s-1]&&code[s-1][j]<v{j+=1}
   assert!(j<len[s-1]&&code[s-1][j]==v);
   map.push(Old{suffix:j as u32,w:W[x]as u8,r:R[x]as u8});
  }
  remove.push(map);
 }
 let end=code[m].iter().enumerate().filter_map(|(i,&a)|{let mut b=a;for _ in 0..m{if R[(b%B as u64)as usize]!=0{return None}b/=B as u64;}Some(i)}).collect();
 Maps{len,append,remove,end}
}
fn step(dp:&[i16],m:usize,map:&Maps,buf:&mut Vec<i16>,aux:&mut Vec<i16>){
 // old column is the suffix, new column is the prefix.
 buf.clear();buf.extend_from_slice(dp);
 for i in 0..m{
  let t=m-i;let old=&map.remove[t];let tail=map.len[t-1];
  aux.resize(map.len[i+1]*tail,INF);aux.fill(INF);
  for (k,a) in map.append[i].iter().enumerate(){
   let src=&buf[k*old.len()..(k+1)*old.len()];
   let base=a.map(|j|j as usize*tail);
   // All choices c>=remaining need; no heuristic pruning.
   for (&v,o) in src.iter().zip(old){
    if v==INF{continue}
    let b=o.w as usize*(Q+1);let s=o.suffix as usize;
    for c in o.r as usize..=Q{
     let out=&mut aux[base[b+c]+s];let z=v+c as i16;
     if z<*out{*out=z;}
    }
   }
  }
  std::mem::swap(buf,aux);
 }
 assert_eq!(buf.len(),map.len[m]);
}
fn hash(x:&[i16])->u64{let mut h=DefaultHasher::new();x.hash(&mut h);h.finish()}
fn main(){
 let args:Vec<String>=env::args().collect();assert_eq!(args.len(),5);
 let m:usize=args[1].parse().unwrap();let cap:usize=args[2].parse().unwrap();let window:usize=args[3].parse().unwrap();assert!(m>0&&m<=12&&cap>0&&window>0&&(B as u64).checked_pow(m as u32).is_some());
 let start=Instant::now();let map=maps(m);let s=map.len[m];
 println!("WIDTH {m} states {s} segment_counts {:?} max_split {} prepare_s {:.3}",map.len,(0..=m).map(|i|map.len[i]*map.len[m-i]).max().unwrap(),start.elapsed().as_secs_f64());
 let mut file=BufWriter::new(File::create(&args[4]).unwrap());
 writeln!(file,"WIDTH {m} STATES {s} MAX_SPLIT {}",(0..=m).map(|i|map.len[i]*map.len[m-i]).max().unwrap()).unwrap();file.flush().unwrap();
 let mut dp=vec![INF;s];dp[0]=0;
 let mut a=Vec::new();let mut b=Vec::new();let mut base=0i64;
 let mut hist:VecDeque<(usize,i64,u64,Vec<i16>)>=VecDeque::new();
 for n in 1..=cap{
  let t=Instant::now();step(&dp,m,&map,&mut a,&mut b);
  let low=*a.iter().min().unwrap();assert!(low<INF);base+=low as i64;
  let mut max=0;let mut count=0;
  for x in &mut a{if *x!=INF{*x-=low;max=max.max(*x);count+=1;}}
  if n>=3{assert_eq!(count,s);assert!(max<=(3*Q*m) as i16)}
  std::mem::swap(&mut dp,&mut a);
  let val=base+map.end.iter().map(|&i|dp[i]).min().unwrap()as i64;
  let h=hash(&dp);
  writeln!(file,"VALUE {n} {val} {base} {max} {count} {h:016x}").unwrap();file.flush().unwrap();
  println!("VALUE {n} {val} base {base} range {max} states {count} seconds {:.3}",t.elapsed().as_secs_f64());
  if n>=3{
   if let Some((j,old,_,z))=hist.iter().find(|(_,_,hh,z)|*hh==h&&z==&dp){
    let period=n-j;let inc=base-old;
    assert!(period>0&&inc>0);
    // Exact equality was checked above, not inferred from a hash.
    writeln!(file,"EXACT {j} {period} {inc} {n}").unwrap();file.flush().unwrap();
    // Independently apply the complete transition to both equal normalized vectors.
    let mut aa=Vec::new();let mut bb=Vec::new();
    step(z,m,&map,&mut aa,&mut bb);
    step(&dp,m,&map,&mut a,&mut b);assert_eq!(aa,a);
    println!("EXACT width {m} start {j} period {period} increment {inc} seconds {:.3}",start.elapsed().as_secs_f64());return
   }
   if hist.len()==window{hist.pop_front();}
   hist.push_back((n,base,h,dp.clone()));
  }
 }
 writeln!(file,"UNKNOWN {cap} WINDOW {window}").unwrap();file.flush().unwrap();
 println!("UNKNOWN width {m} after {cap} columns; finite window {window}");
}
