// Exact cell-by-cell deficit frontier for integer demand2 on open grids.
// No pair-of-columns materialization; states are segmented, locally valid (weight, residual).
use std::{collections::{VecDeque,hash_map::DefaultHasher},hash::{Hash,Hasher},env,fs::File,io::{Write,BufWriter},time::Instant};
const W:[usize;6]=[0,0,0,1,1,2];
const R:[usize;6]=[0,1,2,0,1,0];
const INF:i32=1_000_000_000;
fn digit(w:usize,r:usize)->usize{assert!(w+r<=2);[0,3,5][w]+r}
fn sub(x:usize,y:usize)->usize{x.saturating_sub(y)}
fn enumerate(m:usize)->Vec<Vec<u32>>{
 fn dfs(m:usize,c:u32,last:usize,prev_w:usize,i:usize,rows:&mut [Vec<u32>]){
  rows[i].push(c);
  if i==m{return}
  for x in 0..6{
   if i>0&&R[last]>sub(2,W[last]+prev_w+W[x]){continue}
   if R[x]>sub(2,W[x]+if i>0{W[last]}else{0}){continue}
   dfs(m,c*6+x as u32,x,if i>0{W[last]}else{0},i+1,rows);
  }
 }
 let mut rows=vec![Vec::new();m+1];dfs(m,0,0,0,0,&mut rows);
 for a in &rows{assert!(a.windows(2).all(|p|p[0]<p[1]));}
 rows
}
#[derive(Clone,Copy)] struct Old{suffix:u32,w:u8,r:u8}
struct Maps{len:Vec<usize>,append:Vec<Vec<[u32;9]>>,charge:Vec<Vec<[i32;9]>>,remove:Vec<Vec<Old>>}
fn maps(m:usize,weight:&[i32],scale:i32)->Maps{
 let code=enumerate(m);let len:Vec<usize>=code.iter().map(|x|x.len()).collect();
 let mut append=Vec::new();let mut charge=Vec::new();let mut remove=vec![Vec::new()];
 for i in 0..m{
  let mut map=vec![[0u32;9];len[i]];let mut pay=vec![[0i32;9];len[i]];
  for b in 0..3{for c in 0..3{
   let mut j=0;
   for (k,&a) in code[i].iter().enumerate(){
    let (a1,prevw)=if i==0{(0,0)}else{let x=(a%6)as usize;(a-a%6+digit(W[x],sub(R[x],c))as u32,W[x])};
    let v=a1*6+digit(c,sub(2,c+b+prevw))as u32;
    while j<len[i+1]&&code[i+1][j]<v{j+=1}
    assert!(j<len[i+1]&&code[i+1][j]==v);
    map[k][b*3+c]=j as u32;
    pay[k][b*3+c]=weight[i]*(c+b+prevw).saturating_sub(2) as i32 + if i==0{scale*c as i32}else{weight[i-1]*c.saturating_sub(R[(a%6)as usize])as i32};
   }
  }}
  append.push(map);charge.push(pay);
 }
 for s in 1..=m{
  let power=6u32.pow((s-1)as u32);
  let mut prev=6;let mut j=0;let mut map=Vec::with_capacity(len[s]);
  for &a in &code[s]{
   let x=(a/power)as usize;let v=a%power;
   if x!=prev{j=0;prev=x}
   while j<len[s-1]&&code[s-1][j]<v{j+=1}
   assert!(j<len[s-1]&&code[s-1][j]==v);
   map.push(Old{suffix:j as u32,w:W[x]as u8,r:R[x]as u8});
  }
  remove.push(map);
 }
 Maps{len,append,charge,remove}
}
fn step(dp:&[i32],m:usize,map:&Maps,weight:&[i32],buf:&mut Vec<i32>,aux:&mut Vec<i32>,mut trace:Option<&mut Vec<Vec<u32>>>){
 // old column is the suffix, new column is the prefix.
 buf.clear();buf.extend_from_slice(dp);
 for i in 0..m{
  let t=m-i;let old=&map.remove[t];let tail=map.len[t-1];
  aux.resize(map.len[i+1]*tail,INF);aux.fill(INF);
  let mut par=if trace.is_some(){vec![u32::MAX;aux.len()]}else{Vec::new()};
  for (k,a) in map.append[i].iter().enumerate(){
   let src=&buf[k*old.len()..(k+1)*old.len()];
   let base=a.map(|j|j as usize*tail);
   // All choices c>=remaining need; no heuristic pruning.
   for (idx,(&v,o)) in src.iter().zip(old).enumerate(){
    if v==INF{continue}
    let b=o.w as usize*3;let s=o.suffix as usize;
    for c in (if i==m-1{0}else{o.r as usize})..3{
     let out=&mut aux[base[b+c]+s];let z=v+map.charge[i][k][b+c]+weight[i]*c.saturating_sub(o.r as usize) as i32;
     if z<*out{*out=z;if trace.is_some(){par[base[b+c]+s]=(k*old.len()+idx)as u32;}}
    }
   }
  }
  if let Some(ref mut tr)=trace{tr.push(par);}
  std::mem::swap(buf,aux);
 }
 assert_eq!(buf.len(),map.len[m]);
}




fn main(){
 let args:Vec<String>=env::args().collect();assert_eq!(args.len(),13);
 let scale:i32=args[1].parse().unwrap();let cap:usize=args[2].parse().unwrap();
 let weight:Vec<i32>=args[4..].iter().map(|s|s.parse().unwrap()).collect();
 assert!(scale>0&&weight.len()==9&&weight.iter().all(|&x|x>=0&&x<=scale));
 let m=9;let map=maps(m,&weight,scale);let s=map.len[m];
 let mut d=vec![vec![INF;s];5];
 let mut a=Vec::new();let mut b=Vec::new();
 let mut prefix=vec![INF;s];prefix[0]=0;
 for _ in 0..11{step(&prefix,m,&map,&weight,&mut a,&mut b,None);std::mem::swap(&mut prefix,&mut a);}
 assert!(prefix.iter().all(|&x|x!=INF));
 for x in &mut prefix{*x-=11*scale;}d[1]=prefix;
 for round in 1..=cap{
  let mut changed=0usize;
  for j in 0..5{
   step(&d[j],m,&map,&weight,&mut a,&mut b,None);
   let k=(j+1)%5;
   for (x,y) in a.iter().zip(&mut d[k]){
    if *x!=INF&&*x-scale<*y{*y=*x-scale;changed+=1;}
   }
  }
  if round<=5||round%10==0{println!("ROUND {round} changed {changed}");}
  if changed==0{
   
   for j in 0..5{
    assert!(d[j].iter().all(|&x|x!=INF));
    step(&d[j],m,&map,&weight,&mut a,&mut b,None);
    assert!(a.iter().zip(&d[(j+1)%5]).all(|(&x,&y)|x>=y+scale));
   }
   let mut f=BufWriter::new(File::create(&args[3]).unwrap());
   for row in &d{for &x in row{f.write_all(&x.to_le_bytes()).unwrap();}}f.flush().unwrap();
   println!("EXACT anchored residue inequalities verified all five layers, rounds {round}");return
  }
 }
 println!("UNKNOWN no closed layered potential");
}
