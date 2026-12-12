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


fn hash(x:&[i32])->u64{let mut h=DefaultHasher::new();x.hash(&mut h);h.finish()}
fn main(){
 let args:Vec<String>=env::args().collect();assert_eq!(args.len(),13);
 let scale:i32=args[1].parse().unwrap();let cap:usize=args[2].parse().unwrap();
 let weight:Vec<i32>=args[4..].iter().map(|s|s.parse().unwrap()).collect();
 assert!(scale>0&&weight.len()==9&&weight.iter().all(|&x|x>=0&&x<=scale));
 let m=9;let map=maps(m,&weight,scale);let s=map.len[m];
 let mut file=BufWriter::new(File::create(&args[3]).unwrap());
 let mut dp=vec![0i32;s];let mut a=Vec::new();let mut b=Vec::new();let mut base=0i64;
 let mut hist:VecDeque<(usize,i64,u64,Vec<i32>)>=VecDeque::new();
 hist.push_back((0,0,hash(&dp),dp.clone()));
 for n in 1..=cap{
  step(&dp,m,&map,&weight,&mut a,&mut b,None);
  let low=*a.iter().min().unwrap();assert!(low<INF);base+=low as i64;
  let mut max=0;for x in &mut a{assert!(*x!=INF);*x-=low;max=max.max(*x);}
  let h=hash(&a);writeln!(file,"VALUE {n} {base} {max} {h:016x}").unwrap();file.flush().unwrap();
  if n%25==0{println!("WEIGHTS {:?}/{} n {n} base {base} range {max}",weight,scale);}
  if let Some((j,old,_,_))=hist.iter().find(|(_,_,hh,z)|*hh==h&&z==&a){
   let p=n-j;let c=base-old;assert!(p>0);writeln!(file,"EXACT {j} {p} {c} {n}").unwrap();
   println!("EXACT start {j} period {p} increment {c} scaled mean {}/{}",c,p);
   // Exact eigenpotential, scaled by the recurrence period.
   let mut pot=vec![i32::MAX;s];
   for k in 0..p{
    let (z,shift)=if k==0{(&a,0)}else{let rec=hist.iter().find(|(i,_,_,_)|*i==j+k).unwrap();(&rec.3,p as i64*(rec.1-old)-c*k as i64)};
    for (x,y) in pot.iter_mut().zip(z){*x=(*x).min((p as i64*(*y as i64)+shift).try_into().unwrap());}
   }
   let sw:Vec<i32>=weight.iter().map(|&x|x*p as i32).collect();
   let smap=maps(m,&sw,scale*p as i32);
   let mut aa=Vec::new();let mut bb=Vec::new();let mut trace=Vec::new();
   step(&pot,m,&smap,&sw,&mut aa,&mut bb,Some(&mut trace));
   assert!(aa.iter().zip(&pot).all(|(&x,&y)|x as i64==y as i64+c));
   // Every target has a tight predecessor. Extract an actual cycle.
   let mut pred=vec![0usize;s];for i in 0..s{
    let mut k=i;for tr in trace.iter().rev(){k=tr[k]as usize;assert!(k!=u32::MAX as usize);}pred[i]=k;
   }
   let mut seen=vec![usize::MAX;s];let mut path=Vec::new();let mut i=0;
   while seen[i]==usize::MAX{seen[i]=path.len();path.push(i);i=pred[i];}
   let mut cyc=path[seen[i]..].to_vec();cyc.reverse();
   let code=enumerate(m);writeln!(file,"CYCLE {}",cyc.len()).unwrap();
   for &i in &cyc{writeln!(file,"STATE {}",code[m][i]).unwrap();}
   let bin=format!("{}.pot",args[3]);let mut f=BufWriter::new(File::create(bin).unwrap());
   for x in pot{f.write_all(&x.to_le_bytes()).unwrap()}f.flush().unwrap();
   file.flush().unwrap();println!("EIGENPOTENTIAL verified all transitions, cycle length {}",cyc.len());return
  }
  std::mem::swap(&mut dp,&mut a);
  if hist.len()==160{hist.pop_front();}hist.push_back((n,base,h,dp.clone()));
 }
 writeln!(file,"UNKNOWN {cap}").unwrap();file.flush().unwrap();
}
