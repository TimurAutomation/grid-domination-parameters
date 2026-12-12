// Exact conditioned 9 x L integer demand2 rectangle. Last row and
// its inward ghost fixed. For L=9 also right column and ghost fixed.
// The eight free rows use literal residual deficits and minimum mass.
use std::{collections::{BTreeMap,HashMap},fs,io::{Write,BufWriter},env};
const W:[usize;6]=[0,0,0,1,1,2];
const R:[usize;6]=[0,1,2,0,1,0];
#[cfg(t1)] const M:usize=9;
#[cfg(t2)] const M:usize=10;
const INF:u16=30000;
fn sub(x:usize,y:usize)->usize{x.saturating_sub(y)}
fn digit(w:usize,r:usize)->usize{assert!(w+r<=2);[0,3,5][w]+r}
fn enumerate()->Vec<Vec<u32>>{
 fn dfs(c:u32,last:usize,pw:usize,i:usize,a:&mut [Vec<u32>]){
  a[i].push(c);if i==M{return}
  for x in 0..6{
   if i>0&&R[last]>sub(2,W[last]+pw+W[x]){continue}
   if R[x]>sub(2,W[x]+if i>0{W[last]}else{0}){continue}
   dfs(c*6+x as u32,x,if i>0{W[last]}else{0},i+1,a);
  }
 }
 let mut a=vec![vec![];M+1];dfs(0,0,0,0,&mut a);a
}
#[derive(Clone,Copy)]struct Old{w:usize,r:usize,s:usize}
struct Maps{code:Vec<Vec<u32>>,remove:Vec<Vec<Old>>,append:Vec<Vec<[usize;27]>>}
fn maps()->Maps{
 let code=enumerate();assert_eq!(code[M].len(),if M==9{450410}else{1846415});
 let rank:Vec<HashMap<u32,usize>>=code.iter().map(|v|v.iter().enumerate().map(|(i,&x)|(x,i)).collect()).collect();
 let mut remove=vec![vec![]];let mut append=vec![];
 for t in 1..=M{
  let pow=6u32.pow((t-1)as u32);
  remove.push(code[t].iter().map(|&x|{
   let d=(x/pow)as usize;Old{w:W[d],r:R[d],s:rank[t-1][&(x%pow)]}
  }).collect());
 }
 for i in 0..M{
  append.push(code[i].iter().map(|&a|{
   std::array::from_fn(|z|{
    let (b,c,g)=(z/9,(z/3)%3,z%3);
    let pw=if i>0{W[(a%6)as usize]}else{0};
    let pre=if i>0{a-a%6+digit(pw,sub(R[(a%6)as usize],c))as u32}else{0};
    let dst=pre*6+digit(c,sub(2,c+b+pw+if i==M-1{g}else{0}))as u32;
    rank[i+1][&dst]
   })
  }).collect());
 }
 Maps{code,remove,append}
}
fn step(dp:&mut Vec<u16>,buf:&mut Vec<u16>,map:&Maps,q:usize,low:usize,fixed:Option<usize>){
 for i in 0..M{
  let t=M-i;let old=&map.remove[t];let tail=map.code[t-1].len();
  buf.resize(map.code[i+1].len()*tail,INF);buf.fill(INF);
  for (k,a) in map.append[i].iter().enumerate(){
   for (&v,o) in dp[k*old.len()..(k+1)*old.len()].iter().zip(old){
    if v==INF{continue}
    let l=o.r.max(if i==M-1{low}else{0});
    for c in l..3{
     if i==M-1&&fixed.is_some()&&fixed!=Some(c){continue}
     let j=a[o.w*9+c*3+q]*tail+o.s;
     let z=v+c as u16;if z<buf[j]{buf[j]=z}
    }
   }
  }
  std::mem::swap(dp,buf);
 }
}
fn digits(mut k:u32)->[usize;9]{let mut p=[0;9];for i in(0..9).rev(){p[i]=(k%3)as usize;k/=3;}p}
fn bottom(a:&[usize],g:&[usize],j:usize,right:usize)->usize{
 sub(2,a[j]+g[j]+if j>0{a[j-1]}else{0}+if j+1<a.len(){a[j+1]}else{right})
}
fn decode(mut code:u32)->([usize;M],[usize;M]){
 let mut w=[0;M];let mut r=[0;M];
 for i in(0..M).rev(){let d=(code%6)as usize;code/=6;w[i]=W[d];r[i]=R[d]}
 (w,r)
}

fn main(){
 let args:Vec<String>=env::args().collect();
 let map=maps();let states:Vec<_>=map.code[M].iter().map(|&x|decode(x)).collect();
 // Each task: index A Q G B p..., q... . Actual free block M x M,
 // fixed exterior face pair first9. T1: shared g; T2: diagonal p0,p1,q0.
 let raw=fs::read_to_string(&args[1]).unwrap();
 let mut tasks:BTreeMap<(u32,u32,usize,usize),Vec<(u32,u32,u32,usize)>>=BTreeMap::new();
 for l in raw.lines(){
  let t:Vec<u32>=l.split_whitespace().map(|x|x.parse().unwrap()).collect();
  let (p0,p1,q)=if M==9{assert_eq!(t.len(),6);(t[5]as usize,t[5]as usize,3)}else{assert_eq!(t.len(),8);(t[5]as usize,t[6]as usize,t[7]as usize)};
  tasks.entry((t[2],t[3],p1,q)).or_default().push((t[0],t[1],t[4],p0));
 }
 let mut out=BufWriter::new(fs::File::create(&args[2]).unwrap());let mut buf=vec![];let mut total=0;
 for ((q,e,p1,q0),vv) in &tasks{
  let mut qd=digits(*q).to_vec();let mut ed=digits(*e).to_vec();
  qd.push(*p1);ed.push(0);if M==10{qd.push(0);ed.push(0)}
  assert_eq!(qd.len(),M+1);
  let mut dp=vec![INF;states.len()];dp[0]=0;
  for j in 0..M{
   let low=if j<9{bottom(&qd,&ed,j,0)}else{0};
   let fixed=if M==10&&j==9{Some(*q0)}else{None};
   step(&mut dp,&mut buf,&map,qd[j],low,fixed);
  }
  for &(idx,a,b,p0) in vv{
   let mut ad=digits(a).to_vec();let mut bd=digits(b).to_vec();
   ad.push(p0);bd.push(0);if M==10{ad.push(0);bd.push(0)}
   let mut best=INF;
   for (&v,(w,r)) in dp.iter().zip(&states){
    if v>=best{continue}
    if (0..M).all(|i|r[i]<=ad[i]&&(i>=9||w[i]+ad[i]+bd[i]+if i>0{ad[i-1]}else{0}+ad[i+1]>=2)){best=v;}
   }
   writeln!(out,"{idx} {best}").unwrap();total+=1;
  }
 }
 out.flush().unwrap();println!("T{} CONDITIONAL DP {} groups {} cases",M-8,tasks.len(),total);
}
