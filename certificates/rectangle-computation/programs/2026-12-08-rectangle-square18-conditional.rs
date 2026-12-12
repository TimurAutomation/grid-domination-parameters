// Exact conditioned 9 x L integer demand2 rectangle. Last row and
// its inward ghost fixed. For L=9 also right column and ghost fixed.
// The eight free rows use literal residual deficits and minimum mass.
use std::{collections::{BTreeMap,HashMap},fs,io::{Write,BufWriter},env};
const W:[usize;6]=[0,0,0,1,1,2];
const R:[usize;6]=[0,1,2,0,1,0];
const M:usize=8;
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
 let code=enumerate();assert_eq!(code[M].len(),109872);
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
fn step(dp:&mut Vec<u16>,buf:&mut Vec<u16>,map:&Maps,q:usize,low:usize){
 for i in 0..M{
  let t=M-i;let old=&map.remove[t];let tail=map.code[t-1].len();
  buf.resize(map.code[i+1].len()*tail,INF);buf.fill(INF);
  for (k,a) in map.append[i].iter().enumerate(){
   for (&v,o) in dp[k*old.len()..(k+1)*old.len()].iter().zip(old){
    if v==INF{continue}
    let l=o.r.max(if i==M-1{low}else{0});
    for c in l..3{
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
fn decode(mut code:u32)->([usize;8],[usize;8]){
 let mut w=[0;8];let mut r=[0;8];
 for i in(0..8).rev(){let d=(code%6)as usize;code/=6;w[i]=W[d];r[i]=R[d]}
 (w,r)
}
fn main(){
 let args:Vec<String>=env::args().collect();
 let map=maps();let states:Vec<_>=map.code[8].iter().map(|&x|decode(x)).collect();
 let raw=fs::read_to_string(&args[1]).unwrap();let mut tasks:BTreeMap<(u32,u32),Vec<(u32,u32)>>=BTreeMap::new();let mut adj=vec![];
 for l in raw.lines(){
  let t:Vec<u32>=l.split_whitespace().map(|x|x.parse().unwrap()).collect();
  if t[0]==0{tasks.entry((t[2],t[3])).or_default().push((t[1],t[4]));}
  else{adj.push((t[1],t[2]));}
 }
 // mode0 input: 0 A Q E B; result A Q E B mass
 // mode1 input: 1 vertical_left_pair vertical_right_pair
 let mut out=BufWriter::new(fs::File::create(&args[2]).unwrap());
 let mut buf=vec![];let mut total=0;
 for ((q,e),vv) in &tasks{
  let qd=digits(*q);let ed=digits(*e);let mut dp=vec![INF;states.len()];dp[0]=0;
  for j in 0..8{step(&mut dp,&mut buf,&map,qd[j],bottom(&qd,&ed,j,0));}
  for &(a,b) in vv{
   let ad=digits(a);let bd=digits(b);
   let mut best=INF;
   if ad[8]==qd[8]&&ad[7]>=bottom(&qd,&ed,8,bd[8]){
    for (&v,(w,r)) in dp.iter().zip(&states){
     if v>=best{continue}
     if (0..8).all(|i|r[i]<=ad[i]&&w[i]+ad[i]+bd[i]+if i>0{ad[i-1]}else{0}+ad[i+1]>=2){
      best=v;
     }
    }
   }
   if best<INF{best+= (ad[..8].iter().sum::<usize>()+qd.iter().sum::<usize>())as u16}
   writeln!(out,"0 {a} {q} {e} {b} {best}").unwrap();total+=1;
  }
 }
 for &(a,b) in &adj{
  let mut q=digits(a/19683).to_vec();q.extend(digits(b/19683).into_iter().rev());
  let mut g=digits(a%19683).to_vec();g.extend(digits(b%19683).into_iter().rev());
  let mut dp=vec![INF;states.len()];dp[0]=0;
  for j in 0..18{step(&mut dp,&mut buf,&map,q[j],bottom(&q,&g,j,0));}
  let best=dp.iter().zip(&states).filter(|(_,(_,r))|r.iter().all(|&x|x==0)).map(|(&v,_)|v).min().unwrap();
  let best=if best<INF{best+q.iter().sum::<usize>()as u16}else{INF};
  writeln!(out,"1 {a} {b} {best}").unwrap();total+=1;
 }
 out.flush().unwrap();println!("CONDITIONAL DP {} groups {} cases",tasks.len(),total);
}
