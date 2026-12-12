// Exact all-length C9 lower. 46 literal masks of size<=2 and 7 count-preserving
// wildcards. Single wildcard checked by complete original receiver image.
use std::collections::VecDeque;
use std::io::{BufWriter,Write};
const K:usize=53; const LOW:usize=46; const N:usize=K*K*K*K;
const FULL:u16=511; const Z:usize=19683;
fn rot(x:u16,k:usize)->u16 { ((x<<k)|(x>>(9-k)))&FULL }
fn dec(mut u:usize)->[usize;4] { let d=u%K;u/=K;let c=u%K;u/=K;let b=u%K;[u/K,b,c,d] }
fn sig(dx:usize,x:u16)->u64 {
    let mut z=0u64;
    for i in 0..9 {let mut s=0;for j in 0..9 {if (x>>j)&1!=0 {let d=(i as i32-j as i32).abs() as usize;let dist=dx+d.min(9-d);s+=3usize.saturating_sub(dist).min(2);}} z|=(s as u64)<<(6*i);}
    z
}
fn deficit(s:u64)->usize {let mut z=0;for i in (0..9).rev(){z=3*z+2usize.saturating_sub(((s>>(6*i))&63)as usize);}z}
fn main(){
 let mut mask:Vec<u16>=(0..=FULL).filter(|x|x.count_ones()<=2).collect();
 let mut weight:Vec<usize>=mask.iter().map(|x|x.count_ones() as usize).collect();
 assert_eq!(mask.len(),LOW);
 for k in 3..=9 {mask.push(FULL);weight.push(k);}
 assert_eq!(mask.len(),K);
 let mut signals=[[0u64;512];3];for dx in 0..3{for m in 0..512{signals[dx][m]=sig(dx,m as u16);}}
 let mut high=0u64;let mut tw=0u64;for i in 0..9{high|=32u64<<(6*i);tw|=2u64<<(6*i);}
 // Produce min-size table via direct enumeration over all 512 literal column masks.
 let mut need=vec![vec![99u8;Z];3];
 for z in 0..Z {let mut x=z;let mut v=0u64;for i in 0..9{v|=((x%3)as u64)<<(6*i);x/=3;}
  for dx in 0..3{for m in 0..512 {if (((signals[dx][m]|high)-v)&high)==high {need[dx][z]=need[dx][z].min((m as u16).count_ones() as u8);}}}
 }
 // Independent table via literal capped signal histogram + ternary downward minima.
 let mut need2=vec![vec![99u8;Z];3];
 for dx in 0..3{for m in 0..512{let mut z=0;for i in (0..9).rev(){z=z*3+(((signals[dx][m]>>(6*i))&63)as usize).min(2);}need2[dx][z]=need2[dx][z].min((m as u16).count_ones() as u8);}
  let mut stride=1;for _ in 0..9{for z in (0..Z).rev(){if (z/stride)%3<2{need2[dx][z]=need2[dx][z].min(need2[dx][z+stride]);}}stride*=3;}
 }
 assert_eq!(need,need2);
 let r1:Vec<u16>=mask.iter().map(|x|rot(*x,1)).collect();let rm1:Vec<u16>=mask.iter().map(|x|rot(*x,8)).collect();
 let r2:Vec<u16>=mask.iter().map(|x|rot(*x,2)).collect();let rm2:Vec<u16>=mask.iter().map(|x|rot(*x,7)).collect();
 let ee:Vec<Vec<usize>>=(0..=FULL).map(|q|(0..K).filter(|&e|mask[e]&q==q).collect()).collect();
 let mut p=vec![0i16;N];let mut queued=vec![true;N];let mut queue:VecDeque<usize>=(0..N).collect();let mut updates=0u64;
 while let Some(u)=queue.pop_front(){queued[u]=false;let [a,b,c,d]=dec(u);
  let strong=mask[c]|r1[c]|rm1[c]|mask[b]|mask[d];let(mut one,mut two)=(0u16,0u16);
  for x in [mask[a],r1[b],rm1[b],r1[d],rm1[d],r2[c],rm2[c]]{two|=one&x;one|=x;}
  let req=FULL&!(strong|two);if req&!one!=0{continue;}
  let cost=5*weight[c] as i16-6;let h=(a>=LOW)as usize+(b>=LOW)as usize+(c>=LOW)as usize+(d>=LOW)as usize;
  let base=(if a<LOW{signals[2][mask[a]as usize]}else{0})+(if b<LOW{signals[1][mask[b]as usize]}else{0})+(if c<LOW{signals[0][mask[c]as usize]}else{0})+(if d<LOW{signals[1][mask[d]as usize]}else{0});
  let ct=weight[a]+4*weight[b]+8*weight[c]+4*weight[d];
  for &e in &ee[req as usize]{if ct+weight[e]<18{continue;}
   if h+(e>=LOW)as usize==1{let s=base+if e<LOW{signals[2][mask[e]as usize]}else{0};
    let (j,dx)=if a>=LOW{(a,2)}else if b>=LOW{(b,1)}else if c>=LOW{(c,0)}else if d>=LOW{(d,1)}else{(e,2)};
    if need[dx][deficit(s)] as usize>weight[j]{continue;}
   }
   let v=((b*K+c)*K+d)*K+e;
   if p[v]>p[u]+cost{let q=p[u]+cost;assert!(q>=-200,"diagnostic cap; no proof");p[v]=q;updates+=1;if !queued[v]{queued[v]=true;if queue.front().map_or(false,|&j|q<p[j]){queue.push_front(v);}else{queue.push_back(v);}}}
  }
 }
 // Freeze exact potential; independent complete replay of all 53^5 tuples,
 // using literal packed signal sums, not the producer's strong/once/twice test.
 let mut f=BufWriter::new(std::fs::File::create("torus-width9-refined-potential.bin").unwrap());
 for x in &p{f.write_all(&x.to_le_bytes()).unwrap();}f.flush().unwrap();drop(f);
 let bytes=std::fs::read("torus-width9-refined-potential.bin").unwrap();
 let p:Vec<i16>=bytes.chunks_exact(2).map(|x|i16::from_le_bytes([x[0],x[1]])).collect();assert_eq!(p.len(),N);
 let mut legal=0u64;let mut by_h=[0u64;6];let mut budget=[0u64;5];
 for u in 0..N {let [a,b,c,d]=dec(u);
  let ct=weight[a]+4*weight[b]+8*weight[c]+4*weight[d];
  let base=signals[2][mask[a]as usize]+signals[1][mask[b]as usize]+signals[0][mask[c]as usize]+signals[1][mask[d]as usize];
  let h=(a>=LOW)as usize+(b>=LOW)as usize+(c>=LOW)as usize+(d>=LOW)as usize;
  let cost=5*weight[c]as i16-6;
  for e in 0..K {
   if ct+weight[e]<18{continue;}
   let s=base+signals[2][mask[e]as usize];if (((s|high)-tw)&high)!=high{continue;}
   let h2=h+(e>=LOW)as usize;
   if h2==1{
    let (j,dx)=if a>=LOW{(a,2)}else if b>=LOW{(b,1)}else if c>=LOW{(c,0)}else if d>=LOW{(d,1)}else{(e,2)};
    let residual=s-signals[dx][FULL as usize];
    if need2[dx][deficit(residual)] as usize>weight[j]{continue;}
   }
   let v=((b*K+c)*K+d)*K+e;let r=cost+p[u]-p[v];assert!(r>=0,"violating edge {u} {v} {r}");
   legal+=1;by_h[h2]+=1;if r<5{budget[r as usize]+=1;}
  }
 }
 let min=*p.iter().min().unwrap();let max=*p.iter().max().unwrap();assert_eq!(max,0);
 println!("{{\"states\":{},\"tuples\":{},\"legal\":{},\"by_wildcards\":{:?},\"reduced_cost_counts_0_4\":{:?},\"potential_range\":[{},{}],\"updates\":{}}}",N,N as u64*K as u64,legal,by_h,budget,min,max,updates);
}
