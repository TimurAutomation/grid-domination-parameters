// Reuse frozen potential. Complete zero-edge graph and exact cyclic SCCs.
use std::collections::VecDeque;
use std::io::{BufWriter,Write};
const K:usize=53;const LOW:usize=46;const N:usize=K*K*K*K;const FULL:u16=511;const Z:usize=19683;
fn dec(mut u:usize)->[usize;4]{let d=u%K;u/=K;let c=u%K;u/=K;let b=u%K;[u/K,b,c,d]}
fn sig(dx:usize,x:u16)->u64{let mut z=0;for i in 0..9{let mut s=0;for j in 0..9{if x>>j&1!=0{let a=(i as i32-j as i32).abs()as usize;s+=3usize.saturating_sub(dx+a.min(9-a)).min(2);}}z|=(s as u64)<<(6*i);}z}
fn deficit(s:u64)->usize{let mut z=0;for i in (0..9).rev(){z=z*3+2usize.saturating_sub(((s>>(6*i))&63)as usize);}z}
fn main(){
 let bytes=std::fs::read("width9-pinned-potential.bin").unwrap();assert_eq!(bytes.len(),2*N);
 let p:Vec<i16>=bytes.chunks_exact(2).map(|a|i16::from_le_bytes([a[0],a[1]])).collect();
 let mut mask:Vec<u16>=(0..=FULL).filter(|x|x.count_ones()<=2).collect();let mut w:Vec<usize>=mask.iter().map(|x|x.count_ones()as usize).collect();for k in 3..=9{mask.push(FULL);w.push(k);}assert_eq!(mask.len(),K);
 let mut s=[[0u64;512];3];for dx in 0..3{for m in 0..512{s[dx][m]=sig(dx,m as u16);}}
 let mut high=0u64;let mut tw=0u64;for i in 0..9{high|=32u64<<(6*i);tw|=2u64<<(6*i);}
 let mut need=vec![vec![99u8;Z];3];for dx in 0..3{for m in 0..512{let mut z=0;for i in (0..9).rev(){z=z*3+(((s[dx][m]>>(6*i))&63)as usize).min(2);}need[dx][z]=need[dx][z].min((m as u16).count_ones()as u8);}let mut stride=1;for _ in 0..9{for z in (0..Z).rev(){if (z/stride)%3<2{need[dx][z]=need[dx][z].min(need[dx][z+stride]);}}stride*=3;}}
 // Forward CSR, only zero reduced cost edges.
 let mut off=Vec::with_capacity(N+1);let mut edge:Vec<u32>=Vec::with_capacity(15671848);let mut indeg=vec![0u32;N];
 for u in 0..N{off.push(edge.len()as u32);let [a,b,c,d]=dec(u);let ct=w[a]+4*w[b]+8*w[c]+4*w[d];let base=s[2][mask[a]as usize]+s[1][mask[b]as usize]+s[0][mask[c]as usize]+s[1][mask[d]as usize];let h=(a>=LOW)as usize+(b>=LOW)as usize+(c>=LOW)as usize+(d>=LOW)as usize;
  let cost=5*w[c]as i16-6;for e in 0..K{let v=((b*K+c)*K+d)*K+e;if cost+p[u]-p[v]!=0||ct+w[e]<18{continue;}let t=base+s[2][mask[e]as usize];if (((t|high)-tw)&high)!=high{continue;}if h+(e>=LOW)as usize==1{let(j,dx)=if a>=LOW{(a,2)}else if b>=LOW{(b,1)}else if c>=LOW{(c,0)}else if d>=LOW{(d,1)}else{(e,2)};if need[dx][deficit(t-s[dx][FULL as usize])]as usize>w[j]{continue;}}
   edge.push(v as u32);indeg[v]+=1;
  }
 }
 off.push(edge.len()as u32);assert_eq!(edge.len(),15671848);
 let mut roff=Vec::with_capacity(N+1);let mut t=0u32;for &v in &indeg{roff.push(t);t+=v;}roff.push(t);assert_eq!(t as usize,edge.len());
 let mut ptr=roff[..N].to_vec();let mut rev=vec![0u32;edge.len()];for u in 0..N{for &v in &edge[off[u]as usize..off[u+1]as usize]{let j=v as usize;rev[ptr[j]as usize]=u as u32;ptr[j]+=1;}}drop(ptr);
 // Remove sources/sinks iteratively; all closed walks survive.
 let mut outdeg:Vec<u32>=(0..N).map(|i|off[i+1]-off[i]).collect();let mut alive=vec![true;N];let mut q=VecDeque::new();for u in 0..N{if indeg[u]==0||outdeg[u]==0{alive[u]=false;q.push_back(u);}}
 while let Some(u)=q.pop_front(){for &v in &edge[off[u]as usize..off[u+1]as usize]{let v=v as usize;if alive[v]{indeg[v]-=1;if indeg[v]==0{alive[v]=false;q.push_back(v);}}}for &v in &rev[roff[u]as usize..roff[u+1]as usize]{let v=v as usize;if alive[v]{outdeg[v]-=1;if outdeg[v]==0{alive[v]=false;q.push_back(v);}}}}
 let core=alive.iter().filter(|x|**x).count();println!("zero core {}",core);assert!(core<=2000000,"bounded output; no conclusion");
 // Persist complete remaining graph for independent SCC analysis; zero cycles cannot leave it.
 let mut file=BufWriter::new(std::fs::File::create("torus-width9-zero-core.txt").unwrap());
 for u in 0..N{if alive[u]{write!(file,"{}",u).unwrap();for &v in &edge[off[u]as usize..off[u+1]as usize]{if alive[v as usize]{write!(file," {}",v).unwrap();}}writeln!(file).unwrap();}}
 file.flush().unwrap();
}
