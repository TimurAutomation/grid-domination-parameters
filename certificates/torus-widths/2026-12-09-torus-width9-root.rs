// Positive original low-mask paths at all finite residual lengths; exact
// prior potential used to prune. No negative conclusion from low-only domain.
use std::collections::{VecDeque,HashMap};
const K:usize=53;const L:usize=46;const N:usize=K*K*K*K;
fn dec(mut u:usize)->[usize;4]{let d=u%K;u/=K;let c=u%K;u/=K;let b=u%K;[u/K,b,c,d]}
fn main(){
 let bytes=std::fs::read("width9-pinned-potential.bin").unwrap();let p:Vec<i16>=bytes.chunks_exact(2).map(|a|i16::from_le_bytes([a[0],a[1]])).collect();assert_eq!(p.len(),N);
 let m:Vec<u16>=(0..512u16).filter(|x|x.count_ones()<=2).collect();assert_eq!(m.len(),L);
 let w:Vec<i16>=m.iter().map(|x|x.count_ones()as i16).collect();
 let mut s=[[0u64;L];3];for dx in 0..3{for a in 0..L{for i in 0..9{let mut t=0;for j in 0..9{if m[a]>>j&1!=0{let d=(i as i32-j as i32).abs()as usize;t+=3usize.saturating_sub(dx+d.min(9-d)).min(2);}}s[dx][a]|=(t as u64)<<(6*i);}}}
 let mut hi=0u64;let mut tw=0u64;for i in 0..9{hi|=32u64<<(6*i);tw|=2u64<<(6*i);}
 let good=|v:u64|(((v|hi)-tw)&hi)==hi;
 let root=[8u16,128,34,0].iter().fold(0usize,|u,x|u*K+m.iter().position(|y|y==x).unwrap());
 let mut dist=vec![5u8;N];dist[root]=0;let mut Q:[VecDeque<usize>;5]=std::array::from_fn(|_|VecDeque::new());Q[0].push_back(root);
 for k in 0..5{while let Some(v)=Q[k].pop_front(){if dist[v]as usize!=k{continue;}let[b,c,d,e]=dec(v);let base=s[1][b]+s[0][c]+s[1][d]+s[2][e];
  for a in 0..L{let u=((a*K+b)*K+c)*K+d;let r=5*w[c]-6+p[u]-p[v];if r<0||k+r as usize>4{continue;}if !good(base+s[2][a]){continue;}assert!(r>=0);let q=k+r as usize;if q<dist[u]as usize{dist[u]=q as u8;Q[q].push_back(u);}}
 }}
 let count=dist.iter().filter(|x|**x<=4).count();println!("root return states {}",count);
 // Layered DP: cost accumulated, state, exact length; retain actual predecessor.
 let mut layers:Vec<HashMap<(usize,u8),(usize,u8)>>=Vec::new();let mut first=HashMap::new();first.insert((root,0),(root,0));layers.push(first);
 let mut results=Vec::new();
 for n in 1..=32{let mut next=HashMap::new();for (&(u,k),_) in layers.last().unwrap(){let[a,b,c,d]=dec(u);let base=s[2][a]+s[1][b]+s[0][c]+s[1][d];for e in 0..L{let v=((b*K+c)*K+d)*K+e;let r=5*w[c]-6+p[u]-p[v];if r<0||k as i16+r>4{continue;}let q=k+r as u8;if q+dist[v]>4||!good(base+s[2][e]){continue;}next.entry((v,q)).or_insert((u,k));}}
  layers.push(next);
  let cost=((5-6*n%5)%5)as u8;
  if n>=5&&layers[n].contains_key(&(root,cost)){let mut u=root;let mut c=cost;let mut word=Vec::new();for l in (1..=n).rev(){let (v,k)=layers[l][&(u,c)];word.push(m[dec(v)[0]]);u=v;c=k;}word.reverse();assert_eq!(u,root);assert_eq!(c,0);results.push((n,word));}
  println!("length {} states {} exact root {}",n,layers[n].len(),layers[n].contains_key(&(root,cost)));
  assert!(layers.iter().map(|x|x.len()).sum::<usize>()<4000000,"bounded memory; no negative conclusion");
 }
 let mut out=String::new();for (i,(n,w))in results.iter().enumerate(){if i>0{out.push(',');}out.push_str(&format!("{{\"n\":{},\"word\":{:?}}}",n,w));}
 std::fs::write("torus-width9-root-witnesses.json",format!("[{}]",out)).unwrap();
}
