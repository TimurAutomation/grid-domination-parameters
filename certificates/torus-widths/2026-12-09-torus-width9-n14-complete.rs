// Complete abstract zero DAG and length14, budget1 root return. Uses exact
// prior potential, full 53 symbols; no low-mask restriction.
use std::collections::{VecDeque,HashMap,HashSet};
const K:usize=53;const L:usize=46;const N:usize=K*K*K*K;const FULL:u16=511;const Z:usize=19683;
fn dec(mut u:usize)->[usize;4]{let d=u%K;u/=K;let c=u%K;u/=K;let b=u%K;[u/K,b,c,d]}
fn enc(a:[usize;4])->usize{((a[0]*K+a[1])*K+a[2])*K+a[3]}
fn sig(dx:usize,x:u16)->u64{let mut z=0;for i in 0..9{let mut s=0;for j in 0..9{if x>>j&1!=0{let a=(i as i32-j as i32).abs()as usize;s+=3usize.saturating_sub(dx+a.min(9-a)).min(2);}}z|=(s as u64)<<(6*i);}z}
fn deficit(s:u64)->usize{let mut z=0;for i in (0..9).rev(){z=z*3+2usize.saturating_sub(((s>>(6*i))&63)as usize);}z}
struct Graph{p:Vec<i16>,mask:Vec<u16>,w:Vec<i16>,s:[[u64;512];3],need:Vec<Vec<u8>>,hi:u64,tw:u64}
impl Graph{
fn legal(&self,a:[usize;5])->bool{let [x,y,z,t,u]=a;
 if self.w[x]+4*self.w[y]+8*self.w[z]+4*self.w[t]+self.w[u]<18{return false;}
 let sum=self.s[2][self.mask[x]as usize]+self.s[1][self.mask[y]as usize]+self.s[0][self.mask[z]as usize]+self.s[1][self.mask[t]as usize]+self.s[2][self.mask[u]as usize];
 if (((sum|self.hi)-self.tw)&self.hi)!=self.hi{return false;}
 let hs:Vec<usize>=a.iter().enumerate().filter(|(_,v)|**v>=L).map(|(i,_)|i).collect();
 if hs.len()==1{let j=hs[0];let dx=(j as i32-2).unsigned_abs()as usize;if self.need[dx][deficit(sum-self.s[dx][511])]as i16>self.w[a[j]]{return false;}}
 true
}
fn rc(&self,u:usize,v:usize)->i16{5*self.w[dec(u)[2]]-6+self.p[u]-self.p[v]}
}
fn main(){
 let bytes=std::fs::read("width9-pinned-potential.bin").unwrap();assert_eq!(bytes.len(),2*N);
 let p:Vec<i16>=bytes.chunks_exact(2).map(|a|i16::from_le_bytes([a[0],a[1]])).collect();
 let mut mask:Vec<u16>=(0..=FULL).filter(|x|x.count_ones()<=2).collect();let mut w:Vec<i16>=mask.iter().map(|x|x.count_ones()as i16).collect();for k in 3..=9{mask.push(FULL);w.push(k);}assert_eq!(mask.len(),K);
 let mut s=[[0u64;512];3];for dx in 0..3{for m in 0..512{s[dx][m]=sig(dx,m as u16);}}
 let mut hi=0u64;let mut tw=0u64;for i in 0..9{hi|=32u64<<(6*i);tw|=2u64<<(6*i);}
 let mut need=vec![vec![99u8;Z];3];for dx in 0..3{for m in 0..512{let mut z=0;for i in (0..9).rev(){z=z*3+(((s[dx][m]>>(6*i))&63)as usize).min(2);}need[dx][z]=need[dx][z].min((m as u16).count_ones()as u8);}let mut stride=1;for _ in 0..9{for z in (0..Z).rev(){if (z/stride)%3<2{need[dx][z]=need[dx][z].min(need[dx][z+stride]);}}stride*=3;}}
 let g=Graph{p,mask,w,s,need,hi,tw};
 let core:HashSet<usize>=std::fs::read_to_string("width9-pinned-core.txt").unwrap().lines().map(|l|l.split_whitespace().next().unwrap().parse().unwrap()).collect();assert_eq!(core.len(),288);
 let mut iscore=vec![false;N];for &u in &core{iscore[u]=true;}
 // Full noncore zero graph. Longest zero path from topological recurrence.
 let mut off=Vec::with_capacity(N+1);let mut edges:Vec<u32>=Vec::with_capacity(15671848);let mut indeg=vec![0u32;N];let mut all=0u64;
 for u in 0..N{off.push(edges.len()as u32);let[a,b,c,d]=dec(u);let cost=5*g.w[c]-6;for e in 0..K{let v=enc([b,c,d,e]);if cost+g.p[u]-g.p[v]!=0{continue;}if !g.legal([a,b,c,d,e]){continue;}all+=1;if !iscore[u]&&!iscore[v]{edges.push(v as u32);indeg[v]+=1;}}}
 off.push(edges.len()as u32);assert_eq!(all,15671848);
 let mut Q=VecDeque::new();for u in 0..N{if !iscore[u]&&indeg[u]==0{Q.push_back(u);}}
 let mut dp=vec![0u32;N];let mut topo=Vec::with_capacity(N-core.len());let mut nseen=0;let mut maxpath=0;
 while let Some(u)=Q.pop_front(){nseen+=1;topo.push(u as u32);for &v in &edges[off[u]as usize..off[u+1]as usize]{let v=v as usize;dp[v]=dp[v].max(dp[u]+1);maxpath=maxpath.max(dp[v]);indeg[v]-=1;if indeg[v]==0{Q.push_back(v);}}}
 assert_eq!(nseen,N-core.len());println!("noncore longest zero path {} edges {} vertices {}",maxpath,edges.len(),nseen);
 // Complete noncore positive-edge + length13 zero-return census.
 let mut down=vec![0u32;N];for &u in topo.iter().rev(){let u=u as usize;for &v in &edges[off[u]as usize..off[u+1]as usize]{down[u]=down[u].max(down[v as usize]+1);}}
 let mut candidates=0u64;let mut root_candidates=0u64;let mut visits=0u64;let mut noncore_words=HashSet::new();
 fn walk(u:usize,target:usize,left:usize,off:&[u32],edges:&[u32],down:&[u32],path:&mut Vec<usize>,out:&mut HashSet<Vec<usize>>,visits:&mut u64){
  *visits+=1;if left==0{if u==target{let w=path.iter().map(|x|dec(*x)[0]).collect::<Vec<_>>();assert_eq!(w.len(),14);out.insert(w);}return;}
  if down[u]<left as u32{return;}
  for &v in &edges[off[u]as usize..off[u+1]as usize]{let v=v as usize;if left==1&&v!=target{continue;}if left>1{path.push(v);}walk(v,target,left-1,off,edges,down,path,out,visits);if left>1{path.pop();}}
 }
 for u in 0..N{if iscore[u]||dp[u]<13{continue;}let[a,b,c,d]=dec(u);
  for e in 0..K{let v=enc([b,c,d,e]);if iscore[v]||down[v]<13||g.rc(u,v)!=1||!g.legal([a,b,c,d,e]){continue;}candidates+=1;
   // One positive edge u->v, followed by thirteen zero edges returning to u.
   let mut path=vec![u,v];walk(v,u,13,&off,&edges,&down,&mut path,&mut noncore_words,&mut visits);
   assert!(visits<100000000,"bounded census; no conclusion");
  }
 }
 println!("noncore candidate positive edges {} visits {} words {}",candidates,visits,noncore_words.len());
 drop(edges);drop(off);drop(dp);drop(indeg);drop(down);drop(topo);
 // All core states under one common row dihedral action; no independent
 // rotations across a word. Cost telescopes under any row automorphism.
 let mut reps=Vec::new();let mut seen=HashSet::new();let mut cv:Vec<usize>=core.iter().copied().collect();cv.sort_unstable();
 for u in cv{if seen.contains(&u){continue;}reps.push(u);let a=dec(u);assert!(a.iter().all(|x|*x<L));for k in 0..9{for sign in [-1,1]{let v=enc(a.map(|x|{let old=g.mask[x];let mut new=0u16;for i in 0..9{if old>>i&1!=0{let r=(k as i32+sign*i as i32).rem_euclid(9);new|=1<<r;}}g.mask[..L].iter().position(|y|*y==new).unwrap()}));assert!(core.contains(&v));seen.insert(v);}}}
 assert_eq!(seen,core);println!("root symmetry representatives {}",reps.len());
 let mut ret=HashSet::new();let mut cnt=Vec::new();
 for root in reps.iter().copied(){let mut dist=HashMap::new();dist.insert(root,0u8);let mut q:[VecDeque<usize>;2]=std::array::from_fn(|_|VecDeque::new());q[0].push_back(root);
  for k in 0..2{while let Some(v)=q[k].pop_front(){if dist[&v]as usize!=k{continue;}let[b,c,d,e]=dec(v);for a in 0..K{let u=enc([a,b,c,d]);let r=g.rc(u,v);if r<0||k+r as usize>1||!g.legal([a,b,c,d,e]){continue;}let t=(k+r as usize)as u8;if t<*dist.get(&u).unwrap_or(&2){dist.insert(u,t);q[t as usize].push_back(u);}}}}
  let mut layers:Vec<HashMap<(usize,u8),(usize,u8)>>=Vec::new();let mut first=HashMap::new();first.insert((root,0),(root,0));layers.push(first);
  for _ in 1..=14{let mut next=HashMap::new();for (&(u,k),_) in layers.last().unwrap(){let[a,b,c,d]=dec(u);for e in 0..K{let v=enc([b,c,d,e]);let r=g.rc(u,v);if r<0||k as i16+r>1||!g.legal([a,b,c,d,e]){continue;}let t=k+r as u8;if t+*dist.get(&v).unwrap_or(&2)>1{continue;}next.entry((v,t)).or_insert((u,k));}}layers.push(next);}
  cnt.push(layers.iter().map(|x|x.len()).sum::<usize>());
  // Enumerate all actual projected paths, not just the first predecessor.
  fn rec(g:&Graph,root:usize,u:usize,c:u8,l:usize,layers:&[HashMap<(usize,u8),(usize,u8)>],path:&mut Vec<usize>,out:&mut HashSet<Vec<usize>>){
   if l==0{if u==root&&c==0{let mut w=path.iter().map(|x|dec(*x)[0]).collect::<Vec<_>>();w.reverse();assert_eq!(w.len(),14);out.insert(w);}return;}
   let[b,cc,d,e]=dec(u);for a in 0..K{let v=enc([a,b,cc,d]);let r=g.rc(v,u);if r<0||r>c as i16||!g.legal([a,b,cc,d,e]){continue;}let t=c-r as u8;if !layers[l-1].contains_key(&(v,t)){continue;}path.push(v);rec(g,root,v,t,l-1,layers,path,out);path.pop();}
  }
  if layers[14].contains_key(&(root,1)){rec(&g,root,root,1,14,&layers,&mut Vec::new(),&mut ret);}
 }
 println!("root return witnesses {} layers {:?}",ret.len(),cnt);
 let mut ret:Vec<Vec<usize>>=ret.into_iter().collect();ret.sort();let mut nc:Vec<Vec<usize>>=noncore_words.into_iter().collect();nc.sort();
 let result=format!("{{\"noncore_longest_zero_path\":{},\"noncore_zero_vertices\":{},\"root_reps\":{},\"layer_state_counts\":{:?},\"abstract_root_words\":{:?},\"abstract_noncore_words\":{:?},\"noncore_candidates\":{},\"noncore_visits\":{}}}",maxpath,nseen,reps.len(),cnt,ret,nc,candidates,visits);
 std::fs::write("torus-width9-n14-complete.json",result).unwrap();
}
