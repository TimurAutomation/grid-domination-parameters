// Exact full physical deficit frontier with safe backward strip bounds.
// All states are actual full-width partial columns; two extra residuals retain the
// omitted inward neighbor at the two depth-nine interfaces. No independent state merge.
use std::{collections::{HashMap,VecDeque},hash::{Hasher,BuildHasherDefault},env,fs::File,io::{Write,BufWriter},time::Instant};
const W:[usize;6]=[0,0,0,1,1,2];
const R:[usize;6]=[0,1,2,0,1,0];
const M:usize=9;
const INF:i32=1_000_000_000;
const LIMIT:usize=5_000_000; // Resource guard: UNKNOWN, never mathematical exclusion.
fn dig(w:usize,r:usize)->usize{assert!(w+r<=2);[0,3,5][w]+r}
fn sub(a:usize,b:usize)->usize{a.saturating_sub(b)}
fn pow6(n:usize)->u64{6u64.pow(n as u32)}
fn enumerate(m:usize)->Vec<Vec<u32>>{
 fn dfs(m:usize,c:u32,last:usize,prev_w:usize,i:usize,rows:&mut [Vec<u32>]){
  rows[i].push(c);if i==m{return}
  for x in 0..6{
   if i>0&&R[last]>sub(2,W[last]+prev_w+W[x]){continue}
   if R[x]>sub(2,W[x]+if i>0{W[last]}else{0}){continue}
   dfs(m,c*6+x as u32,x,if i>0{W[last]}else{0},i+1,rows);
  }
 }
 let mut rows=vec![Vec::new();m+1];dfs(m,0,0,0,0,&mut rows);rows
}
#[derive(Clone,Copy)] struct Old{suffix:usize,w:usize,r:usize}
struct Maps{len:Vec<usize>,append:Vec<Vec<[u32;9]>>,pay:Vec<Vec<[i32;9]>>,remove:Vec<Vec<Old>>,weight:Vec<i32>,ghost:usize}
fn maps(code:&[Vec<u32>],weight:Vec<i32>,scale:i32,ghost:usize,outer:usize)->Maps{
 let len:Vec<usize>=code.iter().map(|x|x.len()).collect();
 let mut append=Vec::new();let mut pay=Vec::new();let mut remove=vec![Vec::new()];
 for i in 0..M{
  let mut map=vec![[0u32;9];len[i]];let mut ch=vec![[0i32;9];len[i]];
  for b in 0..3{for c in 0..3{
   let mut j=0;
   for (k,&a) in code[i].iter().enumerate(){
    let (a1,prevw)=if i==0{(0,0)}else{let x=(a%6)as usize;(a-a%6+dig(W[x],sub(R[x],c))as u32,W[x])};
    let v=a1*6+dig(c,sub(2,c+b+prevw))as u32;
    while j<len[i+1]&&code[i+1][j]<v{j+=1}
    assert!(j<len[i+1]&&code[i+1][j]==v);map[k][b*3+c]=j as u32;
    ch[k][b*3+c]=weight[i]*sub(c+b+prevw,2)as i32
      +if i>0{weight[i-1]*sub(c,R[(a%6)as usize])as i32}else{0}
      +if i==outer{scale*c as i32}else{0};
   }
  }}
  append.push(map);pay.push(ch);
 }
 for s in 1..=M{
  let p=pow6(s-1)as u32;let mut prev=6;let mut j=0;let mut map=Vec::with_capacity(len[s]);
  for &a in &code[s]{
   let x=(a/p)as usize;let v=a%p;if x!=prev{j=0;prev=x}
   while j<len[s-1]&&code[s-1][j]<v{j+=1}
   assert!(j<len[s-1]&&code[s-1][j]==v);
   map.push(Old{suffix:j,w:W[x],r:R[x]});
  }
  remove.push(map);
 }
 Maps{len,append,pay,remove,weight,ghost}
}
// Reverse min-plus column split. Includes twice the actual relaxed local charge.
fn rev_step(dst:&[i32],i:usize,map:&Maps,src:&mut Vec<i32>){
 let t=M-i;let old=&map.remove[t];let tail=map.len[t-1];
 src.resize(map.len[i]*old.len(),INF);
 for (k,a) in map.append[i].iter().enumerate(){
  let base=a.map(|j|j as usize*tail);
  for (j,o) in old.iter().enumerate(){
   let b=o.w*3;let mut best=INF;
   for c in (if i==map.ghost{0}else{o.r})..3{
    let z=dst[base[b+c]+o.suffix];if z==INF{continue}
    let cost=map.pay[i][k][b+c]+map.weight[i]*sub(c,o.r)as i32;
    best=best.min(z+2*cost);
   }
   src[k*old.len()+j]=best;
  }
 }
}
fn reverse(dst:&[i32],map:&Maps,shift:i32,buf:&mut Vec<i32>,aux:&mut Vec<i32>){
 buf.clear();buf.extend(dst.iter().map(|&x|if x==INF{x}else{x+shift}));
 for i in (0..M).rev(){rev_step(buf,i,map,aux);std::mem::swap(buf,aux);}
}
fn reverse_code(mut c:u32)->u32{let mut b=0;for _ in 0..M{b=b*6+c%6;c/=6;}b}
fn split_tables(g:&[Vec<i32>],map:&Maps,scale:i32)->Vec<Vec<Vec<i16>>>{
 let mut all=Vec::new();
 for r in 0..5{
  let mut v=vec![Vec::new();M+1];v[M]=g[(r+1)%5].iter().map(|&x|x-2*scale).collect();
  for i in (0..M).rev(){let (a,b)=v.split_at_mut(i+1);rev_step(&b[0],i,map,&mut a[i]);}
  assert!(v[0].iter().zip(&g[r]).all(|(&x,&y)|x>=y));
  all.push(v.into_iter().map(|x|x.into_iter().map(|z|i16::try_from(z).expect("BOUND_REPRESENTATION_GUARD")).collect()).collect());
 }
 all
}
fn upper_waste(m:usize,r:usize)->i32{
 let x=2*(m+1)*r+2*m;
 (2*m-x%5-5*usize::from(m%5==4&&r==4))as i32-5
}
struct Bounds{
 scale:i32,m:usize,rank:Vec<Vec<u32>>,top:Vec<Vec<Vec<i16>>>,bot:Vec<Vec<Vec<i16>>>,
 gt:Vec<Vec<i32>>,gb:Vec<Vec<i32>>,p:Vec<u64>
}
impl Bounds{
 fn new(m:usize,scale:i32,w:Vec<i32>,file:&mut BufWriter<File>)->Self{
  let code=enumerate(M);assert_eq!(code[M].len(),450410);
  let rank:Vec<Vec<u32>>=code.iter().enumerate().map(|(i,a)|{
   let mut r=vec![u32::MAX;pow6(i)as usize];for (j,&x) in a.iter().enumerate(){r[x as usize]=j as u32;}r
  }).collect();
  let topmap=maps(&code,w.clone(),scale,8,0);
  let mut wb=w.clone();wb.reverse();let botmap=maps(&code,wb,scale,0,8);
  let term:Vec<i32>=code[M].iter().map(|&c|{
   let mut b=c;let mut pay=0;
   for i in (0..M).rev(){let x=(b%6)as usize;b/=6;if i<8&&R[x]!=0{return INF}pay+=2*w[i]*W[x]as i32;}
   pay
  }).collect();
  let mut gt:Vec<Vec<i32>>=(0..5).map(|r|term.iter().map(|&x|if x==INF{x}else{x-scale*upper_waste(m,r)}).collect()).collect();
  let mut a=Vec::new();let mut b=Vec::new();let mut rounds=0;
  loop{
   rounds+=1;let mut changed=0usize;
   for r in (0..5).rev(){
    reverse(&gt[(r+1)%5],&topmap,-2*scale,&mut a,&mut b);
    for (x,y) in a.iter().zip(&mut gt[r]){if *x<*y{*y=*x;changed+=1;}}
   }
   if rounds<=3||rounds%10==0{println!("BACKWARD {m} round {rounds} changed {changed}");}
   if changed==0{break}
   assert!(rounds<2000,"BACKWARD_RESOURCE_GUARD");
  }
  assert!(gt.iter().flatten().all(|&x|x!=INF&&x.abs()<1000000));
  for r in 0..5{assert!(gt[r].iter().zip(&term).all(|(&x,&y)|y==INF||x<=y-scale*upper_waste(m,r)));}
  let gb:Vec<Vec<i32>>=gt.iter().map(|a|code[M].iter().map(|&c|a[rank[M][reverse_code(c)as usize]as usize]).collect()).collect();
  let top=split_tables(&gt,&topmap,scale);let bot=split_tables(&gb,&botmap,scale);
  let mut cert=BufWriter::new(File::create(format!("coupled-backward-{m}.bin")).unwrap());
  for a in &gt{for &x in a{cert.write_all(&x.to_le_bytes()).unwrap();}}cert.flush().unwrap();
  writeln!(file,"BACKWARD {rounds} {}",code[M].len()).unwrap();file.flush().unwrap();
  println!("BACKWARD {m} exact all phase inequalities, rounds {rounds}");
  Self{scale,m,rank,top,bot,gt,gb,p:(0..=m).map(pow6).collect()}
 }
 #[inline] fn at(&self,c:u64,i:usize)->usize{((c/self.p[self.m-1-i])%6)as usize}
 #[inline] fn rank_split(&self,c:u64,i:usize)->usize{
  let q=self.p[M-i];let a=self.rank[i][(c/q)as usize];let b=self.rank[M-i][(c%q)as usize];
  assert!(a!=u32::MAX&&b!=u32::MAX,"invalid projection {} {}",c,i);
  a as usize*self.rank_count(M-i)+b as usize
 }
 #[inline] fn rank_count(&self,i:usize)->usize{[1,6,23,95,389,1595,6538,26802,109872,450410][i]}
 #[inline] fn projections(&self,key:u64)->(u64,u64){
  let c=key>>4;let rt=((key>>2)&3)as usize;let rb=(key&3)as usize;let k=self.m-M;
  let t=c/self.p[k];let b=c%self.p[M];
  let dt=(t%6)as usize;let db=(b/self.p[8])as usize;
  (t-dt as u64+dig(W[dt],rt)as u64,b-db as u64*self.p[8]+dig(W[db],rb)as u64*self.p[8])
 }
 #[inline] fn bound(&self,key:u64,r:usize,split:usize)->i32{
  let (t,b)=self.projections(key);
  let a=split.min(M);let z=split.saturating_sub(self.m-M).min(M);
  self.top[r][a][self.rank_split(t,a)]as i32+self.bot[r][z][self.rank_split(b,z)]as i32
 }
 #[inline] fn boundary(&self,key:u64,r:usize)->i32{
  let(t,b)=self.projections(key);
  self.gt[r][self.rank[M][t as usize]as usize]+self.gb[r][self.rank[M][b as usize]as usize]
 }
 // Exact full physical one-cell transition. c>=old full deficit.
 #[inline] fn cell(&self,key:u64,i:usize,c:usize)->(u64,i32){
  let mut code=key>>4;let mut rt=((key>>2)&3)as usize;let mut rb=(key&3)as usize;
  let p=self.p[self.m-1-i];let x=((code/p)%6)as usize;assert!(c>=R[x]);
  let mut prev=0;let mut pay=sub(c,R[x])+if i==0||i==self.m-1{c}else{0};
  if i>0{
   let z=((code/(p*6))%6)as usize;prev=W[z];pay+=sub(c,R[z]);
   code=code-z as u64*p*6+dig(prev,sub(R[z],c))as u64*p*6;
   if i-1==self.m-M{rb=sub(rb,c);}
  }
  let need=sub(2,c+W[x]+prev);pay+=sub(c+W[x]+prev,2);
  if i==8{rt=need;}
  if i==self.m-M{rb=sub(2,c+W[x]);}
  code=code-x as u64*p+dig(c,need)as u64*p;
  ((code<<4)|((rt as u64)<<2)|rb as u64,self.scale*pay as i32)
 }
 fn end(&self,key:u64)->Option<i32>{
  let mut c=key>>4;let mut mass=0;
  for _ in 0..self.m{let d=(c%6)as usize;c/=6;if R[d]>0{return None}mass+=W[d];}
  Some(self.scale*mass as i32)
 }
 fn reflect(&self,key:u64)->u64{
  let mut c=key>>4;let mut z=0;for _ in 0..self.m{z=z*6+c%6;c/=6;}
  (z<<4)|((key&3)<<2)|((key>>2)&3)
 }
}
#[derive(Default)]struct Fast(u64);
impl Hasher for Fast{
 fn finish(&self)->u64{self.0}
 fn write(&mut self,bytes:&[u8]){for &x in bytes{self.0=(self.0^x as u64).wrapping_mul(1099511628211)}}
 fn write_u64(&mut self,x:u64){let mut z=x;z=(z^(z>>30)).wrapping_mul(0xbf58476d1ce4e5b9);z=(z^(z>>27)).wrapping_mul(0x94d049bb133111eb);self.0=z^(z>>31);}
}

struct Early{top:Vec<Vec<Vec<i16>>>,bot:Vec<Vec<Vec<i16>>>}
fn split_one(dst:&[i32],map:&Maps,shift:i32)->Vec<Vec<i16>>{
 let mut v=vec![Vec::new();M+1];v[M]=dst.iter().map(|&x|x+shift).collect();
 for i in (0..M).rev(){let(a,b)=v.split_at_mut(i+1);rev_step(&b[0],i,map,&mut a[i]);}
 v.into_iter().map(|a|a.into_iter().map(|x|i16::try_from(x).expect("EARLY_BOUND_RANGE")).collect()).collect()
}
impl Early{
 fn new(b:&Bounds)->Self{
  assert_eq!(b.m,18);assert_eq!(b.scale,1);
  let code=enumerate(M);let mut half=maps(&code,vec![1;9],2,8,0);
  let mut full=maps(&code,vec![2;9],2,8,0);
  let mut a=Vec::new();let mut aux=Vec::new();
  let terminal:Vec<i32>=code[M].iter().map(|&c|{
   let mut z=c;
   for i in (0..M).rev(){if i<8&&R[(z%6)as usize]!=0{return INF}z/=6;}
   0
  }).collect();
  // Exact half-weight strip length18, including zero previous-column charge.
  let mut v=terminal.clone();
  for t in (1..=18).rev(){
   half.weight.fill(if t==1{0}else{1});
   reverse(&v,&half,0,&mut a,&mut aux);std::mem::swap(&mut v,&mut a);
  }
  assert_eq!(v[0],58);
  println!("VERTICAL SIDE lower {} (twice scaled charge)",v[0]);
  half.weight.fill(1);
  let mut right8=terminal;
  for _ in 0..8{reverse(&right8,&half,-4,&mut a,&mut aux);std::mem::swap(&mut right8,&mut a);}
  reverse(&right8,&half,-4,&mut a,&mut aux);let right_half=a.clone();
  half.weight.fill(2);
  reverse(&right8,&half,-4,&mut a,&mut aux);let right_full=a.clone();
  let target=|r:usize|2*upper_waste(18,r)-58;
  let mut g:Vec<Vec<i32>>=(0..5).map(|r|right_full.iter().map(|&x|x-target((r+9)%5)).collect()).collect();
  let mut rounds=0;
  loop{
   rounds+=1;let mut ch=0;
   for r in (0..5).rev(){
    reverse(&g[(r+1)%5],&full,-4,&mut a,&mut aux);
    for (x,y) in a.iter().zip(&mut g[r]){if *x<*y{*y=*x;ch+=1;}}
   }
   if ch==0{break}
   assert!(rounds<2000,"EARLY_BACKWARD_RESOURCE");
  }
  println!("EARLY central certificate fixed at {rounds}");
  let mut end9:Vec<i32>=right_half.iter().map(|&x|x-target(18%5)).collect();
  full.weight.fill(1);
  reverse(&g[0],&full,-4,&mut a,&mut aux);
  for (x,y) in a.iter().zip(&mut end9){*y=(*y).min(*x);}
  let mut hs=vec![Vec::new();10];hs[9]=end9;
  for t in (1..=9).rev(){
   half.weight.fill(if t==1{0}else{1});
   reverse(&hs[t],&half,-4,&mut a,&mut aux);hs[t-1]=a.clone();
  }
  let mut bot=maps(&code,vec![1;9],2,0,8);
  let mut top_tables=vec![Vec::new()];let mut bot_tables=vec![Vec::new()];
  for t in 1..=9{
   half.weight.fill(if t==1{0}else{1});bot.weight.fill(if t==1{0}else{1});
   let g2:Vec<i32>=code[M].iter().map(|&c|hs[t][b.rank[M][reverse_code(c)as usize]as usize]).collect();
   top_tables.push(split_one(&hs[t],&half,-4));bot_tables.push(split_one(&g2,&bot,-4));
  }
  let mut f=BufWriter::new(File::create("width18-early-bounds.bin").unwrap());
  for x in &g{for &v in x{f.write_all(&v.to_le_bytes()).unwrap();}}
  for x in &hs{for &v in x{f.write_all(&v.to_le_bytes()).unwrap();}}f.flush().unwrap();
  Self{top:top_tables,bot:bot_tables}
 }
 #[inline] fn bound(&self,b:&Bounds,key:u64,t:usize,split:usize)->i32{
  let(a,z)=b.projections(key);let i=split.min(M);let j=split.saturating_sub(b.m-M).min(M);
  self.top[t][i][b.rank_split(a,i)]as i32+self.bot[t][j][b.rank_split(z,j)]as i32
 }
}
type Table=HashMap<u64,i64,BuildHasherDefault<Fast>>;
fn pack(v:i32,h:i32,r:u64)->i64{assert!(h.abs()<1000000);((v as i64)<<32)|(((h+1000000)as i64)<<4)|(r&15)as i64}
fn unpack(x:i64)->(i32,i32,u64){((x>>32)as i32,((x&0xffffffff)>>4)as i32-1000000,(x&15)as u64)}
fn main(){
 let args:Vec<String>=env::args().collect();assert_eq!(args.len(),3);
 let m=18;let scale=1;let cap:usize=args[1].parse().unwrap();
 let mut file=BufWriter::new(File::create(&args[2]).unwrap());let start=Instant::now();
 let b=Bounds::new(m,scale,vec![1;9],&mut file);
 let e=Early::new(&b);
 let mut dp=Table::default();dp.insert(0,pack(0,0,0));
 let mut aux=Table::default();
 let mut hist:VecDeque<(usize,Vec<(u64,i64)>)>=VecDeque::new();
 for n in 1..=cap{
  let r=(n-1)%5;let begin=Instant::now();let mut peak=0;let mut visits=0u64;let mut early_prune=0u64;
  for i in 0..m{
   aux.clear();
   for (&code,&packed) in &dp{
    let(v,h,rr)=unpack(packed);let key=(code<<4)|rr;
    let x=b.at(code,i);
    for c in R[x]..3{
     visits+=1;let(mut z,cost)=b.cell(key,i,c);let mut val=v+cost;
     if 2*val+b.bound(z,r,i+1)>0{continue}
     let mut hh=0;
     if n<=9{
      hh=h+cost+if i==0||i==m-1{c as i32}else{0}-if n==1{c as i32}else{0};
      if 2*hh+e.bound(&b,z,n,i+1)>0{early_prune+=1;continue}
     }
     if i==m-1{
      val-=2;
      if n<9{hh-=4;}else{hh=0;}
      assert!(2*val+b.boundary(z,n%5)<=0);
      z=z.min(b.reflect(z));
     }
     let value=pack(val,hh,z&15);
     let p=aux.entry(z>>4).or_insert(i64::MAX);*p=(*p).min(value);
    }
   }
   if aux.len()>LIMIT{
    writeln!(file,"UNKNOWN_RESOURCE {n} {} {}",i+1,aux.len()).unwrap();file.flush().unwrap();
    println!("UNKNOWN_RESOURCE width18 n {n} row {} states {} early_prune {}",i+1,aux.len(),early_prune);return
   }
   peak=peak.max(aux.len());std::mem::swap(&mut dp,&mut aux);
   if dp.is_empty(){break}
  }
  let best=dp.iter().filter_map(|(&k,&v)|b.end(k<<4).map(|a|unpack(v).0+a)).filter(|&v|v<=upper_waste(m,n%5)).min();
  let gamma=best.map(|x|{let a=x+(2*(m+1)*n)as i32;assert!(a%5==0);a/5});
  let u=(2*(m+1)*n+2*m)/5;
  let exact=if n>=m{gamma.unwrap_or(u as i32)}else{-1};
  writeln!(file,"VALUE {n} {exact} {} {} {} {} {}",dp.len(),peak,visits,best.unwrap_or(INF),early_prune).unwrap();file.flush().unwrap();
  println!("VALUE 18 {n} {exact} strict {:?} states {} peak {peak} early_prune {early_prune} seconds {:.3}",gamma,dp.len(),begin.elapsed().as_secs_f64());
  if dp.is_empty(){writeln!(file,"EMPTY {n}").unwrap();file.flush().unwrap();println!("EXACT no cheaper continuation after {n}");return}
  if n>=m{
   let mut v:Vec<_>=dp.iter().map(|(&k,&v)|(k,v)).collect();v.sort_unstable();
   if let Some((j,_))=hist.iter().find(|(j,z)|j%5==n%5&&z==&v){
    let mut anchor=BufWriter::new(File::create("width18-early-anchor.bin").unwrap());
    for &(k,c) in &v{anchor.write_all(&k.to_le_bytes()).unwrap();anchor.write_all(&c.to_le_bytes()).unwrap();}anchor.flush().unwrap();
    writeln!(file,"EXACT {j} {} {n}",n-j).unwrap();file.flush().unwrap();
    println!("EXACT width18 start {j} period {} total seconds {:.3}",n-j,start.elapsed().as_secs_f64());return
   }
   if hist.len()==5{hist.pop_front();}hist.push_back((n,v));
  }
  let extra:Vec<_>=dp.iter().filter_map(|(&k,&v)|{
   let(a,h,r)=unpack(v);let z=b.reflect((k<<4)|r);
   if z>>4!=k{Some((z>>4,pack(a,h,z&15)))}else{None}
  }).collect();
  for(k,v)in extra{assert!(dp.insert(k,v).is_none());}
 }
 writeln!(file,"UNKNOWN_CAP {cap}").unwrap();file.flush().unwrap();
}
