// Independent native reconstruction, literal receiver contributions and exact lexicographic group lift.
use std::collections::{HashMap,VecDeque,BinaryHeap};
use std::cmp::Reverse;
const K:usize=1024; const M:u16=1023;
type S=[u16;6];
#[derive(Clone,Copy)] struct Edge{v:usize,c:u16,g:usize,w:i32}
fn pack(s:S)->u64{s.iter().enumerate().map(|(i,&v)|(v as u64)<<(10*i)).sum()}
fn unpack(s:u64)->S{std::array::from_fn(|i|((s>>(10*i))&1023) as u16)}
fn action(s:S,g:usize,t:&[[u16;K];20])->S{s.map(|x|t[g][x as usize])}
fn canon(s:S,t:&[[u16;K];20],cs:&[Vec<usize>])->(u64,usize){
 cs[s[5] as usize].iter().map(|&g|(pack(action(s,g,t)),g)).min().unwrap()
}
fn step(s:S,c:u16,w:&[[[u8;10];K];2])->Option<S>{
 if s[0]&!c!=0{return None}
 let mut z=[0u16;6];z[5]=c;
 for i in 0..10{let bit=1u16<<i;let get=|j:usize| i32::from(s[j]&bit!=0);
 let x=w[0][c as usize][i] as i32;let y=w[1][c as usize][i] as i32;
 let r=(get(1)+get(2)-y).max(0);
 if r>1{return None} if r==1{z[0]|=bit}
 let a=(get(3)+get(4)-x).max(0);if a>=1{z[1]|=bit}if a>=2{z[2]|=bit}
 let b=(2-y-get(5)).max(0);if b>=1{z[3]|=bit}if b>=2{z[4]|=bit}
 }Some(z)
}
fn potential(a:&[Vec<Edge>],allowed:&[bool],scale:i32,base:i32)->Vec<i32>{
 let n=a.len();let mut d=vec![0;n];let mut q:VecDeque<usize>=(0..n).filter(|&i|allowed[i]).collect();let mut iq=allowed.to_vec();
 while let Some(u)=q.pop_front(){iq[u]=false;for e in &a[u]{if !allowed[e.v]{continue}let z=d[u]+scale*e.w-base;
 if z<d[e.v]{assert!(z>=-1000,"unexpected negative bound");d[e.v]=z;if !iq[e.v]{iq[e.v]=true;q.push_back(e.v)}}}}
 for u in 0..n{if allowed[u]{for e in &a[u]{if allowed[e.v]{assert!(scale*e.w-base+d[u]-d[e.v]>=0)}}}}d
}
fn distances(a:&[Vec<Edge>],r:usize,cap:i32)->Vec<i32>{
 let mut d=vec![cap+1;a.len()];let mut q=BinaryHeap::new();d[r]=0;q.push(Reverse((0,r)));
 while let Some(Reverse((z,u)))=q.pop(){if z!=d[u]{continue}for e in &a[u]{let v=z+e.w;if v<d[e.v]{d[e.v]=v;q.push(Reverse((v,e.v)));}}}d
}
fn literal(word:&[u16]){
 let n=word.len();assert!(n>=5);
 for x in 0..n{for y in 0..10{let mut val=0;
 for dx in -2i32..=2{for dy in -2i32..=2{let d=dx.abs()+dy.abs();if d<=2{
 let j=(x as i32+dx).rem_euclid(n as i32) as usize;let i=(y as i32+dy).rem_euclid(10) as usize;
 if word[j]&(1<<i)!=0{val+=if d<=1{2}else{1}}
 }}}assert!(val>=2,"literal failure");}}
}
fn main(){
 let mut t=[[0u16;K];20];let mut mul=[[0usize;20];20];let mut inv=[0;20];
 for g in 0..20{let sign=if g<10{1i32}else{-1};for x in 0..K{for j in 0..10{if x&(1<<j)!=0{t[g][x]|=1<<((sign*j as i32+(g%10) as i32).rem_euclid(10))}}}
 for h in 0..20{let sh=if h<10{1}else{-1};mul[g][h]=(if sign*sh<0{10}else{0})+((g%10) as i32+sign*(h%10) as i32).rem_euclid(10) as usize;if mul[g][h]==0{inv[g]=h;}}}
 let cs:Vec<Vec<usize>>=(0..K).map(|x|{let v=(0..20).map(|g|t[g][x]).min().unwrap();(0..20).filter(|&g|t[g][x]==v).collect()}).collect();
 let mut w=[[[0u8;10];K];2];
 for c in 0..K{for i in 0..10{for j in 0..10{if c&(1<<j)!=0{let a=(i as i32-j as i32).abs();let d=a.min(10-a);
 w[0][c][i]+=match d{0|1=>2,2=>1,_=>0};w[1][c][i]+=match d{0=>2,1=>1,_=>0};}}}}
 let h=pack([0,0,0,0,0,M]);let mut states=vec![h];let mut ids=HashMap::from([(h,0usize)]);let mut a=Vec::new();let mut i=0;
 while i<states.len(){let s=unpack(states[i]);let mut es=Vec::new();let mut c=s[0] as usize;
 while c<K{if let Some(z)=step(s,c as u16,&w){let (key,g)=canon(z,&t,&cs);let v=if let Some(&v)=ids.get(&key){v}else{let v=states.len();states.push(key);ids.insert(key,v);v};es.push(Edge{v,c:c as u16,g,w:c.count_ones() as i32});}c=(c+1)|s[0] as usize;}
 a.push(es);i+=1;}
 let n=states.len();let ec:usize=a.iter().map(|e|e.len()).sum();assert_eq!((n,ec),(20287,11023321));
 let d=potential(&a,&vec![true;n],7,9);assert_eq!((*d.iter().min().unwrap(),*d.iter().max().unwrap()),(-27,0));
 let mut za=vec![Vec::<usize>::new();n];let mut zr=za.clone();let mut rev=vec![Vec::<Edge>::new();n];let mut zeros=0;
 for u in 0..n{for e in &mut a[u]{e.w=7*e.w-9+d[u]-d[e.v];assert!(e.w>=0);if e.w==0{za[u].push(e.v);zr[e.v].push(u);zeros+=1;}if e.w<=24{rev[e.v].push(Edge{v:u,..*e});}}}
 assert_eq!(zeros,94108);let mut inc:Vec<usize>=zr.iter().map(|v|v.len()).collect();let mut out:Vec<usize>=za.iter().map(|v|v.len()).collect();let mut live=vec![true;n];
 let mut q:VecDeque<usize>=(0..n).filter(|&u|inc[u]==0||out[u]==0).collect();
 while let Some(u)=q.pop_front(){if !live[u]{continue}live[u]=false;for &v in &za[u]{if live[v]{inc[v]-=1;if inc[v]==0{q.push_back(v)}}}for &v in &zr[u]{if live[v]{out[v]-=1;if out[v]==0{q.push_back(v)}}}}
 let roots:Vec<usize>=(0..n).filter(|&u|live[u]).collect();assert_eq!(roots.len(),7);
 for &r in &roots{assert_eq!((inc[r],out[r]),(1,1));let mut u=r;let mut g=0;let mut pump=Vec::new();
 for _ in 0..7{let e=a[u].iter().find(|e|e.w==0&&live[e.v]).unwrap();pump.push(t[inv[g]][e.c as usize]);g=mul[e.g][g];u=e.v;}assert_eq!((u,g),(r,5));
 for _ in 0..7{let e=a[u].iter().find(|e|e.w==0&&live[e.v]).unwrap();pump.push(t[inv[g]][e.c as usize]);g=mul[e.g][g];u=e.v;}assert_eq!((u,g),(r,0));literal(&pump);
 }
 let allowed:Vec<bool>=live.iter().map(|&x|!x).collect();let p=potential(&a,&allowed,3,1);assert_eq!((*p.iter().min().unwrap(),*p.iter().max().unwrap()),(-10,0));
 let expected=[0,5,3,8,6,11,2,7,5,10,1,6,4,9];let mut bestlen=[usize::MAX;14];
 for &r in &roots{let cap=24;let x=distances(&a,r,cap);let y=distances(&rev,r,cap);let b:Vec<Vec<Edge>>=(0..n).map(|u|a[u].iter().filter(|e|x[u]+e.w+y[e.v]<=cap).copied().collect()).collect();
 let id=|u:usize,g:usize,z:usize|(u*20+g)*14+z;
 let mut dist=vec![(i32::MAX,usize::MAX);n*280];let mut prev=vec![(usize::MAX,0u16);n*280];let start=id(r,0,0);dist[start]=(0,0);
 let mut q=BinaryHeap::new();q.push(Reverse((0,0usize,start)));let mut ans=[None;14];let mut found=0;
 let stab:Vec<bool>=(0..20).map(|g|pack(action(unpack(states[r]),g,&t))==states[r]).collect();
 while let Some(Reverse((cost,len,z)))=q.pop(){if (cost,len)!=dist[z]{continue}let u=z/280;let g=z/14%20;let k=z%14;
 if u==r&&stab[g]&&ans[k].is_none(){ans[k]=Some((cost,len,z));found+=1;if found==14{break}}
 for e in &b[u]{let nc=cost+e.w;if nc+y[e.v]>cap{continue}let v=id(e.v,mul[e.g][g],(k+1)%14);if (nc,len+1)<dist[v]{dist[v]=(nc,len+1);prev[v]=(z,t[inv[g]][e.c as usize]);q.push(Reverse((nc,len+1,v)));}}}
 let mut pump=Vec::new();let mut u=r;let mut g=0;for _ in 0..14{let e=a[u].iter().find(|e|e.w==0&&live[e.v]).unwrap();pump.push(t[inv[g]][e.c as usize]);g=mul[e.g][g];u=e.v;}
 for k in 0..14{let (c,l,mut z)=ans[k].unwrap();assert_eq!(c,expected[k]);bestlen[k]=bestlen[k].min(l);
 let mut word=Vec::new();while z!=start{let (v,c)=prev[z];assert_ne!(v,usize::MAX);word.push(c);z=v;}word.reverse();assert_eq!(word.len(),l);
 let w:i32=word.iter().map(|x|x.count_ones() as i32).sum();assert_eq!(7*w-9*l as i32,c);
 word.extend(&pump);literal(&word);word.extend(&pump);literal(&word);
 println!("ROOT {} RES {} COST {} LENGTH {}",r,k,c,l);}
 }
 assert_eq!(bestlen,[0,15,16,3,4,5,6,7,22,9,10,11,12,13]);
 for n0 in 10..24{let c=expected[n0%14];assert!(bestlen[n0%14]<=n0);if c>=7{assert!(n0 as i32>3*(c-7));}}
 println!("PASS states={} edges={} zero={} core={} d={:?} bestlen={:?} noncore=1/3",n,ec,zeros,roots.len(),expected,bestlen);
}
