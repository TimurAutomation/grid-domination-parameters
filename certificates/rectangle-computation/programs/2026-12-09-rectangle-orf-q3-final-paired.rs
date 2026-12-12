// Exact full C<34 bank and paired original q3 ends.
// Independent native replay of the C++ integer discovery. No optimization solver.
use std::collections::{HashMap,BTreeMap};
use std::io::{BufWriter,Write};
const K:u32=16384;const H:usize=7;type P=[i32;H];
const Y:[[i32;7];7]=[[189,118,111,105,110,170,85],[118,7,91,99,40,51,85],[111,91,57,90,125,79,85],[105,96,96,54,91,85,85],[113,37,122,94,70,85,85],[170,57,76,85,85,85,85],[85,85,85,85,85,85,85]];
fn code(a:P)->u32{a.iter().fold(0,|v,&x|4*v+x as u32)}
fn decode(mut x:u32)->P{let mut p=[0;H];for i in (0..H).rev(){p[i]=(x%4) as i32;x/=4;}p}
fn vert(p:P)->P{std::array::from_fn(|i|p[i]+if i>0{p[i-1]}else{0}+if i+1<H{p[i+1]}else{0})}
fn e(d:&[u8],a:u32,b:u32)->i32{d[(b*K+a) as usize] as i32-d[(a*K+b) as usize] as i32}
#[derive(Clone,Copy,Hash,Eq,PartialEq,Ord,PartialOrd,Debug)]
struct C{a:u16,b:u16,p:u16,q:u16}
fn cc(a:P,b:P,p:P,q:P)->C{C{a:code(a) as u16,b:code(b) as u16,p:code(p) as u16,q:code(q) as u16}}
fn minput<T:std::hash::Hash+Eq>(m:&mut HashMap<T,u8>,k:T,v:i32){assert!((0..256).contains(&v));let v=v as u8; m.entry(k).and_modify(|x|*x=(*x).min(v)).or_insert(v);}
const CAP:i32=85*19-924;
struct Scan<'a>{d:&'a[u8],rc:[[i32;8];8],cols:[P;8],g:P,nodes:[u64;8],leaves:[u64;20],hist:[u64;34],bank:HashMap<C,u8>}
impl Scan<'_>{
 fn visit(&mut self,j:usize,cost:i32){if cost>CAP{return}self.nodes[j]+=1;
 if j==7{assert_eq!((cost+924)%85,0);let w=(cost+924)/85;assert!((11..=19).contains(&w));self.leaves[w as usize]+=1;
 let a=self.cols[6];let b=self.cols[7];let p=std::array::from_fn(|i|self.cols[i][6]);let q=self.g;
 let z=2*w-e(self.d,code(a),code(b))-e(self.d,code(p),code(q));
 if z<34{assert!(z>=26);self.hist[z as usize]+=1;minput(&mut self.bank,cc(a,b,p,q),z);}return}
 self.fill(j,0,cost)}
 fn fill(&mut self,j:usize,i:usize,cost:i32){if cost>CAP{return}
 if i==7{self.visit(j+1,cost);return}
 let s=self.cols[j][i]+if j>0{self.cols[j-1][i]}else{0}+if i>0{self.cols[j][i-1]}else{0}+if i<6{self.cols[j][i+1]}else{0};
 for x in 0..=3{self.cols[j+1][i]=x;let z=cost+self.rc[i][j+1]*x;if i<6{if s+x>=3{self.fill(j,i+1,z+Y[i][j]*(s+x-3))}}
 else{for g in 0..=3{if s+x+g>=3{self.g[j]=g;self.fill(j,i+1,z+self.rc[7][j]*g+Y[i][j]*(s+x+g-3))}}}}
 }
}
struct Geo{d:Vec<u8>,p:Vec<P>,v:Vec<P>}
impl Geo{
 fn arm<F:FnMut(u32,i32)>(&self,a:u32,b:u32,g:i32,cap:i32,mut f:F){
 if cap<0{return}
 let es=e(&self.d,a,b);let maxw=(cap+5-es)/2;
 let s:P=std::array::from_fn(|i|self.p[a as usize][i]+self.v[b as usize][i]+if i==6&&g>=0{g}else{0});
 let lo:P=std::array::from_fn(|i|if i==6&&g<0{0}else{(3-s[i]).max(0)});
 let base=self.p[b as usize][0]+(0..H).map(|i|(s[i]+lo[i]-3).max(0)).sum::<i32>();if base>maxw{return}
 fn rec<F:FnMut(u32,i32)>(i:usize,c:u32,rem:i32,lo:&P,s:&P,f:&mut F){
 if i==H{f(c,rem);return}
 for x in lo[i]..=3{let r=(s[i]+x-3).max(0)-(s[i]+lo[i]-3).max(0);if r<=rem{rec(i+1,4*c+x as u32,rem-r,lo,s,f);}}
 }
 rec(0,0,maxw-base,&lo,&s,&mut |c,rem|{
 let w=maxw-rem;let z=2*w-2+es-e(&self.d,b,c);assert!(z>=0);
 if z<=cap{
 // Direct original physical cross check for each candidate, including the
 // relaxed last ghost chosen at its literal minimum when g<0.
 let gc=if g<0{(3-s[6]-self.p[c as usize][6]).max(0)}else{g};
 assert!((0..=3).contains(&gc));let mut exact=self.p[b as usize][0];
 for i in 0..H{let load=self.p[a as usize][i]+self.p[b as usize][i]+self.p[c as usize][i]+if i>0{self.p[b as usize][i-1]}else{0}+if i<6{self.p[b as usize][i+1]}else{gc};assert!(load>=3);exact+=load-3;}
 assert_eq!(w,exact);let rp=w-1-self.d[(a*K+b)as usize]as i32+self.d[(b*K+c)as usize]as i32;
 let rm=w-1-self.d[(c*K+b)as usize]as i32+self.d[(b*K+a)as usize]as i32;
 assert!(rp>=0&&rm>=0);assert_eq!(rp+rm,z);f(c,z);
 }});
 }
}
type Costs=HashMap<u32,u8>;
#[derive(Clone,Copy,Hash,Eq,PartialEq,Debug)]
struct St{a:u16,b:u16,p:u16,q:u16,x:u16,y:u16}
type Bank=HashMap<St,u8>;
fn key(a:u16,b:u16)->u32{a as u32*K+b as u32}
fn reverse_small(mut a:u16,n:usize)->u16{let mut z=0;for _ in 0..n{z=4*z+a%4;a/=4;}assert_eq!(a,0);z}
fn back(g:&Geo,bank:&HashMap<C,u8>)->Vec<Costs>{
 let mut r=vec![Costs::new()];for(c,&z)in bank{if z<34{minput(&mut r[0],key(c.p,c.q),z as i32)}}
 assert_eq!(r[0].len(),88389);println!("BACK 0 {}",r[0].len());
 for j in 0..5{let mut n=Costs::new();for(&k,&v)in &r[j]{g.arm(k/K,k%K,-1,33-v as i32,|c,z|minput(&mut n,(k%K)*K+c,v as i32+z));}
 println!("BACK {} {}",j+1,n.len());r.push(n)}
 assert_eq!(r.iter().map(|m|m.len()).collect::<Vec<_>>(),[88389,82731,85835,81236,73437,51064]);r
}
fn initial(g:&Geo,bank:&HashMap<C,u8>,r:&[Costs],ell:usize)->Bank{
 let mut ends:HashMap<u32,Vec<(C,u8)>>=HashMap::new();let mut cur=Bank::new();
 for(&c,&z)in bank{ends.entry(key(c.q,c.p)).or_default().push((c,z));if z<30{if let Some(&v)=r[ell].get(&key(c.q,c.p)){if z+v<60{minput(&mut cur,St{a:c.a,b:c.b,p:c.p,q:c.q,x:0,y:0},z as i32);}}}}
 let mut sizes=vec![cur.len()];
 for j in 0..ell{let mut n=Bank::new();
 for(&s,&z)in &cur{for ghost in 0..=3{g.arm(s.p as u32,s.q as u32,ghost,33-z as i32,|c,t|{
 let cost=z as i32+t;if let Some(&v)=r[ell-j-1].get(&(c*K+s.q as u32)){if cost+(v as i32)<60{minput(&mut n,St{a:s.a,b:s.b,p:s.q,q:c as u16,x:4*s.x+g.p[s.q as usize][6]as u16,y:4*s.y+ghost as u16},cost)}}
 });}}
 cur=n;sizes.push(cur.len());}
 let mut out=Bank::new();for(&s,&z)in &cur{if let Some(v)=ends.get(&key(s.p,s.q)){for &(c,t)in v{if z+t<60{minput(&mut out,St{a:s.a,b:s.b,p:c.a,q:c.b,x:s.x,y:s.y},(z+t)as i32)}}}}
 println!("INITIAL {} {:?} matched {}",ell+14,sizes,out.len());let expected=match ell{0=>vec![246],2=>vec![60,66,79],5=>vec![195,253,304,413,558,628],_=>unreachable!()};
 assert_eq!(sizes,expected);assert_eq!(out.len(),match ell{0=>1036,2=>186,5=>2080,_=>unreachable!()});out
}
fn small(mut a:u16,ell:usize)->Vec<i32>{let mut r=vec![0;ell];for i in (0..ell).rev(){r[i]=(a%4)as i32;a/=4;}assert_eq!(a,0);r}
fn advance(g:&Geo,cur:&Bank,ell:usize)->Bank{
 let mut out=Bank::new();
 for(&s,&z)in cur{let x=small(s.x,ell);let y=small(s.y,ell);let cap=59-z as i32;
 let up=g.p[s.b as usize][6];let dn=g.p[s.q as usize][6];
 let top=if ell==0{dn}else{y[0]};let bottom=if ell==0{up}else{y[ell-1]};
 for c in 0..(1u16<<(2*ell)){let v=small(c,ell);let mut excess=0;let mut ok=true;
 for i in 0..ell{let w=x[i]+y[i]+v[i]+if i>0{y[i-1]}else{up}+if i+1<ell{y[i+1]}else{dn};if w<3{ok=false;break}excess+=2*(w-3);}
 if !ok||excess>cap{continue}
 g.arm(s.a as u32,s.b as u32,top,cap-excess,|b,r|g.arm(s.p as u32,s.q as u32,bottom,cap-excess-r,|q,t|{
 minput(&mut out,St{a:s.b,b:b as u16,p:s.q,q:q as u16,x:s.y,y:c},z as i32+excess+r+t);
 }));
 }}
 out
}
fn finite(cur:&Bank,ell:usize,depth:usize){
 let mut both=Bank::new();for(&s,&z)in cur{minput(&mut both,s,z as i32);minput(&mut both,St{a:s.p,b:s.q,p:s.a,q:s.b,x:reverse_small(s.x,ell),y:reverse_small(s.y,ell)},z as i32);}
 let mut matches=0;for s in both.keys(){let rev=St{a:s.b,b:s.a,p:s.q,q:s.p,x:s.y,y:s.x};if both.contains_key(&rev){matches+=1}}
 println!("FINITE depth {} states {} matches {}",depth,both.len(),matches);assert_eq!(both.len(),if depth==0{2067}else{4});assert_eq!(matches,0);
}
fn main(){
 let raw=std::fs::read("q3-pot.raw").unwrap();assert_eq!(raw.len(),274064*9);let mut d=vec![0u8;K as usize*K as usize];let mut prev=None;
 for v in raw.chunks_exact(9){let k=u64::from_le_bytes(v[..8].try_into().unwrap())as usize;assert!(k<d.len()&&(1..=3).contains(&v[8]));if let Some(a)=prev{assert!(a<k)}prev=Some(k);d[k]=v[8];}
 let mut rc=[[0;8];8];for i in 0usize..8{for j in 0usize..8{let mut c=0;let mut y=0;for a in 0..7{for b in 0..7{if i.abs_diff(a)+j.abs_diff(b)<=1{c+=1;y+=Y[a][b]}}}if i<7&&j<7{c+=(i==0)as i32+(j==0)as i32}rc[i][j]=85*c-y;assert!(rc[i][j]>=0);}}
 assert_eq!(3*(Y.iter().flatten().sum::<i32>()-49*85),924);
 let mut s=Scan{d:&d,rc,cols:[[0;7];8],g:[0;7],nodes:[0;8],leaves:[0;20],hist:[0;34],bank:HashMap::new()};
 for root in 0..K{s.cols[0]=decode(root);let c=(0..7).map(|i|s.rc[i][0]*s.cols[0][i]).sum();s.visit(0,c);if root%4096==0{println!("CENSUS root {} leaves {}",root,s.nodes[7]);}}
 println!("CENSUS {:?} {:?} {:?} interfaces {}",s.nodes,&s.leaves[11..],&s.hist[26..],s.bank.len());
 assert_eq!(s.nodes,[16384,838419,17019051,56027056,103607211,192842848,293865290,447852127]);
 assert_eq!(&s.leaves[11..],&[0,14,553,10919,140350,1337201,10215095,65830920,370317075]);
 assert_eq!(&s.hist[26..],&[8,86,416,2324,11750,46400,165881,530762]);assert_eq!(s.bank.len(),682196);
 let bank=s.bank;let mut v=bank.iter().map(|(&c,&z)|(c,z)).collect::<Vec<_>>();v.sort_unstable_by_key(|x|x.0);
 let mut out=BufWriter::new(std::fs::File::create("q3-paired-full.raw").unwrap());
 for(c,z)in v{for x in [c.a,c.b,c.p,c.q]{out.write_all(&x.to_le_bytes()).unwrap()}out.write_all(&[z]).unwrap();}out.flush().unwrap();
 let p=(0..K).map(decode).collect::<Vec<_>>();let vv=p.iter().copied().map(vert).collect::<Vec<_>>();let g=Geo{d,p,v:vv};let r=back(&g,&bank);
 for ell in [0,2,5]{let mut cur=initial(&g,&bank,&r,ell);let expected=match ell{0=>vec![(1036,56),(2,59),(0,60)],2=>vec![(186,57),(1,59),(0,60)],5=>vec![(2080,56),(0,60)],_=>unreachable!()};
 for(depth,(n,cost))in expected.into_iter().enumerate(){let z=cur.values().copied().min().unwrap_or(60);println!("CASE {} DEPTH {} STATES {} MIN {}",ell+14,depth,cur.len(),z);assert_eq!((cur.len(),z),(n,cost));if ell==0&&depth<2{finite(&cur,ell,depth)}if !cur.is_empty(){cur=advance(&g,&cur,ell);}}
 assert!(cur.is_empty());}
 println!("PASS exact full paired bank, all remaining compatible q3 widths and finite exceptions");
}
