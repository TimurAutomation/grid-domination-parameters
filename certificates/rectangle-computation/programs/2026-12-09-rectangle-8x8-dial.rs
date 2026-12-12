// Full exact four-coordinate finite group distance potential, independent edge replay.
use std::{env,fs,io::{Write,BufWriter},collections::VecDeque};
fn main(){
 let a:Vec<_>=env::args().collect();
 let src=fs::read_to_string(&a[1]).unwrap();let mut it=src.split_whitespace().map(|x|x.parse::<usize>().unwrap());
 let m=[it.next().unwrap(),it.next().unwrap(),it.next().unwrap(),it.next().unwrap()];assert_eq!(m,[3,3,51,8721]);
 let base=[it.next().unwrap(),it.next().unwrap(),it.next().unwrap(),it.next().unwrap()];
 let ng=it.next().unwrap();let mut g=vec![];
 for _ in 0..ng{let x=[it.next().unwrap(),it.next().unwrap(),it.next().unwrap(),it.next().unwrap()];let w=it.next().unwrap();let j=it.next().unwrap();assert!(w>0&&w<32);g.push((x,w,j));}
 assert!(it.next().is_none());let l=m[0]*m[1]*m[2];let size=l*m[3];let mut low=vec![vec![0usize;ng];l];
 for v in 0..l{let z=[v%m[0],v/m[0]%m[1],v/(m[0]*m[1])];for (k,(x,_,_)) in g.iter().enumerate(){low[v][k]=(z[0]+x[0])%m[0]+m[0]*((z[1]+x[1])%m[1]+m[1]*((z[2]+x[2])%m[2]));}}
 let mut d=vec![u16::MAX;size];d[0]=0;let mut bins:Vec<VecDeque<usize>>=(0..32).map(|_|VecDeque::new()).collect();bins[0].push_back(0);
 let mut pending=1usize;let mut c=0usize;let mut settled=0usize;
 while pending>0{
  if bins[c%32].is_empty(){c+=1;assert!(c<u16::MAX as usize);continue}
  let v=bins[c%32].pop_front().unwrap();pending-=1;if d[v] as usize!=c{continue}
  settled+=1;let lo=v%l;let hi=v/l;
  for (k,(x,w,_)) in g.iter().enumerate(){let mut h=hi+x[3];if h>=m[3]{h-=m[3]}let z=low[lo][k]+l*h;let zc=c+w;if zc<d[z] as usize{d[z]=zc as u16;bins[zc%32].push_back(z);pending+=1;}}
 }
 assert_eq!(settled,size);assert!(d.iter().all(|&x|x!=u16::MAX));
 let mut edges=0u64;for v in 0..size{let lo=v%l;let hi=v/l;for (k,(x,w,_)) in g.iter().enumerate(){let mut h=hi+x[3];if h>=m[3]{h-=m[3]}let z=low[lo][k]+l*h;assert!(d[z] as usize<=d[v] as usize+w);edges+=1;}}
 let mut f=BufWriter::new(fs::File::create(&a[2]).unwrap());for x in &d{f.write_all(&x.to_le_bytes()).unwrap()}f.flush().unwrap();
 let mut out=vec![];for q in 0..27{let z=[q*base[0]%m[0],q*base[1]%m[1],q*base[2]%m[2],q*base[3]%m[3]];let v=z[0]+m[0]*(z[1]+m[1]*(z[2]+m[2]*z[3]));out.push(d[v]);}
 println!("PASS states {} edges {} max {} target_costs {:?}",size,edges,d.iter().max().unwrap(),out);
 let mut o=BufWriter::new(fs::File::create(&a[3]).unwrap());writeln!(o,"{}",out.iter().map(|x|x.to_string()).collect::<Vec<_>>().join(" ")).unwrap();
}
