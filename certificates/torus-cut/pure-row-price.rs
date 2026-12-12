// Exact local monochromatic 5x5 B receiver / 6x6 A tile minimum of actual cut-price slacks.
use std::io::{self,Read};
#[derive(Clone)]
struct Term{pos:Vec<usize>,val:Vec<i16>}
fn word(r:&[u8],o:&mut usize)->usize {let x=r[*o]as usize;*o+=1;x}
fn run(data:&[u8],transpose:bool)->(i32,u64,Vec<usize>){
 let mut off=0;let mut cover=[0usize;5];for c in &mut cover{*c=word(data,&mut off);}let orig=cover;if transpose{for i in 0..5{cover[i]=(0..5).map(|j|((orig[j]>>i)&1)<<j).sum();}}let count=word(data,&mut off);let mut terms:Vec<Vec<Term>>=(0..6).map(|_|vec![]).collect();
 for _ in 0..count{
  let k=word(data,&mut off);let mut p=Vec::new();
  for _ in 0..k{let a=word(data,&mut off);let b=word(data,&mut off);p.push(if transpose{(b,a)}else{(a,b)});}
  let r=p.iter().map(|x|x.0).max().unwrap();let pos:Vec<_>=p.iter().map(|&(i,j)|{assert!(r-i<=3);(r-i)*6+j}).collect();
  let mut val=Vec::new();for _ in 0..(1usize<<k){val.push(i16::from_le_bytes([data[off],data[off+1]]));off+=2;}
  terms[r].push(Term{pos,val});
 }
 assert_eq!(off,data.len());
 const INF:i32=1_000_000;
 let mut dp=vec![INF;1<<18];dp[0]=0;let mut total=0u64;let mut counts=vec![];
 // Precompute allowed row pairs and central overlap pair.
 let mut legal=[[[false;64];64];5];let mut overlap=[[false;64];64];
 for a in 0usize..64{for b in 0usize..64{
  for i in 0..5 { legal[i][a][b]=(0..5).all(|c| (cover[i]>>c)&1==0 || ((a>>c)&3).count_ones()+((b>>c)&3).count_ones()>=1); }
  overlap[a][b]=((a>>2)&3).count_ones()+((b>>2)&3).count_ones()>=2;
 }}
 for r in 0..6{
  let mut nd=vec![INF;1<<18];
  for (s,&v) in dp.iter().enumerate(){if v==INF{continue;}
   for b in 0..64{
    if r>0&&!legal[r-1][s&63][b]{continue;}if r==3&&!overlap[s&63][b]{continue;}
    let x=(s<<6)|b;let mut c=v;let mut good=true;
    for t in &terms[r]{
     let mut idx=0;for (i,&j) in t.pos.iter().enumerate(){idx|=((x>>j)&1)<<i;}
     let z=t.val[idx];if z<0{good=false;break;}c+=z as i32;
    }
    if !good{continue;}
    total+=1;let dst=x&((1<<18)-1);if c<nd[dst]{nd[dst]=c;}
   }
  }
  counts.push(nd.iter().filter(|&&x|x!=INF).count());dp=nd;
 }
 (*dp.iter().min().unwrap(),total,counts)
}
fn main(){let mut data=vec![];io::stdin().read_to_end(&mut data).unwrap();
 let a=run(&data,false);let b=run(&data,true);assert_eq!(a.0,b.0);println!("EXACT MIN {} ROW_TRANS {} {:?} COL_TRANS {} {:?}",a.0,a.1,a.2,b.1,b.2);
}
