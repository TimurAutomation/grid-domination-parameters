// Exact local phase-transition cost on a width-four physical strip.
// Input: frozen 4*16*16*16*2 corner values, int16 little endian.
// Output: minimum directed cost between literal full/empty central-row phases.
use std::io::{self, Read};
use std::cmp::Reverse;
use std::collections::BinaryHeap;
const INF:u32=1_000_000_000;
const PORT:[(i32,i32);4]=[(1,1),(1,0),(0,0),(0,1)];
const CARD:[(i32,i32);4]=[(0,2),(2,0),(0,-2),(-2,0)];
const DIAG:[(i32,i32);4]=[(2,2),(2,-2),(-2,-2),(-2,2)];
fn bit(x:i32,y:i32)->u64{1u64<<((y+2)*6+x+2)}
fn blk(b:u64,x:i32,y:i32)->usize{PORT.iter().enumerate().fold(0,|m,(j,(a,c))|m|((((b&bit(x+a,y+c))!=0)as usize)<<j))}
fn f(tab:&[i16],i:usize,m:usize,n:usize,e:usize,d:usize)->i32{tab[((((i*16+m)*16+n)*16+e)*2)+d] as i32}
fn star(tab:&[i16],b:u64,near:&[u64;4],far:&[u64;4])->Option<u32>{
 for j in 0..4{if b&near[j]==0&&(b&far[j]).count_ones()<2{return None;}}
 let m=blk(b,0,0);let r=CARD.map(|(x,y)|blk(b,x,y));
 let mut v=720*m.count_ones()as i32-360;
 for i in 0..4{
  let(x,y)=DIAG[i];let(a,c)=PORT[(i+2)%4];
  v+=f(tab,i,m,r[i],r[(i+1)%4],((b&bit(x+a,y+c))!=0)as usize);
 }
 assert!(v>=0);Some(v as u32)
}
fn square(tab:&[i16],b:u64)->u32{
 let a=blk(b,-1,-1);let q=blk(b,-1,1);let c=blk(b,1,1);let d=blk(b,1,-1);
 let z=-(f(tab,0,a,q,d,(c>>2)&1)+f(tab,1,q,c,a,(d>>3)&1)+f(tab,2,c,d,q,a&1)+f(tab,3,d,a,c,(q>>1)&1));
 assert!(z>=0);z as u32
}
fn spread(q:u32)->u64{
 // internal support y=-2..3, outer rows only x=0,1, middle four x=-1..2.
 let mut b=0;
 let r=[((q&3)<<1),((q>>2)&15),((q>>6)&15),((q>>10)&15),((q>>14)&15),(((q>>18)&3)<<1)];
 for(y,z)in r.iter().enumerate(){b|=(*z as u64)<<(6*y+1);}
 b
}
fn inner(s:usize,r:usize)->usize{
 let a0=s&15;let a1=(s>>4)&15;let a2=(s>>8)&15;let a3=(s>>12)&15;let a4=(s>>16)&15;
 ((a0>>1)&3)|(a1<<2)|(a2<<6)|(a3<<10)|(a4<<14)|(((r>>1)&3)<<18)
}
fn signal(s:usize)->usize{
 let a=(s>>4)&15;let b=(s>>8)&15;let c=(s>>12)&15;
 (a|c|(b<<1)|(b>>1))&15
}
fn pure(s:usize,phase:usize,full:bool,strong:bool)->bool{
 // phase=0 means leftmost physical x of strip + y even; choose positive
 // on even vertices in full phase and on odd vertices in empty phase.
 let want=if (phase==0)==full{5}else{10};
 let sig=signal(s);
 if (sig&6)!=(want&6){return false;}
 if strong{
  // outside horizontal neighbors unknown, but an observed positive signal
  // on a required zero outer receiver is impossible. A positive outer can
  // have an outside witness, so do not impose positivity there.
  if sig&!want&15!=0{return false;}
  let row=(s>>8)&15;
  if row&want!=0{return false;}
 }
 true
}
fn main(){
 let mut buf=Vec::new();io::stdin().read_to_end(&mut buf).unwrap();
 assert_eq!(buf.len(),4*16*16*16*2*2);
 let tab:Vec<i16>=buf.chunks_exact(2).map(|p|i16::from_le_bytes([p[0],p[1]])).collect();
 let mut near=[0;4];let mut far=[0;4];
 for(j,(x,y))in PORT.iter().enumerate(){for dx in -2i32..=2{for dy in -2i32..=2{
  let d=dx.abs()+dy.abs();if d<=1{near[j]|=bit(x+dx,y+dy);}else if d==2{far[j]|=bit(x+dx,y+dy);}
 }}}
 let ext=[bit(-2,0),bit(3,0),bit(-2,1),bit(3,1)];
 let ex:[u64;16]=std::array::from_fn(|m|ext.iter().enumerate().fold(0,|b,(i,v)|b|if m>>i&1!=0{*v}else{0}));
 let size=1usize<<20;let big=size*4;
 // For each exact inside mask retain all four external bits instead of
 // independent conditional minima. The two bits at row y+1 are the
 // same two bits of the next state's row y.
 let mut costs=vec![u16::MAX;size*16];let mut impossible=0usize;
 for q in 0..size {
  let b=spread(q as u32);let sc=square(&tab,b);
  for e in 0..16{
   if let Some(z)=star(&tab,b|ex[e],&near,&far){assert!(z+sc<u16::MAX as u32);costs[q*16+e]=(z+sc)as u16;}else{impossible+=1;}
  }
 }
 println!("TABLE {} impossible {}",size*16,impossible);
 let pure2=|s:usize,e:usize,phase:usize,full:bool|{
  let want=if (phase==0)==full{5}else{10};
  let sig=signal(s)|((e&1))|((e>>1)<<3);
  if sig!=want{return false;}
  let row=(s>>8)&15;
  if row&want!=0{return false;}
  // leftmost exterior x has opposite parity to internal leftmost;
  // rightmost exterior has same parity as internal leftmost.
  if want==5 && e&2!=0{return false;}
  if want==10 && e&1!=0{return false;}
  true
 };
 let mut dist=vec![INF;big*2];let mut heap=BinaryHeap::new();let mut src=0;
 for phase in 0..2{for e in 0..4{for s in 0..size{
  if pure2(s,e,phase,true){let z=phase*big+e*size+s;dist[z]=0;heap.push(Reverse((0u32,z)));src+=1;}
 }}}
 let mut settled=0usize;let mut result=INF;
 while let Some(Reverse((d,z)))=heap.pop(){
  if d!=dist[z]{continue;}settled+=1;
  let phase=z/big;let e=z%big/size;let s=z%size;
  if pure2(s,e,phase,false){result=d;break;}
  for r in 0..16{
   let base=inner(s,r)*16+e;
   for ne in 0..4{
    let w=costs[base+4*ne];if w==u16::MAX{continue;}
    let t=(1-phase)*big+ne*size+((s>>4)|(r<<16));
    let nd=d+w as u32;if nd<dist[t]{dist[t]=nd;heap.push(Reverse((nd,t)));}
   }
  }
 }
 assert!(result<INF);
 println!("RESULT coherent=true sources={} settled={} cost={}",src,settled,result);
}
