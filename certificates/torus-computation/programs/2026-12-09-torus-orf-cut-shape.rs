// Complete 5-row integer DP. Literal graph-neighbor implementation.
const K:usize=11;const C:usize=36;const STR:usize=(K+1)*(C+1);
const N: [(i32,i32);4]=[(1,0),(-1,0),(0,1),(0,-1)];
fn profile(w:i32,l:i32,y:i32,p:i32)->Vec<u16>{
 let mut a=vec![0];if y>0&&y<l-1{for x in 1..w-1{if (x+y).rem_euclid(2)==p{let n=a.len();for i in 0..n{a.push(a[i]|(1<<(x+1)));}}}}assert!(a.len()<=16);a
}
fn charge(w:i32,l:i32,y:i32,p:i32,b:[u16;5])->(usize,usize){
 let at=|x:i32,dy:i32|->bool{x>=0&&x<w&&dy>=-2&&dy<=2&&(b[(dy+2) as usize]&(1<<(x+1)))!=0};
 let mut h=0;let mut c=0;
 for x in -1..=w{if (x+y).rem_euclid(2)!=p{continue}
  let hole=y>=0&&y<l&&x>=0&&x<w&&(at(x,0)||(-2i32..=2).flat_map(|u|(-2i32..=2).map(move|v|(u,v))).filter(|&(u,v)|u.abs()+v.abs()==2&&at(x+u,v)).count()>=2);
  h+=hole as usize;
  let d=N.iter().filter(|&&(u,v)|N.iter().any(|&(a,b)|at(x+u+a,v+b))).count();
  if hole{assert!(d>=2);c+=4-d;}else{c+=d;}
 }(h,c)
}
fn run(w:i32,l:i32,p:i32)->Vec<i32>{
 let mut a=vec![0u8;65536*STR];let mut b=a.clone();a[0]=1;let mut active=vec![0usize];let mut total=0u64;
 for j in 0..=l+2{b.fill(0);let mut next=Vec::new();let mut seen=vec![false;65536];
 let rows:Vec<_>=(j-4..=j).map(|y|profile(w,l,y,p)).collect();
 for &s in &active{let mut masks=[0u16;5];for z in 0..4{masks[z]=rows[z][(s>>(4*(3-z)))&15];}
 for (v,&mask) in rows[4].iter().enumerate(){masks[4]=mask;let (h,c)=charge(w,l,j-2,p,masks);let nk=mask.count_ones() as usize;if c>C||nk>K{continue}let t=((s&4095)<<4)|v;let mut hit=false;
 for k in 0..=K-nk{for cc in 0..=C-c{let f=a[s*STR+k*(C+1)+cc];if f==0{continue}let dest=t*STR+(k+nk)*(C+1)+cc+c;let val=f as usize+h;assert!(val<255);b[dest]=b[dest].max(val as u8);hit=true;total+=1;}}
 if hit&&!seen[t]{seen[t]=true;next.push(t);}
 }}
 std::mem::swap(&mut a,&mut b);active=next;
 }
 let mut out=vec![-1;K+1];for s in active{for k in 0..=K{for c in 0..=C{let f=a[s*STR+k*(C+1)+c];if f>0{out[k]=out[k].max(f as i32-1);}}}}
 println!("EXACT {} {} {} {:?} transitions={}",w,l,p,out,total);out
}
fn main(){let mut all=vec![-1;K+1];for w in 3..=9{for p in 0..=1{let m=run(w,18-w,p);for k in 0..=K{all[k]=all[k].max(m[k]);}}}assert_eq!(all,vec![0,1,6,10,15,19,21,24,27,29,32,34]);println!("PASS {:?}",all);}
