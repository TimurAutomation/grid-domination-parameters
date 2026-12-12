"""Exact physical pure-band finite complement, width14, length27, budget720."""
from pathlib import Path
import ast,hashlib,struct,subprocess,tempfile,json
from itertools import product
root=Path(__file__).resolve().parent
src=root/'2026-12-10-torus-reflected-slack-check.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='2ba1e4d7679e79c67e0bf4df08309954108b6ad1c2bc9352cbf07a9c93d258a8'
tree=ast.parse(src.read_text(encoding='utf-8-sig'))
body=[]
for node in tree.body:
    if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='sym' for t in node.targets):break
    body.append(node)
ns={'__file__':str(src)}
exec(compile(ast.Module(body=body,type_ignores=[]),str(src),'exec'),ns)
# Full old count projection, retaining every prefix/suffix-compatible triple.
def count_triples(L,cap):
    layers=[{(a,b,0,0,0,0,0) for a,b in product(range(8),repeat=2)}]
    def edges(s,j):
        a,b,*v=s
        h=min(j,L-1-j);w=720 if h>=4 else 384 if h>=3 else 0
        for c in range(8):
            e=a+2*b+c-7
            if e<0:continue
            t=max(v[-1],v[0]+(w if e else 0))
            if t<=cap:yield (b,c,*v[1:],t),a*64+b*8+c
    for j in range(L):
        layers.append({t for s in layers[-1] for t,k in edges(s,j)})
    good=layers[-1];out=[]
    for j in reversed(range(L)):
        prev=set();tr=set()
        for s in layers[j]:
            for t,k in edges(s,j):
                if t in good:prev.add(s);tr.add(k)
        out.append(tr);good=prev
    return list(reversed(out))
tab=count_triples(27,720)
assert [len(x) for x in tab][3:11]==[1]*8 and [len(x) for x in tab][16:24]==[1]*8
# For each phase of x+y and each actual translated physical term, compile
# 12/8-bit tables of exact slack in pure surroundings. Receiver feasibility
# enforced separately for all central rows; squares include true cut correction.
data=bytearray()
for j in range(27):data.extend(bytes(int(k in tab[j]) for k in range(512)))
for k,fn,sup in [(0,ns['star'],ns['star_support']),(1,ns['sq'],ns['square_support'])]:
    for phase in (0,1):
        pp=sorted((x,y) for x,y in sup if (x+y)%2==phase)
        data.append(len(pp))
        for x,y in pp:data.extend(struct.pack('bb',x,y))
        for mask in range(1<<len(pp)):
            T={v for i,v in enumerate(pp) if mask>>i&1}
            v=fn(lambda x,y:(x,y) in T)
            data.extend(struct.pack('<h',v))
rust=r'''
use std::io::{self,Read};
use std::collections::HashMap;
#[derive(Clone)]struct Term{p:Vec<(i32,i32)>,v:Vec<i16>}
fn main(){
 let mut d=Vec::new();io::stdin().read_to_end(&mut d).unwrap();let mut p=27*512;
 let ts:Vec<Term>=(0..4).map(|_|{let n=d[p]as usize;p+=1;let pp=(0..n).map(|_|{let z=(d[p]as i8 as i32,d[p+1]as i8 as i32);p+=2;z}).collect();let v=(0..1<<n).map(|_|{let z=i16::from_le_bytes([d[p],d[p+1]]);p+=2;z}).collect();Term{p:pp,v}}).collect();
 assert_eq!(p,d.len());
 let mut st=HashMap::<u64,u32>::new();for a in 0..128u64{for b in 0..128u64{st.insert(a|(b<<7),0);}}
 // rows 2..24; actual full 14-wide bits. For each inserted row j
 // charge every translated star and square whose final support row is j.
 for j in 4..=24i32{
  let mut nxt=HashMap::<u64,u32>::new();
  for (&s,&old) in &st{
   let len=(j-2).min(5)as u32;
   let a=((s>>(7*(len-2)))&127)as u32;let b=((s>>(7*(len-1)))&127)as u32;
   let y=j-1;let sh=if y%2==0{((b<<1)&127)|(b>>6)}else{(b>>1)|((b&1)<<6)};
   let need=127^(a|b|sh);
   for c in 0..128u32{
    if c&need!=need{continue;}
    let z=(a.count_ones()*64+b.count_ones()*8+c.count_ones())as usize;
    if d[y as usize*512+z]==0{continue;}
    let word=s|((c as u64)<<(7*len));let first=j-len as i32;
    let mut total=old;let mut ok=true;
    for k in 0..2usize{
     let origin=j-3;
     if (k==0&&origin-2<first)||(k==1&&origin<first){continue;}
     for x in 0..14i32{
      let t=&ts[2*k+((1-x-origin).rem_euclid(2)as usize)];
      let mut mask=0;
      for(i,&(dx,dy))in t.p.iter().enumerate(){
       let yy=origin+dy;let xx=(x+dx).rem_euclid(14);
       assert!((xx+yy)%2==1);
       let row=(word>>(7*(yy-first)))&127;
       mask|=(((row>>(xx/2))&1)as usize)<<i;
      }
      let v=t.v[mask];
      // all charged star receivers covered by checked triples; square H=0.
      assert!(v>=0,"negative term {} {} {} {}",j,k,x,v);
      total+=v as u32;if total>720{ok=false;break;}
     }
     if !ok{break;}
    }
    if ok{let key=if len==5{word>>7}else{word};nxt.entry(key).and_modify(|v|*v=(*v).min(total)).or_insert(total);}
   }
  }
  st=nxt;println!("ROW {} states {} min {}",j,st.len(),st.values().min().copied().unwrap_or(721));
  if st.is_empty(){break;}
 }
 println!("RESULT {}",st.len());
}
'''
with tempfile.TemporaryDirectory(prefix='torus-pure-band-') as tmp:
    p=Path(tmp)/'band.rs';p.write_text(rust);exe=p.with_suffix('.exe')
    subprocess.run(['rustc','--edition=2021','-O',str(p),'-o',str(exe)],check=True)
    lines=subprocess.check_output([str(exe)],input=data).decode().splitlines()
print('\n'.join(lines))
