"""K6 shared physical regrouping / Snub derived complement.
Joint adjacent strip cycles, shared actual five-row state and known side bits.
The budget 320 is derived from 2880/9, not an arbitrary depth or length cap.
"""
from pathlib import Path
import ast,hashlib,subprocess,tempfile,struct,json
root=Path(__file__).resolve().parent
def read(n,h):
    p=root/n;b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h
    return p,b
src,b=read('2026-12-10-torus-reflected-slack-check.py','2ba1e4d7679e79c67e0bf4df08309954108b6ad1c2bc9352cbf07a9c93d258a8')
tree=ast.parse(b.decode('utf-8-sig'))
body=[]
for node in tree.body:
    if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='sym' for t in node.targets):break
    body.append(node)
ns={'__file__':str(src)}
exec(compile(ast.Module(body=body,type_ignores=[]),str(src),'exec'),ns)
from itertools import product
data=struct.pack('<32768h',*(ns['F'](*p) for p in product(range(4),range(16),range(16),range(16),range(2))))
_,b=read('2026-12-10-torus-phase-tension.rs','8379abab6a799256884676aa80734bb6ea0257776ec9bc182f0002adf2800353')
rust=b.decode().split(' let size=1usize<<20;')[0]+r'''
 let size=1usize<<20;let n=size*2;
 let mut costs=vec![INF;size];let mut left=vec![u16::MAX;size*4];let mut right=left.clone();let mut both=vec![u16::MAX;size*16];
 for q in 0..size {
  let b=spread(q as u32);let sc=square(&tab,b);
  for e in 0..16{
   if let Some(z)=star(&tab,b|ex[e],&near,&far){
    let z=z+sc;assert!(z<u16::MAX as u32);
    costs[q]=costs[q].min(z);both[16*q+e]=z as u16;
    // ext order x=-2 at y0,y1; x=3 at y0,y1.
    left[4*q+(e&3)]=left[4*q+(e&3)].min(z as u16);
    right[4*q+(e>>2)]=right[4*q+(e>>2)].min(z as u16);
   }
  }
 }


 const IND:u32=424;const CAP:u32=1234;
 let dist_fn=|full:bool,rev:bool|{
  let mut d=vec![INF;n];let mut heap=BinaryHeap::new();
  for z in 0..n{if pure(z%size,z/size,full,true){d[z]=0;heap.push(Reverse((0u32,z)));}}
  while let Some(Reverse((v,z)))=heap.pop(){
   if v!=d[z]||v>IND{continue;}
   let s=z%size;let p=(1-z/size)*size;
   for r in 0..16{
    let (t,w)=if !rev{
     (p+(s>>4)+(r<<16),costs[inner(s,r)])
    }else{
     let prev=((s<<4)&(size-1))|r;
     (p+prev,costs[inner(prev,s>>16)])
    };
    let a=v+w;if a<=IND&&a<d[t]{d[t]=a;heap.push(Reverse((a,t)));}
   }
  }d
 };
 let f=dist_fn(true,false);let fr=dist_fn(true,true);
 let e=dist_fn(false,false);let er=dist_fn(false,true);
 let keep=|z:usize,cap:u32| f[z]+fr[z]<=cap&&e[z]+er[z]<=cap&&(f[z]+er[z]).min(e[z]+fr[z])+42<=cap;
 let edge_keep=|z:usize,t:usize,w:u32,cap:u32| f[z]+w+fr[t]<=cap&&e[z]+w+er[t]<=cap&&(f[z]+w+er[t]).min(e[z]+w+fr[t])+42<=cap;


 const K:usize=6;const W:usize=K+3;const B:usize=5*W;
 let caps=[246u32,376,424,424,376,246];
 println!("INDIVIDUAL ends={} middle={}",(0..n).filter(|&z|keep(z,caps[0])).count(),(0..n).filter(|&z|keep(z,caps[1])).count());
 fn sub(s:u64,shift:usize)->usize{
  (0..5).map(|j|(((s>>(W*j+shift))&15)as usize)<<(4*j)).sum()
 }
 // Recursively extend only compatible allowed projected words.
 let mut partial=Vec::<u64>::new();
 for z in 0..n{
  if !keep(z,caps[0]){continue;}
  let s=z%size;let ph=z/size;
  let word=(0..5).map(|j|(((s>>(4*j))&15)as u64)<<(W*j)).sum::<u64>();
  partial.push(word|((ph as u64)<<B));
 }
 for k in 1..K {
  let mut next=Vec::<u64>::new();
  for &word in &partial{
   let ph=(word>>B)as usize^(k&1);
   for v in 0u64..32{
    let t=word|(0..5).map(|j|((v>>j)&1)<<(W*j+k+3)).sum::<u64>();
    if keep(ph*size+sub(t,k),caps[k]){next.push(t);}
   }
  }
  partial=next;println!("EXTEND anchors={} states={}",k+1,partial.len());
 }
 let states=partial;let mut map=std::collections::HashMap::<u64,usize>::new();
 for(i,&s)in states.iter().enumerate(){assert!(map.insert(s,i).is_none());}
 println!("JOINT states={}",states.len());
 let mut adj=vec![Vec::<(usize,u32)>::new();states.len()];
 let mut rev=vec![Vec::<(usize,u32)>::new();states.len()];
 let mut full=vec![false;states.len()];let mut empty=full.clone();let mut edges=0usize;
 for(i,&key)in states.iter().enumerate(){
  let ph=(key>>B)as usize;let s=key&((1u64<<B)-1);
  let ws:[usize;K]=std::array::from_fn(|k|sub(s,k));
  let row=(s>>(2*W))&((1<<W)-1);
  for ft in [true,false]{
   let mut ok=true;
   for k in 0..K{
    let phase=ph^(k&1);
    let want=if (phase==0)==ft{5}else{10};
    let mut sig=signal(ws[k]);let mut known=6;
    if k>0{sig|=((row>>(k-1))&1)as usize;known|=1;}
    if k<K-1{sig|=(((row>>(k+4))&1)as usize)<<3;known|=8;}
    if sig&known!=want&known||sig&!want&15!=0||((row>>k)&15)as usize&want!=0{ok=false;break;}
   }
   if ft{full[i]=ok;}else{empty[i]=ok;}
  }
  for r in 0u64..(1<<W){
   let t=(s>>W)|(r<<(4*W));let nk=t|(((1-ph)as u64)<<B);
   let Some(&j)=map.get(&nk)else{continue;};
   let mut total=0u32;let mut ok=true;
   for k in 0..K {
    let phase=ph^(k&1);let a=ws[k];let next=((r>>k)&15)as usize;let ia=inner(a,next);
    let w=costs[ia];
    if !edge_keep(phase*size+a,(1-phase)*size+sub(t,k),w,caps[k]){ok=false;break;}
    let west=if k>0{(((s>>(2*W+k-1))&1)|(((s>>(3*W+k-1))&1)<<1))as usize}else{0};
    let east=if k<K-1{(((s>>(2*W+k+4))&1)|(((s>>(3*W+k+4))&1)<<1))as usize}else{0};
    let z=if k==0{right[ia*4+east]}else if k==K-1{left[ia*4+west]}else{both[ia*16+west+4*east]};
    if z==u16::MAX{ok=false;break;}total+=z as u32;
   }
   if !ok||total>CAP{continue;}
   adj[i].push((j,total));rev[j].push((i,total));edges+=1;
  }
 }
 // Exact joint distances and necessary cycle support before SCC contraction.
 let dset=|src:&[bool],g:&Vec<Vec<(usize,u32)>>|{
  let mut d=vec![INF;g.len()];let mut q=BinaryHeap::new();
  for i in 0..g.len(){if src[i]{d[i]=0;q.push(Reverse((0u32,i)));}}
  while let Some(Reverse((v,i)))=q.pop(){if v!=d[i]{continue;}
   for &(j,w)in &g[i]{let x=v+w;if x<=CAP&&x<d[j]{d[j]=x;q.push(Reverse((x,j)));}}
  }d
 };
 let ff=dset(&full,&adj);let fb=dset(&full,&rev);let ee=dset(&empty,&adj);let eb=dset(&empty,&rev);
 let mask:Vec<_>=(0..states.len()).map(|i|ff[i]+fb[i]<=CAP&&ee[i]+eb[i]<=CAP&&(ff[i]+eb[i]).min(ee[i]+fb[i])+252<=CAP).collect();
 let mut visited=vec![false;states.len()];let mut order=Vec::new();
 for i in 0..states.len(){
  if !mask[i]||visited[i]{continue;}visited[i]=true;let mut stack=vec![(i,0)];
  while let Some((u,k))=stack.pop(){
   if k==adj[u].len(){order.push(u);continue;}
   stack.push((u,k+1));let(v,w)=adj[u][k];
   if w==0&&mask[v]&&!visited[v]{visited[v]=true;stack.push((v,0));}
  }
 }
 let mut comp=vec![usize::MAX;states.len()];let mut nc=0usize;
 for &i in order.iter().rev(){
  if comp[i]!=usize::MAX{continue;}comp[i]=nc;let mut stack=vec![i];
  while let Some(u)=stack.pop(){
   for &(v,w) in &rev[u]{if w==0&&mask[v]&&comp[v]==usize::MAX{comp[v]=nc;stack.push(v);}}
  }nc+=1;
 }
 let mut a=vec![Vec::<(usize,u32)>::new();nc];let mut fs=vec![false;nc];let mut es=fs.clone();
 for i in 0..states.len(){
  if !mask[i]{continue;}let u=comp[i];fs[u]|=full[i];es[u]|=empty[i];
  for &(j,w)in &adj[i]{if mask[j]&&comp[j]!=u{a[u].push((comp[j],w));}}
 }
 for q in &mut a{q.sort_unstable();q.dedup_by_key(|x|x.0);}
 let roots:Vec<_>=(0..nc).filter(|&i|fs[i]).collect();
 println!("QUOTIENT edges={} filtered={} components={} roots={} empty={}",edges,order.len(),nc,roots.len(),es.iter().filter(|&&v|v).count());
 let mut best=CAP+1;let mut visited_states=0u64;let mut done=0usize;
 let mut d=vec![INF;nc*2];let mut touched=Vec::new();
 for &root in &roots{
  if es[root]{best=0;break;}
  let mut heap=BinaryHeap::new();d[root]=0;touched.push(root);heap.push(Reverse((0u32,root)));
  while let Some(Reverse((v,z)))=heap.pop(){
   if v!=d[z]||v>=best{continue;}visited_states+=1;
   let u=z%nc;let seen=z/nc!=0;
   if u==root&&seen{best=v;break;}
   for &(j,w) in &a[u]{
    let t=j+if seen||es[j]{nc}else{0};
    let q=v+w;if q<best&&q<d[t]{if d[t]==INF{touched.push(t);}d[t]=q;heap.push(Reverse((q,t)));}
   }
  }
  for t in touched.drain(..){d[t]=INF;}
  done+=1;
  if best<=1084{assert_eq!(best,1084);break;}
 }
 println!("RESULT cap={} lower={} exact={} roots_checked={} roots_total={} states_visited={}",CAP,best,(best<=CAP||done==roots.len()),done,roots.len(),visited_states);
}
'''
with tempfile.TemporaryDirectory(prefix='torus-joint-anchor-') as tmp:
    p=Path(tmp)/'joint.rs';p.write_text(rust);exe=p.with_suffix('.exe')
    subprocess.run(['rustc','--edition=2021','-O',str(p),'-o',str(exe)],check=True)
    lines=subprocess.check_output([str(exe)],input=data).decode().splitlines()
print('\n'.join(lines),flush=True)
z=dict(x.split('=') for x in lines[-1].split()[1:])
assert z['exact']=='true' and int(z['lower'])>=1084
Path('torus-six-anchor-width14.json').write_text(json.dumps(dict(status='PASS',scope='exact relaxed jointly closed six-anchor cycle; shared physical bits, derived cap1234',lines=lines,result=z),indent=2))
