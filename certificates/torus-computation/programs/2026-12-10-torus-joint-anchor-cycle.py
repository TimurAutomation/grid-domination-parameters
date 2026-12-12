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
 let mut costs=vec![INF;size];let mut left=vec![u16::MAX;size*4];let mut right=left.clone();
 for q in 0..size {
  let b=spread(q as u32);let sc=square(&tab,b);
  for e in 0..16{
   if let Some(z)=star(&tab,b|ex[e],&near,&far){
    let z=z+sc;assert!(z<u16::MAX as u32);
    costs[q]=costs[q].min(z);
    // ext order x=-2 at y0,y1; x=3 at y0,y1.
    left[4*q+(e&3)]=left[4*q+(e&3)].min(z as u16);
    right[4*q+(e>>2)]=right[4*q+(e>>2)].min(z as u16);
   }
  }
 }
 // If two actual adjacent anchors together cost <=320, each costs <=236
 // because every individual cyclic strip costs >=84.
 const IND:u32=236;const CAP:u32=320;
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
 let keep=|z:usize| f[z]+fr[z]<=IND&&e[z]+er[z]<=IND&&(f[z]+er[z]).min(e[z]+fr[z])+42<=IND;
 let edge_keep=|z:usize,t:usize,w:u32| f[z]+w+fr[t]<=IND&&e[z]+w+er[t]<=IND&&(f[z]+w+er[t]).min(e[z]+w+fr[t])+42<=IND;
 println!("INDIVIDUAL kept={}",(0..n).filter(|&z|keep(z)).count());
 // Full joint state: five rows of five physical bits and one phase bit.
 // Construct every compatible pair of retained individual states.
 fn sub(s:u32,shift:usize)->usize{
  (0..5).map(|j|(((s>>(5*j+shift))&15)as usize)<<(4*j)).sum()
 }
 let mut states=Vec::<u32>::new();let mut map=std::collections::HashMap::<u32,usize>::new();
 for z in 0..n{
  if !keep(z){continue;}
  let s=z%size;let ph=z/size;
  for v in 0u32..32{
   let joint=(0..5).map(|j|(((s>>(4*j))&15)as u32|(((v>>j)&1)<<4))<<(5*j)).sum::<u32>();
   let z2=(1-ph)*size+sub(joint,1);
   if keep(z2){
    let key=joint|((ph as u32)<<25);
    assert!(map.insert(key,states.len()).is_none());states.push(key);
   }
  }
 }
 println!("JOINT states={}",states.len());
 let mut adj=vec![Vec::<(usize,u32)>::new();states.len()];
 let mut rev=vec![Vec::<(usize,u32)>::new();states.len()];
 let mut full=vec![false;states.len()];let mut empty=full.clone();let mut edges=0usize;
 for(i,&key)in states.iter().enumerate(){
  let ph=(key>>25)as usize;let s=key&((1<<25)-1);let a=sub(s,0);let b=sub(s,1);
  // Known exterior bit of each adjacent anchor for the middle row.
  let row=(s>>10)&31;let ea=((row>>4)&1)as usize;let eb=(row&1)as usize;
  let sig_a=signal(a)|ea*8;let sig_b=signal(b)|eb;
  for ft in [true,false]{
   let want=if (ph==0)==ft{5}else{10};
   let want_b=15^want;
   // Unknown leftmost / rightmost outside receiver may receive external witness.
   let ok=(sig_a&14)==(want&14)&&(sig_b&7)==(want_b&7)&&
     sig_a&!want&15==0&&sig_b&!want_b&15==0&&
     ((s>>10)&15)as usize&want==0&&((s>>11)&15)as usize&want_b==0;
   if ft{full[i]=ok;}else{empty[i]=ok;}
  }
  for r in 0u32..32{
   let t=(s>>5)|(r<<20);let nk=t|(((1-ph)as u32)<<25);
   let Some(&j)=map.get(&nk)else{continue;};
   let ra=(r&15)as usize;let rb=(r>>1)as usize;
   let ia=inner(a,ra);let ib=inner(b,rb);
   let w1=costs[ia];let w2=costs[ib];
   if !edge_keep(ph*size+a,(1-ph)*size+sub(t,0),w1)||
      !edge_keep((1-ph)*size+b,ph*size+sub(t,1),w2){continue;}
   let east=(((s>>14)&1)|(((s>>19)&1)<<1))as usize;
   let west=(((s>>10)&1)|(((s>>15)&1)<<1))as usize;
   let ca=right[ia*4+east];let cb=left[ib*4+west];
   if ca==u16::MAX||cb==u16::MAX{continue;}
   let w=ca as u32+cb as u32;
   if w>CAP{continue;}
   adj[i].push((j,w));rev[j].push((i,w));edges+=1;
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
 let mask:Vec<_>=(0..states.len()).map(|i|ff[i]+fb[i]<=CAP&&ee[i]+eb[i]<=CAP&&(ff[i]+eb[i]).min(ee[i]+fb[i])+84<=CAP).collect();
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
  if best<=168{assert_eq!(best,168);break;}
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
assert z['exact']=='true' and int(z['lower'])>=168
Path('torus-joint-anchor-cycle.json').write_text(json.dumps(dict(status='PASS',scope='exact relaxed jointly closed adjacent-anchor cycle; shared physical bits, derived cap320',lines=lines,result=z),indent=2))
