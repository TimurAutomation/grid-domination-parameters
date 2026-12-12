"""Shared-endpoint phase closure (K6 whole-group / Snub exact complement transfer).
Independent exterior minimization only weakens each actual term.
A cyclic strip must return to the SAME physical state, not two independent endpoints.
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
rust=b.decode().split(' // Exact multi-source Dijkstra')[0]+r'''
 const CAP:u32=160; let n=size*2;
 // Exact shortest path from a phase set, both orientations. Reverse edge
 // reconstructs the previous 5-row word and the actual same physical charge.
 let dist_fn=|full:bool,rev:bool|{
  let mut d=vec![INF;n];let mut heap=BinaryHeap::new();
  for z in 0..n{if pure(z%size,z/size,full,true){d[z]=0;heap.push(Reverse((0u32,z)));}}
  while let Some(Reverse((v,z)))=heap.pop(){
   if v!=d[z]||v>CAP{continue;}
   let s=z%size;let p=(1-z/size)*size;
   for r in 0..16{
    let (t,w)=if !rev{
     (p+(s>>4)+(r<<16),costs[inner(s,r)])
    }else{
     let prev=((s<<4)&(size-1))|r;
     (p+prev,costs[inner(prev,s>>16)])
    };
    let a=v+w;if a<=CAP&&a<d[t]{d[t]=a;heap.push(Reverse((a,t)));}
   }
  }
  d
 };
 let f=dist_fn(true,false);let fr=dist_fn(true,true);
 let e=dist_fn(false,false);let er=dist_fn(false,true);
 let mut ids=vec![usize::MAX;n];let mut states=Vec::new();
 for z in 0..n{
  // On a cycle through both phase sets, z lies on one of the two arcs.
  // The actual arc lengths bound all four relevant distance sums.
  if f[z]+fr[z]>CAP||e[z]+er[z]>CAP{continue;}
  if (f[z]+er[z]).min(e[z]+fr[z])+42>CAP{continue;}
  ids[z]=states.len();states.push(z);
 }
 println!("FILTER states={} full={} empty={}",states.len(),
  states.iter().filter(|&&z|pure(z%size,z/size,true,true)).count(),
  states.iter().filter(|&&z|pure(z%size,z/size,false,true)).count());
 // Edges on a feasible cycle must obey the same remaining-budget bound.
 let mut adj=vec![Vec::<(usize,u32)>::new();states.len()];
 let mut rev=vec![Vec::<(usize,u32)>::new();states.len()];
 let mut edges=0usize;
 for (i,&z) in states.iter().enumerate(){
  let s=z%size;let p=(1-z/size)*size;
  for r in 0..16{
   let t=p+(s>>4)+(r<<16);let j=ids[t];let w=costs[inner(s,r)];
   if j==usize::MAX||w>CAP{continue;}
   if f[z]+w+fr[t]>CAP||e[z]+w+er[t]>CAP{continue;}
   if (f[z]+w+er[t]).min(e[z]+w+fr[t])+42>CAP{continue;}
   adj[i].push((j,w));rev[j].push((i,w));edges+=1;
  }
 }
 // SCCs of zero arcs permit exact contraction: every ordered pair inside
 // has a zero path, and the original phase bit was retained in the state.
 let mut visited=vec![false;states.len()];let mut order=Vec::new();
 for i in 0..states.len(){
  if visited[i]{continue;}visited[i]=true;
  let mut stack=vec![(i,0)];
  while let Some((u,k))=stack.pop(){
   if k==adj[u].len(){order.push(u);continue;}
   stack.push((u,k+1));let(v,w)=adj[u][k];
   if w==0&&!visited[v]{visited[v]=true;stack.push((v,0));}
  }
 }
 let mut comp=vec![usize::MAX;states.len()];let mut nc=0usize;
 for &i in order.iter().rev(){
  if comp[i]!=usize::MAX{continue;}comp[i]=nc;let mut stack=vec![i];
  while let Some(u)=stack.pop(){
   for &(v,w) in &rev[u]{if w==0&&comp[v]==usize::MAX{comp[v]=nc;stack.push(v);}}
  }nc+=1;
 }
 let mut a=vec![Vec::<(usize,u32)>::new();nc];let mut full=vec![false;nc];let mut empty=vec![false;nc];
 for (i,&z) in states.iter().enumerate(){
  let u=comp[i];full[u]|=pure(z%size,z/size,true,true);empty[u]|=pure(z%size,z/size,false,true);
  for &(j,w) in &adj[i]{let v=comp[j];if u!=v{a[u].push((v,w));}}
 }
 for q in &mut a{q.sort_unstable();q.dedup_by_key(|x|x.0);}
 let roots:Vec<_>=(0..nc).filter(|&i|full[i]).collect();
 println!("QUOTIENT edges={} components={} roots={} empty={}",edges,nc,roots.len(),empty.iter().filter(|&&v|v).count());
 // Exact closed paths, recording whether the empty phase was visited.
 // Cost < best is sufficient to improve; a lower bound CAP+1 when none.
 let mut best=CAP+1;let mut visited_states=0u64;let mut done=0usize;
 let mut d=vec![INF;nc*2];let mut touched=Vec::new();
 for &root in &roots{
  if empty[root]{best=0;break;}
  let mut heap=BinaryHeap::new();d[root]=0;touched.push(root);heap.push(Reverse((0u32,root)));
  while let Some(Reverse((v,z)))=heap.pop(){
   if v!=d[z]||v>=best{continue;}visited_states+=1;
   let u=z%nc;let seen=z/nc!=0;
   if u==root&&seen{best=v;break;}
   for &(j,w) in &a[u]{
    let t=j+if seen||empty[j]{nc}else{0};
    let q=v+w;if q<best&&q<d[t]{if d[t]==INF{touched.push(t);}d[t]=q;heap.push(Reverse((q,t)));}
   }
  }
  for t in touched.drain(..){d[t]=INF;}
  done+=1;
  // 84 is an analytic lower from the previously proved two disjoint
  // directed transitions; finding it is an exact relaxation optimum.
  if best<=84{assert_eq!(best,84);break;}
 }
 println!("RESULT cap={} lower={} exact={} roots_checked={} roots_total={} states_visited={}",CAP,best,(best<=CAP||done==roots.len()),done,roots.len(),visited_states);
}
'''
with tempfile.TemporaryDirectory(prefix='torus-closed-phase-') as tmp:
    p=Path(tmp)/'cycle.rs';p.write_text(rust);exe=p.with_suffix('.exe')
    subprocess.run(['rustc','--edition=2021','-O',str(p),'-o',str(exe)],check=True)
    lines=subprocess.check_output([str(exe)],input=data).decode().splitlines()
print('\n'.join(lines),flush=True)
z=dict(x.split('=') for x in lines[-1].split()[1:])
assert z['exact']=='true' and int(z['lower'])>=84
Path('torus-closed-phase-cycle.json').write_text(json.dumps(dict(status='PASS',scope='exact relaxed cyclic phase-changing strip lower through common state, cap160',lines=lines,result=z),indent=2))
