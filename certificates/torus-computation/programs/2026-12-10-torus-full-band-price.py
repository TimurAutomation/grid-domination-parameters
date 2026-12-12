"""Physical all-internal pure-run charge, exact backward pair feasibility."""
from pathlib import Path
import hashlib,subprocess,tempfile,struct
root=Path(__file__).resolve().parent
src=root/'2026-12-10-torus-short-band-price.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='86e18e45051e94775f0211e69227fc80555e01b2a2a366087f6d52e172d03c56'
raw=src.read_text(encoding='utf-8-sig')
exec(compile(raw[:raw.index('with tempfile.TemporaryDirectory')],str(src),'exec'))
rust=rust.replace('let mut st=HashMap::<u64,u32>::new();for a in 0..128u64{for b in 0..128u64{st.insert(a|(b<<7),0);}}',r'''
 let mut reach=vec![vec![false;16384];l as usize];
 reach[(l-1)as usize].fill(true);
 for y in (1..l-1).rev(){
  for a in 0..128u32{for b in 0..128u32{
   let sh=if y%2==0{((b<<1)&127)|(b>>6)}else{(b>>1)|((b&1)<<6)};
   let need=127^(a|b|sh);
   for c in 0..128u32{
    if c&need!=need||!reach[(y+1)as usize][(b|(c<<7))as usize]{continue;}
    let z=(a.count_ones()*64+b.count_ones()*8+c.count_ones())as usize;
    if d[3+y as usize*512+z]!=0{reach[y as usize][(a|(b<<7))as usize]=true;break;}
   }
  }}
 }
 let mut st=HashMap::<u64,u32>::new();for a in 0..128u64{for b in 0..128u64{let k=a|(b<<7);if reach[1][k as usize]{st.insert(k,0);}}}
''')
rust=rust.replace('for j in 4..=l-3','for j in 2..l').replace('let len=(j-2).min(5)','let len=j.min(5)')
rust=rust.replace('if c&need!=need{continue;}','if c&need!=need||!reach[j as usize][(b|(c<<7))as usize]{continue;}')
with tempfile.TemporaryDirectory(prefix='torus-full-band-') as tmp:
    path=Path(tmp)/'band.rs';path.write_text(rust);exe=path.with_suffix('.exe')
    subprocess.run(['rustc','--edition=2021','-O',str(path),'-o',str(exe)],check=True)
    for L,cap in [(i,383) for i in range(10,15)]+[(15,560)]:
        tab=count(L,cap)
        if not tab[0]:
            print('PRICE',L,cap,cap+1,0,flush=True);continue
        d=bytearray([L])+bytearray(struct.pack('<H',cap))
        for row in tab:d.extend(bytes(int(k in row) for k in range(512)))
        d.extend(terms)
        lines=subprocess.check_output([str(exe)],input=d).decode().splitlines()
        _,n,v=lines[-1].split()
        print('PRICE',L,cap,v,n,'COUNTS',','.join(row.split()[3] for row in lines[:-1]),flush=True)
