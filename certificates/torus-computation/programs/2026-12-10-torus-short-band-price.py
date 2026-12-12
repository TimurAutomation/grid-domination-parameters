"""Exact short pure-band price via same physical slack table, no solver."""
from pathlib import Path
import hashlib,subprocess,tempfile
root=Path(__file__).resolve().parent
src=root/'2026-12-10-torus-pure-band-physical-check.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='743d4aaf4d943a7b0b93bd9c91a77350a56724f751ea16cf9149ee64f79b94dd'
raw=src.read_text(encoding='utf-8-sig')
prefix=raw[:raw.index('tab=count_triples')]
exec(compile(prefix,str(src),'exec'),{'__file__':str(src)}) if False else None
# Execute only definitions in a private namespace; no old sweep.
ns={'__file__':str(src)}
exec(compile(prefix,str(src),'exec'),ns)
count=ns['count_triples']
from itertools import product
import struct
terms=bytearray()
a=ns['ns']
for k,fn,sup in [(0,a['star'],a['star_support']),(1,a['sq'],a['square_support'])]:
    for phase in (0,1):
        pp=sorted((x,y) for x,y in sup if (x+y)%2==phase);terms.append(len(pp))
        for x,y in pp:terms.extend(struct.pack('bb',x,y))
        for mask in range(1<<len(pp)):
            T={v for i,v in enumerate(pp) if mask>>i&1}
            terms.extend(struct.pack('<h',fn(lambda x,y:(x,y) in T)))
rust=raw.split("rust=r'''",1)[1].split("'''",1)[0]
rust=rust.replace('let mut p=27*512;', 'let l=d[0]as i32;let cap=u16::from_le_bytes([d[1],d[2]])as u32;let mut p=3+l as usize*512;')
rust=rust.replace('for j in 4..=24i32','for j in 4..=l-3')
rust=rust.replace('d[y as usize*512+z]','d[3+y as usize*512+z]')
rust=rust.replace('total>720','total>cap').replace('unwrap_or(721)','unwrap_or(cap+1)')
rust=rust.replace('println!("RESULT {}",st.len());','println!("RESULT {} {}",st.len(),st.values().min().copied().unwrap_or(cap+1));')
with tempfile.TemporaryDirectory(prefix='torus-short-band-') as tmp:
    path=Path(tmp)/'band.rs';path.write_text(rust);exe=path.with_suffix('.exe')
    subprocess.run(['rustc','--edition=2021','-O',str(path),'-o',str(exe)],check=True)
    for L,cap in [(i,383) for i in range(10,15)]+[(15,560),(16,560)]:
        tab=count(L,cap)
        if not tab[0]:
            print('PRICE',L,cap,cap+1,0,flush=True);continue
        d=bytearray([L])+bytearray(struct.pack('<H',cap))
        for row in tab:d.extend(bytes(int(k in row) for k in range(512)))
        d.extend(terms)
        lines=subprocess.check_output([str(exe)],input=d).decode().splitlines()
        _,n,v=lines[-1].split()
        print('PRICE',L,cap,v,n,flush=True)
