"""Exact local phase-transition cost via width-four physical strip.
Every real star/square term has nonnegative cost, and exterior bits relaxed
only in the star. Dijkstra is exact in this finite necessary graph.
"""
from pathlib import Path
import ast,hashlib,subprocess,tempfile,struct,json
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
from itertools import product
data=struct.pack('<32768h',*(ns['F'](*p) for p in product(range(4),range(16),range(16),range(16),range(2))))
with tempfile.TemporaryDirectory(prefix='torus-phase-tension-') as tmp:
    exe=Path(tmp)/'tension.exe'
    subprocess.run(['rustc','--edition=2021','-O',str(root/'2026-12-10-torus-phase-tension.rs'),'-o',str(exe)],check=True)
    p=subprocess.run([str(exe)],input=data,capture_output=True,check=True)
    lines=p.stdout.decode().splitlines()
print('\n'.join(lines),flush=True)
rows=[]
for s in lines[1:]:
    assert s.startswith('RESULT ')
    row=dict(v.split('=') for v in s.split()[1:])
    for k in ('sources','settled','cost'):row[k]=int(row[k])
    rows.append(row)
assert len(rows)==2 and rows[0]['cost']<=rows[1]['cost']
Path('torus-phase-tension.json').write_text(json.dumps(dict(status='PASS',scope='exact necessary physical four-column phase transition cost; not full winding closure unless bound sufficient',table=lines[0],rows=rows),indent=2))
