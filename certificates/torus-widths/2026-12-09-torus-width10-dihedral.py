import json, pathlib, subprocess, tempfile
p=pathlib.Path(__file__).with_suffix('.rs')
with tempfile.TemporaryDirectory() as td:
    exe=pathlib.Path(td)/'replay.exe'
    subprocess.run(['rustc','-O',str(p),'-o',str(exe)],check=True)
    s=subprocess.check_output([str(exe)],text=True)
print(s)
assert 'PASS states=20287 edges=11023321 zero=94108 core=7' in s
pathlib.Path('result.json').write_text(json.dumps({'status':'PASS','replay':s,'theorem':'width 10, all n>=5; exceptions from prior exact widths 5..9'},indent=2),encoding='utf-8')
