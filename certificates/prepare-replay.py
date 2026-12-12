from pathlib import Path
import argparse,json,shutil,subprocess,sys,runpy
p=argparse.ArgumentParser()
p.add_argument("stage");p.add_argument("output",type=Path);p.add_argument("--run",action="store_true");a=p.parse_args()
root=Path(__file__).resolve().parent
s=json.loads((root/"replay-stages.json").read_text())[a.stage]
out=a.output.resolve()
if out.exists():raise SystemExit("Choose a new output directory")
shutil.copytree(root/s["family"],out)
restore=runpy.run_path(str(root/"restore-data.py"))["materialize"]
restore(root.parent,out,"certificates/"+s["family"]+"/")
if s["bank"]:
    for f in (out/s["bank"]).iterdir():
        if f.is_file():shutil.copy2(f,out/f.name)
entry=out/s["entry"];assert entry.is_file()
print(entry)
if a.run:subprocess.run([sys.executable,str(entry)],cwd=out,check=True)
