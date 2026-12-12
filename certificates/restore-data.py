"""Restore identical input banks in a scratch copy; never change the distribution."""
from pathlib import Path
import argparse,hashlib,json,shutil
def materialize(root, out, prefix=""):
    root=Path(root); out=Path(out)
    alias=json.loads((root/"certificates/data-aliases.json").read_bytes())
    for name,row in alias.items():
        if prefix and not name.startswith(prefix):continue
        source=root/row["source"]
        rel=name[len(prefix):] if prefix else name
        dest=out/rel
        data=source.read_bytes()
        assert len(data)==row["bytes"] and hashlib.sha256(data).hexdigest()==row["sha256"],name
        dest.parent.mkdir(parents=True,exist_ok=True)
        assert not dest.exists(),name
        dest.write_bytes(data)
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("destination",type=Path);a=p.parse_args()
    root=Path(__file__).resolve().parents[1]
    out=a.destination.resolve()
    if out.exists():raise SystemExit("Choose a new scratch directory.")
    shutil.copytree(root,out,ignore=shutil.ignore_patterns(".git"))
    materialize(root,out)
    print("Restored all identical input paths in",out)
