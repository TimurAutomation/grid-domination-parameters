"""Only missing local radius4 case; reuse exact existing encoding, no solved reruns."""
from pathlib import Path
import hashlib
p=Path('programs/2026-12-07-rectangle-local-rigidity.py')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='13bd70f55e508871b5a94ba6b67cab9d3f1dbecb1e9aad386429f5671cb25c6b'
s=p.read_text(encoding='utf-8')
assert s.count('for k in (7,11,15,19):')==1
exec(compile(s.replace('for k in (7,11,15,19):','for k in (9,):').replace('workers=3,timeout=18','workers=1,timeout=18'),str(p),'exec'),globals())
