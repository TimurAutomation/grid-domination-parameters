"""Replay old complete cut18 census with same-component replacement, and exact new bridge arithmetic."""
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
raw=(root/'2026-12-10-torus-cut18-conversion.py').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='5b7e39daa969b0154c88135e0567b6d21185a139a25c5d2ff20414059c189b24'
s=raw.decode()
assert s.count('A=sorted(uni(U))')==1
s=s.replace('A=sorted(uni(U))','A=sorted(uni(B))')
env={};exec(compile(s,'frozen-cut18-restricted-NB','exec'),env)
assert env['total']==37
for r in env['reports']:
    for d in r['details']:
        assert set(d['added'])<=env['uni'](d['B'])
        assert set(d['H'])<=env['uni'](d['added'])
        assert len(d['added'])<=r['k']
p=root.parent/'evidence'/'torus-small-affine-cut54-20261210'/'inputs'/'torus-small-affine-cut54.json'
b=p.read_bytes()
assert hashlib.sha256(b).hexdigest()=='274bf288751aeb4f591990296fab7739ca4e45ae97426c7a4a0318b8a12f740f'
j=json.loads(b);assert j['old_count']==404 and j['old_nodes']==3141 and j['max_old_halo']==23 and not j['old_survivors']
assert (j['B_words'],j['hole_words'],j['new_classes'])==(3430,6622,0)
assert len(j['boxes'])==16
for a in range(11,1001,2):
    n=4*a+12
    assert 8*a>72 and 10*a>88
    assert 2*a+32<n and a+42<n and 2*a+31<n and 2*a+33<n
    assert 45-a<n and 46<n
    if a>=13:
        assert 68-4*a<=16 and 4*a+4>54
        assert 2*(a+9)+36-2*a==54<n
assert 4+8+16+24==52<56
assert 3*18+11==65 and 5+25+3*12==66
print(json.dumps(dict(status='PASS',restricted_NB_cases=37,actual_torus_cut52_cases=404,narrow_B_words=3430,narrow_H_words=6622,narrow_survivors=0,exact_affine='odd a>=13',general_lower='odd a>=13,n divisible4,n>=4a+12; a11,n divisible4,n>=68',a11_remaining='both pure types: same-type block or one remote pure overlap',scope='complete analytic bridge in torus-SMALL-WINDING-20261210.md'),indent=2))
