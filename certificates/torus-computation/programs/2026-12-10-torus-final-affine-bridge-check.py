"""Exact original-domain bridge from pure-band prices to complete second affine."""
from pathlib import Path
import ast,hashlib,json
root=Path(__file__).resolve().parents[1]
def pin(name,h):
    b=(root/name).read_bytes();assert hashlib.sha256(b).hexdigest()==h,name
    return b
pinned={
'programs/2026-12-10-torus-pure-band-physical-check.py':'743d4aaf4d943a7b0b93bd9c91a77350a56724f751ea16cf9149ee64f79b94dd',
'programs/2026-12-10-torus-short-band-price.py':'86e18e45051e94775f0211e69227fc80555e01b2a2a366087f6d52e172d03c56',
'programs/2026-12-10-torus-full-band-price.py':'ac1093166f17ece22d9eeda91abca2494ba4f519f69e43205e4399741ca7df6e',
'torus-WEIGHTED-PURE-GAP-20261210.md':'3db5803704a99503577a1c81b9e69f7a1bf8d41368816e8236fd7ad35391b5df',
'torus-GROUPED-PHASE-CYCLE-20261210.md':'312507b0100b7c29ae22a3cf19f68b20bd54f53fa8850c23566588fe6d59bdf1',
'torus-SMALL-WIDTH-DELTA1-PURE-BAND-20261210.md':'2270f7229424b137517e7372db5a12cbd55aafe04e11922a6a718851acc614b5',
'torus-SPAN-PHASE-TENSION-20261210.md':'17e6c08c99be800bc810cf64456bbdc2771b66e60bf7e760db99845be0e6347c',
'torus-THREE-ADJACENT-SEAMS-20261209.md':'d6eef4111bc0ab1c728d4b6ee0cd55be9eed8f463e165769bebb413ccc021645',
}
for k,h in pinned.items():pin(k,h)
profile=json.loads(pin('evidence/torus-span-waste-profile-20261210/inputs/torus-span-waste-profile.json','05c6f1c37e131526b9f24c6c3c1bfe63f3adb423793cea62ab0aab4db4739701'))
r=next(x for x in profile['cases'] if x['a']==7 and x['mode']=='no_remote')['survivors']
assert len(r)==56 and min(x['d'] for x in r)==6 and max(x['l'] for x in r)==30
# Frozen exact completed full-band computation receipt b14adfb3-0405-4cfa-9a39-f755c2ad84a9.
# The cap+1 entries are lower bounds, never claims of attainment.
local={10:40,11:208,12:376,13:384,14:384,15:561,17:720,28:768,29:1104,30:1440}
# All charges concern terms with centre inside the respective actual run.
# Disjoint partition of a run therefore permits exact superadditive closure.
p=[0]*31
for L in range(1,31):
    p[L]=max(p[L-1],local.get(L,0),max((p[a]+p[L-a] for a in range(1,L)),default=0))
assert p[27]>=937
single=[]
for C in range(38,73,2):
    B=2880-40*C;assert p[30]>B
    L=max(l for l in range(30) if p[l]<=B)
    single.append([C,B,L,C//2-14+L])
assert max(t[-1] for t in single)==38,single
mixed=[]
for C in range(58,73,2):
    B=2880-40*C;assert p[15]>B
    L=max(x+y for x in range(15) for y in range(15) if p[x]+p[y]<=B)
    mixed.append([C,B,L,C//2-17+L])
assert max(t[-1] for t in mixed)==38,mixed
planar=[]
for l in range(24,31):
    L=40-l;B=2880-80*(6+l)
    assert p[L]>B
    planar.append([l,L,B,p[L]])
# Independent literal check of row-mask incidence by union of singletons.
for y in (0,1):
    for which in range(3):
        for i in range(7):
            a,b,c=(1<<i if which==j else 0 for j in range(3))
            sh=((b<<1)&127)|(b>>6) if y%2==0 else (b>>1)|((b&1)<<6)
            sig=a|b|c|sh
            tower_y=y+which-1;tower_x=2*i+(1-tower_y)%2
            expect=0
            for j in range(7):
                x=2*j+y%2
                if min((x-tower_x)%14,(tower_x-x)%14)+abs(y-tower_y)==1:
                    expect|=1<<j
            assert sig==expect
# Reuse only proven constructor functions, not the old all-band sweep.
src=pin('programs/2026-12-09-torus-three-adjacent-seams.py','c8537045ddd79eea43a01d83d4284368012d3605a70ba5eed6988d9a9e386b51')
tree=ast.parse(src.decode('utf-8-sig'));ns={}
exec(compile(ast.Module(body=[node for node in tree.body if isinstance(node,(ast.Import,ast.ImportFrom,ast.FunctionDef))],type_ignores=[]),'seams','exec'),ns)
a=7;blocks=[ns['align'](a,i) for i in range(3)];endpoints=[]
for n in [40,44]:
    rows=ns['make'](a,n//2,4,blocks)
    ns['literal'](a,rows);ns['explicit_metric'](a,rows)
    mass=sum(x.bit_count() for x in rows);area=14*n//8
    assert mass==area+2
    endpoints.append(dict(m=14,n=n,source=[area,2*n],before=[area+1,area+2],after=[mass,mass],rows=rows))
print(json.dumps(dict(status='PASS',scope='unrestricted width14 n>=40 divisible4 lower; second affine all odd a>=3 exact, original upper witnesses at40/44',price=p,single=single,mixed=mixed,planar=planar,endpoints=endpoints),indent=2))
