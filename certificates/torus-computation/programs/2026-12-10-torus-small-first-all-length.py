"""Transfer the complete small-width rounded-area census to ALL long odd half-sides.
Check the entire chart bank, moment maxima and y-injectivity, not a length sample.
"""
from pathlib import Path
import ast,hashlib,json
from collections import Counter
root=Path(__file__).resolve().parent
src=root/'2026-12-10-torus-small-first-affine.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='3c4763b1f4c20b6b110b7fecbad8909484f0f6325cb770d6b0a3522c7cf10f00'
tree=ast.parse(src.read_text(encoding='utf-8-sig'))
body=[]
for node in tree.body:
    if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='out' for t in node.targets):break
    body.append(node)
ns={'__file__':str(src)}
exec(compile(ast.Module(body=body,type_ignores=[]),str(src),'exec'),ns)
from itertools import product,combinations
shapes,nb,uni,D,comp=(ns[k] for k in ('shapes','nb','uni','D','comp'))
bank=set();out=[]
for k in range(1,6):
    for B0 in sorted(shapes[k]):
        for sw,s,t in product((False,True),(-1,1),(-1,1)):
            Z={(s*(y if sw else x),t*(x if sw else y)) for x,y in B0}
            a=min(x for x,y in Z);b=min(y for x,y in Z)
            B=tuple(sorted((x-a,y-b) for x,y in Z))
            if B in bank:continue
            bank.add(B)
            if max(x for x,y in B)+3>=18 or max(y for x,y in B)+3>=22:continue
            A=uni(B);U=set(B)|{v for v in uni(B,D) if len(nb(v,D)&set(B))>=2}
            for h in range(4*k-2,len(U)+1):
                for H0 in combinations(sorted(U),h):
                    H=set(H0);S=A|H
                    wx=max(x for x,y in S)-min(x for x,y in S)+1
                    wy=max(y for x,y in S)-min(y for x,y in S)+1
                    if wx+wy>18 or sum(len(nb(v)-S) for v in S)>36:continue
                    out.append((set(B),H,wx,wy))
assert len(out)==166,len(out)
stats=[]
for m,nmin in [(14,22),(18,26)]:
    rows=[(B,H,wx,wy) for B,H,wx,wy in out if wx<m]
    assert len(rows)==166
    ct=Counter();mx=0;span=0
    for B,H,wx,wy in rows:
        E=len(H)-4*len(B)+2
        if E==0:
            s=sum((-1)**y for x,y in H)
            if s:ct['unbalanced']+=1;continue
            mom=abs(sum((-1)**y*y for x,y in H))
            mx=max(mx,mom)
            assert mom<nmin//2,(B,H,mom)
            ct['balanced_moment']+=1
        else:
            # All mandatory receiver options and all tower footprints lie in the
            # y interval of H expanded by four, regardless of torus x aliases.
            # B and NB lie in S; hence this larger bound also covers the cut.
            span=max(span,wy+8)
            assert wy+8<=nmin,(B,H,wy)
            a=Counter();b=Counter()
            assert comp(B,H,m,nmin,a) is None
            assert comp(B,H,m,102,b) is None
            assert a==b,(B,H,a,b)
            ct.update(a);ct['positive_cases']+=1
    assert ct['unbalanced']+ct['balanced_moment']==158
    assert ct['positive_cases']==8
    stats.append(dict(m=m,n_min=nmin,candidates=len(rows),max_balanced_y_moment=mx,max_positive_halo_y_span=span,counts=dict(ct)))
print(json.dumps(dict(status='PASS',scope='all odd-half long dimensions, exact y transfer; not a sampled length inference',stats=stats),indent=2))
Path('torus-small-first-all-length.json').write_text(json.dumps(dict(status='PASS',stats=stats),indent=2))
