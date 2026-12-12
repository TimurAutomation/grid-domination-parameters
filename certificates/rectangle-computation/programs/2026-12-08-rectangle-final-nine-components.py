from pathlib import Path
import json,numpy as np
from collections import Counter,defaultdict
d=json.loads(Path('rectangle-final-nine-collars.json').read_bytes())
for name,data in d.items():
 m,n=map(int,name.split('x'))
 groups=Counter(tuple(k for k,v in row) for row in data['collars'])
 print(name,'collars',len(data['collars']),'shapes',len(groups),flush=True)
 for f,count in groups.most_common(12):
  U=set(range(m*n))-set(f);N=[]
  for k in range(m*n):
   i,j=divmod(k,n);q={k}
   if i:q.add(k-n)
   if i+1<m:q.add(k+n)
   if j:q.add(k-1)
   if j+1<n:q.add(k+1)
   N.append(q)
  A={k:set() for k in U}
  for q in N:
   z=q&U
   for k in z:A[k].update(z)
  comps=[]
  while U:
   st={U.pop()};q=st.copy()
   while q:
    z=set().union(*(A[k] for k in q))&U;U-=z;st|=z;q=z
   ii,jj=zip(*(divmod(k,n) for k in st));h=max(ii)-min(ii)+1;w=max(jj)-min(jj)+1
   comps.append((len(st),h,w))
  print(' ',count,sorted(comps),flush=True)
