import csv,numpy as np
from pathlib import Path
rows=list(csv.DictReader(Path('rows.csv').open()))
assert len(rows)==4536
for t in [.85,.95,.97]:
 for a in ['comparison','old','distill','pixels','fixed','shuffle']:
  q=[r for r in rows if r['arm']==a and r['mode']=='normal' and r['split']=='test']
  v=[next((k for k in [2,4,8,16,32] if float(r[f'k{k}'])>=t),33) for r in q]
  assert len(q)==144
  if t==.85: assert all(int(r['first'])==n for n,r in zip(v,q))
  print(t,a,len(q),round(np.minimum(v,32).mean(),3),v.count(33),v.count(2))
