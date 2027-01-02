from samples import simulate
from itertools import product,combinations,combinations_with_replacement
from collections import Counter
# All 729 raw one-register descriptions on R05 training pairs.
rules=list(product(tuple(product((-1,0,1),repeat=2)),repeat=3))
zero=(0,)*729
states={'':zero}
def get(w):
 if w not in states:
  i=int(w[-1])
  states[w]=tuple(x*r[i][0]+r[i][1] for x,r in zip(get(w[:-1]),rules))
 return states[w]
pairs=[]
for g in (3,4,5):
 for cell in simulate(g,2)[0]:
  for a,b in combinations(cell,2):
   for x,y in product(a,b):
    pairs.append((max(len(x),len(y)),len(x)+len(y),g,x,y))
edges={}
for _,__,g,x,y in sorted(pairs):
 m=sum(1<<i for i,(a,b) in enumerate(zip(get(x),get(y))) if a==b)
 if m: edges.setdefault(m,(g,x,y))
C=(1<<729)-1
print('distinct',len(edges),'top',[(e.bit_count(),edges[e]) for e in sorted(edges,key=int.bit_count,reverse=True)[:6]])
# Retain inclusion maximal collisions. Use row sets to avoid a giant matrix.
maximal=[]
for e in sorted(edges,key=int.bit_count,reverse=True):
 if not any((m&e)==e for m in maximal):
  maximal.append(e)
print('maximal count',len(maximal))
def cover(fam,verbose):
 uncovered=[C]*729
 chosen=[]
 while any(uncovered):
  best=0;pick=0
  for m in fam:
   count=sum((r&m).bit_count() for i,r in enumerate(uncovered) if r and (m>>i)&1)
   if count>best:best=count;pick=m
  if not best:break
  chosen.append(pick)
  for i in range(729):
   if (pick>>i)&1:uncovered[i] &= ~pick
 if verbose:
  print("remaining",sum(r.bit_count() for r in uncovered),"witnesses",len(chosen),[edges[m] for m in chosen][:20])
 return chosen,uncovered
sel,_=cover(maximal,True)
for g in [3,4,5]:
 cover([e for e in edges if edges[e][0]==g],True)
if len(sel)<16:
 print(sorted(set(sum((1<<j) for j,m in enumerate(sel) if (m>>i)&1) for i in range(729))))
