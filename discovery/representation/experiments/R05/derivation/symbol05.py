from samples import simulate
from itertools import product,combinations
ops=list(product((-1,0,1),repeat=3))
def simulateReg(w,op):
 x=(1,0,0,0)
 for i in map(int,w):
  x=tuple(v*op[i]+int(j==i+1) for j,v in enumerate(x))
 return x
pairs=[]
for cell in simulate(4,2)[0]:
 for a,b in combinations(cell,2):
  for x,y in product(a,b):
   pairs.append((max(len(x),len(y)),len(x)+len(y),x,y))
rows={}
states={}
for _,__,x,y in sorted(pairs):
 for w in (x,y):
  if w not in states: states[w]=tuple(simulateReg(w,o) for o in ops)
 m=sum(1<<i for i in range(27) if states[x][i]==states[y][i])
 if m:rows.setdefault(m,(x,y))
target={(i,j) for i in range(27) for j in range(i,27)}
greedy=[]
while target:
 m=max(rows,key=lambda m:sum((m>>i)&(m>>j)&1 for i,j in target))
 after={(i,j) for i,j in target if not (m>>i)&(m>>j)&1}
 if after==target:break
 greedy.append((rows[m],len(after)))
 target=after
print(greedy,[(ops[i],ops[j]) for i,j in sorted(target)][:30])
from functools import lru_cache
maximal=[]
for m in sorted(rows,key=int.bit_count,reverse=True):
 if not any((a&m)==m for a in maximal):
  maximal.append(m)
columns=[(i,j) for i in range(27) for j in range(i,27)]
covers=[sum(1<<k for k,(i,j) in enumerate(columns) if (m>>i)&(m>>j)&1) for m in maximal]
options=[[i for i,m in enumerate(covers) if (m>>j)&1] for j in range(len(columns))]
order=sorted(range(len(columns)),key=lambda j:len(options[j]))
@lru_cache(None)
def solve(t,k):
 if t==0:return ()
 if k==0:return
 b=next(j for j in order if (t>>j)&1)
 for m in sorted(options[b],key=lambda i:-(covers[i]&t).bit_count()):
  q=solve(t&~covers[m],k-1)
  if q is not None:return (m,*q)
for k in range(1,11):
 z=solve((1<<len(columns))-1,k)
 if z:
  print(len(maximal),'selected',[(rows[maximal[i]],maximal[i].bit_count()) for i in z]);break
for x in z:
 print(rows[maximal[x]],'noncolliding', [o for i,o in enumerate(ops) if not (maximal[x]>>i)&1])
print(sorted({tuple(i for i,t in enumerate(z) if (maximal[t]>>j)&1) for j in range(27)}))
