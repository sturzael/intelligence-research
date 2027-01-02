# symbolic word a b c T x -> b c a T x ; T a block of size m-2 (never cut)
from collections import deque
s=('a','b','c','T','x');g=('b','c','a','T','x')
def nb(s):
  for w in (0,1):
    win=s[w:w+4]
    if 'T' not in win: continue
    if win[0]!='T': yield 'L%d'%(w+1),s[:w]+win[1:]+win[:1]+s[w+4:]
    if win[-1]!='T': yield 'R%d'%(w+1),s[:w]+win[-1:]+win[:-1]+s[w+4:]
q=deque([s]);p={s:None}
while q:
  u=q.popleft()
  for n,v in nb(u):
    if v not in p:p[v]=(u,n);q.append(v)
print(len(p), g in p)
w=[];u=g
while p.get(u):w.append((p[u][1],u));u=p[u][0]
for z in reversed(w):print(z)
