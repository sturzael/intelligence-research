# Independent program checks of the finite claims in PROOF.md (does not use the certificates).
from itertools import permutations
from collections import deque
def nb(p):
    for i in range(len(p)-3):
        yield p[:i]+p[i+1:i+4]+(p[i],)+p[i+4:]
        yield p[:i]+(p[i+3],)+p[i:i+3]+p[i+4:]
def bfs(g):
    D={g:0};q=deque([g])
    while q:
        p=q.popleft()
        for r in nb(p):
            if r not in D:D[r]=D[p]+1;q.append(r)
    return D
T=lambda n:n*(n-1)//6+1
# 1. routing lemma, n=6..18, exact maxima
for n in range(6,19):
    D=bfs((0,)*(n-3)+(1,2,3)); bad=(3,2,1)+(0,)*(n-3)
    assert len(D)==n*(n-1)*(n-2) and max(v for s,v in D.items() if s!=bad)==n-2 and D[bad]==n-1
print("routing lemma: n=6..18 ok, both bounds are attained")
# 2. doubly bad block with indistinguishable middle: 2n-7 is enough, n=6..12
for n in range(6,13):
    d=bfs((1,2,3)+(0,)*(n-6)+(4,5,6))[(6,5,4)+(0,)*(n-6)+(3,2,1)]; print("doubly bad n",n,"distance (middle blank)",d,"2n-7 =",2*n-7); assert d<=2*n-7
# 3. bases 6,7,8 and the reductions used for 7 and 8
for n in (6,7,8): D=bfs(tuple(range(n))); assert len(D)==len(list(permutations(range(n)))) and max(D.values())==T(n)
print("S6,S7,S8 maxima ok")
def red(n,opts):
    R=[(lo,hi,b,bfs(tuple(range(lo))+(-1,)*(n-lo-hi)+tuple(range(n-hi,n)))) for lo,hi,b in opts]
    return sum(all(r[tuple(x if x<lo or x>=n-hi else -1 for x in p)]>b for lo,hi,b,r in R) for p in permutations(range(n)))
print("n=7 not reduced to S6:",red(7,[(0,1,2),(1,0,2)]),"  n=8 not reduced to S6:",red(8,[(0,2,4),(1,1,4),(2,0,4)]))
# 4. lower-bound witness: inversions, and its true distance for n=6..8
for n in range(2,60):
    r=list(range(n-1,-1,-1)); w=r if n%3==2 else r[:-2]+[0,1]
    i=sum(w[a]>w[b] for a in range(n) for b in range(a+1,n)); t=n*(n-1)//6
    assert i==n*(n-1)//2-(n%3!=2) and min(k for k in range(9999) if 3*k>=i and (k-i)%2==0)==t+1
for n in (6,7,8):
    r=list(range(n-1,-1,-1)); w=r if n%3==2 else r[:-2]+[0,1]; assert bfs(tuple(range(n)))[tuple(w)]==T(n)
print("lower-bound witness: bound n(n-1)/6+1 for n=2..59; true distance equals it for n=6,7,8")
# 5. growth identities
assert all(T(n)-T(n-3)==n-2 for n in range(3,500)) and all(T(n)-T(n-6)==2*n-7 for n in range(6,500)); print("identities ok")
