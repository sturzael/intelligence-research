# which permutations of range n (n=7,8) are NOT covered by "send some top t and bottom b to place cheaply, then S_(n-t-b)"
from base import nb
from itertools import permutations
from collections import deque,Counter
def route(n,lo,hi):
    g=tuple(range(lo))+(-1,)*(n-lo-hi)+tuple(range(n-hi,n))
    R={g:0};q=deque([g])
    while q:
        p=q.popleft()
        for r in nb(p):
            if r not in R:R[r]=R[p]+1;q.append(r)
    return R
dia={6:6,7:8}
for n in (7,8):
    T=n*(n-1)//6+1; rs=[]
    for m in (6,7):
        for lo in range(0,n-m+1):
            if m<n: R=route(n,lo,n-m-lo); rs.append((lo,n-m-lo,T-dia[m],R)); print(n,"lo",lo,"hi",n-m-lo,"budget",T-dia[m],Counter(R.values()))
    bad=[]
    for p in permutations(range(n)):
        if not any(R[tuple(x if (x<lo or x>=n-hi) else -1 for x in p)]<=b for lo,hi,b,R in rs): bad.append(p)
    print(n,"uncovered",len(bad))
    print(Counter(tuple(x if (x<2 or x>=n-2) else -1 for x in p) for p in bad))
