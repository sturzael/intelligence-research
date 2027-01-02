from itertools import permutations
from collections import deque
def nb(p):
    for i in range(len(p)-3):
        yield p[:i]+p[i+1:i+4]+(p[i],)+p[i+4:]
        yield p[:i]+(p[i+3],)+p[i:i+3]+p[i+4:]
def bfs(n):
    g=tuple(range(n));D={g:0};q=deque([g])
    while q:
        p=q.popleft()
        for r in nb(p):
            if r not in D:D[r]=D[p]+1;q.append(r)
    return D
D5=bfs(5)
from collections import Counter
print("S5",sorted(Counter(D5.values()).items()))
for n in (6,7,8):
    m=n-3; T=n*(n-1)//6+1
    # route distance of top three, bottom three
    def route(top):
        # states with free=-1
        g=(-1,)*m+(0,1,2) if top else (0,1,2)+(-1,)*m
        R={g:0};q=deque([g])
        while q:
            p=q.popleft()
            for r in nb(p):
                if r not in R:R[r]=R[p]+1;q.append(r)
        return R
    Rt=route(True);Rb=route(False)
    print(n,"T",T,"route top",sorted(Counter(Rt.values()).items()))
