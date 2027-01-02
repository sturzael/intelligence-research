"""smallest N such that any g groups whose slots can occur together in some larger system fit: sum over groups of (fewest machines that make 'more than t/d of N') <= N. thesis C.1 takes g = 3."""
from itertools import product
def need(t, d, N): return t * N // d + 1
for g in (2, 3, 4):
    row = []
    for d in range(2, 9):
        N = next(N for N in range(1, 60) if all(sum(need(t, d, N) for t in ts) <= N for ts in product(range(d), repeat=g) if sum(ts) <= d - 1))
        row.append((d, N))
    print(g, 'groups:', row, 'formula (g-1)d+1:', all(N == (g - 1) * d + 1 for d, N in row))
