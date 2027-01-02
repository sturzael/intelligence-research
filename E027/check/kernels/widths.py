"""What is the smallest width B with room for a copy of every system, when each of `groups` groups must get at least the slot it had?
A group of m machines out of n has slot ceil(d*m/n), as `slot` in Base.lean and as the paper's slots (which count from 0). The groups may leave machines over."""
from itertools import product

def slot(d, n, m): return -(-d * m // n)
def room(d, B, s): return next(m for m in range(B + 1) if slot(d, B, m) >= s)

for groups in (2, 3):
    for d in range(2, 9):
        top = 8 * d
        seen = {tuple(sorted(slot(d, n, m) for m in c)) for n in range(1, top + 1) for c in product(range(n + 1), repeat=groups) if sum(c) <= n and list(c) == sorted(c)}
        good = [B for B in range(1, 4 * d + 3) if all(sum(room(d, B, s) for s in p) <= B for p in seen)]
        print(f"{groups} groups, d = {d}: smallest width that works: {good[0]} (d+1 = {d + 1}, 2d+1 = {2 * d + 1}); every width from there to {4 * d + 2} works: {good == list(range(good[0], 4 * d + 3))}; systems up to {top}")
