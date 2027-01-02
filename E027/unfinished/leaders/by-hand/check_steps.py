"""Checks two counting steps of argument.txt directly for larger d than the phase search reaches. usage: check_steps.py dmax
 step 3 (copying): from a field without blanks, every result (pair of results for a round that fills two fields) that one machine can get with n machines
   can be got with d+1 machines, under the same promise, whenever each value is represented. For 'same' rounds: with one common heard set for everybody.
 step 2 (placing): an update of the inputs can be placed so that the new inputs are represented again, also with a watched machine that must not update."""
import sys
from itertools import product
dmax = int(sys.argv[1])
def out(d, n, g, a, b):
    """results of guard g = (k, pred) after hearing a zeros and b ones: subset of {0, 1, 2}, 2 = blank"""
    k, p = g
    if not k * n < d * (a + b): return {2}
    if p == 'any': return ({0} if a else set()) | ({1} if b else set())
    if p == 'min': return {0} if a else {1}
    if p == 'smor': return {1} if b > a else {0}
    return {0} if not b else {1} if not a else {2}
def le(g, h): return g[0] <= h[0] and (g[1] == 'any' or g[1] == h[1] or h[1] == 'all')
def okc(d, n, c, s): return c is None or c * n < d * s
bad = pairs = same_exc = 0
for d in range(1, dmax + 1):
    guards = [(0, 'any')] + [(k, p) for k in range(1, d) for p in ('any', 'min', 'all')] + [(k, 'smor') for k in range(2, d, 2)]
    N = d + 1
    for n in range(1, 2 * d + 4):
        w = lambda a: -(-d * a // n)
        for G, H in product(guards, guards):
            if not (le(G, H) or le(H, G)) or {G[1], H[1]} == {'min', 'smor'}: continue
            for c in [None] + sorted({k for k in (G[0], H[0]) if all(j in (0, k) for j in (G[0], H[0]))} | ({0} if G[0] == H[0] == 0 else set())):
                def res(m, x0, x1):
                    """set of available pairs; and for common heard sets: the set of pair menus"""
                    R = set(); M = set()
                    for a in range(x0 + 1):
                        for b in range(x1 + 1):
                            if okc(d, m, c, a + b): t = frozenset(product(out(d, m, G, a, b), out(d, m, H, a, b))); R |= t; M.add(t)
                    return R, M
                for x0 in range(n + 1):
                    R, M = res(n, x0, n - x0)
                    for y0 in range(w(x0), N - w(n - x0) + 1):
                        R2, M2 = res(N, y0, N - y0); pairs += 1
                        if not R <= R2: bad += 1; print('copying fails', d, n, G, H, c, x0, y0, R - R2) if bad < 10 else None
                        for t in M:
                            if not any(t <= s for s in M2):
                                exc = c is None and {G, H} & {(0, 'any')} and {G, H} & {(1, 'any'), (1, 'min')}
                                if exc: same_exc += 1
                                else: bad += 1; print('common heard set fails', d, n, G, H, c, x0, y0, t) if bad < 10 else None
print(f'copying: d up to {dmax}, n up to 2d+3: {pairs} cases, {bad} failures, {same_exc} cases of the known exception (same, any 0 with any/min 1)', flush=True)
bad = cases = 0
for d in range(1, dmax + 3):
    N = d + 1
    for n in range(1, 2 * d + 5):
        w = lambda a: -(-d * a // n)
        for c0 in range(n + 1):                                  # c0 machines hold 1-v, the rest v; r of the c0 and s of the others update to v
            for r in range(c0 + 1):
                for s in range(n - c0 + 1):
                    U, K = r + s, c0 - r
                    for C0 in range(w(c0), N - w(n - c0) + 1):
                        good = lambda j: C0 - j >= w(K) and N - (C0 - j) >= w(n - K)
                        cases += 1
                        # exact copy: U' has w(U) machines (or everybody if U is everybody), others fail
                        up = N if U == n else w(U)
                        if not any(good(j) and 0 <= up - j <= N - C0 for j in range(min(up, C0) + 1)): bad += 1; print('placing fails', d, n, c0, r, s, C0) if bad < 10 else None
                        # watched machine must fail (possible only if somebody fails): numbers of updates are free
                        if U < n:
                            for q in (0, 1):                     # q = 0: the watched machine holds 1-v
                                if (q == 0 and C0 == 0) or (q == 1 and C0 == N): continue
                                if not any(good(j) for j in range(C0 + 1 - (q == 0))): bad += 1; print('placing with watched machine fails', d, n, c0, r, s, C0, q) if bad < 10 else None
print(f'placing: d up to {dmax + 2}, n up to 2d+4: {cases} cases, {bad} failures', flush=True)
