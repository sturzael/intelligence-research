"""Cross-check of both.cpp against the plain checker naive.py (every machine, every heard set). Same algorithms, same question, separate code.
usage: cross.py NAIVE_DIR d r M n [seed count]"""
import sys, random
from itertools import product
sys.path.insert(0, sys.argv[1]); import naive as N
d, r, M, n = map(int, sys.argv[2:6]); seed, count = (int(sys.argv[6]), int(sys.argv[7])) if len(sys.argv) > 7 else (0, 0)
def algorithms():
    for ir in range(1, r):
        for p in (N.MIN, N.MOST, N.ALL):
            for need in product(range(1, d), repeat=r):
                g = [((2 * k if i == 0 and p == N.MOST else k), p if i == 0 else N.ALL) for i, k in enumerate(need)]
                if g[0][0] >= d or (p != N.ALL and any(g[0][0] > h[0] for h in g[1:])): continue
                opts = [[(None, False), (None, True), (h[0], False), (h[0], True)] for h in g]
                for glob in product(*[[o[0], o[2]] for o in opts]):
                    above = [w for w in product(*opts) if all(a[0] is not None or b[0] is None for a, b in zip(w, glob))]
                    for m in range(1, M + 1):
                        for sp in product(above, repeat=m): yield ir, g, glob, sp
def shape(ir, g, w):     # the one-phase algorithm as a phase of Model.lean: stem, a fork whose two fields get the same guard (hence the same machine may not differ), then the rest
    return ir, tuple(g), tuple(w)
memo = {}
def step(ir, g, w, inp):
    """All (new inputs, decisions). The fork writes ONE value to both fields, as in the 2020 paper."""
    key = (ir, tuple(g), tuple(w), inp)
    if key not in memo:
        out = set()
        for a in N.path(d, n, list(zip(w[:ir], g[:ir])), inp):
            new = tuple(o if u is None else u for o, u in zip(inp, a))
            for c in N.path(d, n, list(zip(w[ir:], g[ir:])), a): out.add((new, c))
        memo[key] = out
    return memo[key]
S = list(product((0, 1), repeat=n))
def solve(ir, g, glob, sp):
    J = len(sp)
    # disagreement, both readings: first decisions only, or any decisions. machines 0 and 1, plus the same machine twice for the second reading
    def dis(once):
        todo = [(0, x, (None,) * n if once else (0, 0)) for x in S]; seen = set(todo)
        while todo:
            j, x, st = todo.pop()
            for k, w in ((j, glob),) + (((j + 1, sp[j]),) if j < J else ()):
                for new, c in step(ir, g, w, x):
                    if once: s2 = tuple(a if a is not None else b for a, b in zip(st, c)); bad = 0 in s2 and 1 in s2
                    else: s2 = (st[0] | (0 in c), st[1] | (1 in c)); bad = s2 == (1, 1)
                    if bad: return True
                    q = (k, new, s2)
                    if q not in seen: seen.add(q); todo.append(q)
        return False
    def stay(w, x, good): return any(c[0] is None and new in good for new, c in step(ir, g, w, x))
    good = set(S)
    while True:
        k = {x for x in good if stay(glob, x, good)}
        if k == good: break
        good = k
    for j in reversed(range(J)):
        good = {x for x in S if stay(sp[j], x, good)}
        while True:
            k = good | {x for x in S if stay(glob, x, good)}
            if k == good: break
            good = k
    return int(dis(True)), int(dis(False)), int(bool(good))
if __name__ == '__main__':
    L = list(algorithms())
    if count: random.seed(seed); L = random.sample(L, min(count, len(L)))
    for ir, g, glob, sp in L:
        show = lambda w: ''.join(' ' + ('H' if a[0] is not None else '-') + ('S' if a[1] else '-') for a in w)
        name = f'd={d} ir={ir} guards' + ''.join(f' ({h[0]},{h[1]})' for h in g) + ' global' + show(glob) + ''.join(' |' + show(w) for w in sp)
        print(name, 'n=%d' % n, *solve(ir, g, glob, sp))
