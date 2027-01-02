"""How many different stems (chains of rounds on one field) exist, seen jointly at several machine counts? Own code, paper semantics."""
import sys, time
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
import paper_slow as P

def codes(n): return [(a, b) for a in range(n + 1) for b in range(n + 1 - a)]

def opts(n, c, gs, label):
    """tile sets offered when the sent field has c=(zeros, ones), rest blank"""
    a, b = c; m = n - a - b
    shares = [l[1] for l in label if l != 'uf']
    res = set()
    for h0 in range(a + 1):
        for h1 in range(b + 1):
            for hb in range(m + 1):
                if all(h0 + h1 + hb > s * n for s in shares):
                    M = (0,) * h0 + (1,) * h1 + (None,) * hb
                    res.add(frozenset(product(*[P.winners(M, g, n) or (None,) for g in gs])))
    return res if 'uf' in label else {frozenset().union(*res)}

@lru_cache(None)
def spread(T, n):
    """counts (zeros, ones) that n machines can produce, each taking a tile of T (one field)"""
    cur = {(0, 0)}
    for _ in range(n):
        cur = {(a + (v == 0), b + (v == 1)) for a, b in cur for (v,) in T}
    return cur

def hop(n, g, label):
    idx = {c: i for i, c in enumerate(codes(n))}
    out = []
    for c in codes(n):
        m = 0
        for T in opts(n, c, (g,), label):
            for s in spread(T, n): m |= 1 << idx[s]
        out.append(m)
    return out

def labels(g, ths):
    good = [c for c in ths if g[0] in (0, c)]
    return [frozenset(u) | frozenset(t) for u in ((), ('uf',)) for t in [()] + [(('th', c),) for c in good]]

def closure(d, chain, ns, cap=200000):
    ths = sorted({g[0] for g in chain})
    def ops(gs): return sorted({tuple(tuple(hop(n, g, l)) for n in ns) for g in gs for l in labels(g, ths)})
    first = ops(chain); later = ops([g for g in chain if g[1] in ('any', 'all=')])
    start = set()
    for op in first:
        start.add(tuple(tuple(op[k][codes(n).index((n - x, x))] for x in range(n + 1)) for k, n in enumerate(ns)))
    seen, todo = set(start), list(start)
    t = time.time()
    while todo:
        s = todo.pop()
        for op in later:
            r = []
            for k in range(len(ns)):
                row = []
                for m in s[k]:
                    o, i = 0, 0
                    while m:
                        if m & 1: o |= op[k][i]
                        m >>= 1; i += 1
                    row.append(o)
                r.append(tuple(row))
            r = tuple(r)
            if r not in seen:
                seen.add(r); todo.append(r)
                if len(seen) > cap: return len(first), len(later), '>%d' % cap, time.time() - t
    return len(first), len(later), len(seen), time.time() - t

if __name__ == '__main__':
    H = F(1, 2); Z = F(0)
    c2 = [(Z, 'any'), (H, 'any'), (H, 'min'), (H, 'all=')]
    print('d=2, n=3 and 5: first hops, later hops, stems', closure(2, c2, (3, 5)))
    c1 = [(Z, 'any')]
    print('d=1, n=2 and 3', closure(1, c1, (2, 3)))
    a, b = F(1, 3), F(2, 3)
    for name, ch in {'min low': [(Z,'any'),(a,'any'),(a,'min'),(a,'all='),(b,'all=')], 'min high': [(Z,'any'),(a,'any'),(b,'any'),(b,'min'),(b,'all=')], 'min mid': [(Z,'any'),(a,'any'),(a,'min'),(b,'min'),(b,'all=')], 'smor': [(Z,'any'),(a,'any'),(b,'any'),(b,'smor'),(b,'all=')]}.items():
        print('d=3, n=4 and 7,', name, closure(3, ch, (4, 7)), flush=True)
