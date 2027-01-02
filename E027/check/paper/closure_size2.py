"""Sizes of the other building blocks: branches that end in dec, branches that end in inp."""
import time
from fractions import Fraction as F
from closure_size import codes, opts, hop, labels

def bit(v): return {0: 1, 1: 2, None: 4}[v]

def maximal(mask):
    ts = [t for t in range(1, 8) if mask >> t & 1]
    return sum(1 << t for t in ts if not any(t != u and t & u == t for u in ts))

def dec_end(n, g, l):
    out = []
    for c in codes(n):
        m = 0
        for T in opts(n, c, (g,), l):
            t = sum(bit(v) for (v,) in T)
            vals = [u for u in range(4) if u & ~(t & 3) == 0 and bin(u).count('1') <= n and (u or t & 4)]
            for u in vals: m |= 1 << u
            if t & 4: m |= 16
        out.append(m)
    return tuple(out)

def inp_end(n, g, l):
    out = []
    for c in codes(n):
        m = 0
        for T in opts(n, c, (g,), l): m |= 1 << sum(bit(v) for (v,) in T)
        out.append(maximal(m))
    return tuple(out)

def prepend(op, e, canon):
    r = []
    for m in op:
        o, i = 0, 0
        while m:
            if m & 1: o |= e[i]
            m >>= 1; i += 1
        r.append(canon(o))
    return tuple(r)

def closure(chain, ns, end, canon):
    ths = sorted({g[0] for g in chain})
    eph = [g for g in chain if g[1] in ('any', 'all=')]
    ops = sorted({tuple(tuple(hop(n, g, l)) for n in ns) for g in eph for l in labels(g, ths)})
    seen = {tuple(end(n, g, l) for n in ns) for g in eph for l in labels(g, ths)}
    todo = list(seen)
    while todo:
        e = todo.pop()
        for op in ops:
            r = tuple(prepend(op[k], e[k], canon) for k in range(len(ns)))
            if r not in seen: seen.add(r); todo.append(r)
    return len(seen)

if __name__ == '__main__':
    H = F(1, 2); Z = F(0); a, b = F(1, 3), F(2, 3)
    fam = {'d=2': ([(Z, 'any'), (H, 'any'), (H, 'min'), (H, 'all=')], (3, 5)),
           'd=3 low': ([(Z,'any'),(a,'any'),(a,'min'),(a,'all='),(b,'all=')], (4, 7)),
           'd=3 high': ([(Z,'any'),(a,'any'),(b,'any'),(b,'min'),(b,'all=')], (4, 7)),
           'd=3 mid': ([(Z,'any'),(a,'any'),(a,'min'),(b,'min'),(b,'all=')], (4, 7))}
    for k, (ch, ns) in fam.items():
        t = time.time()
        print(k, ns, 'branches to dec:', closure(ch, ns, dec_end, lambda m: m), 'branches to inp:', closure(ch, ns, inp_end, maximal), f'{time.time()-t:.1f}s', flush=True)
