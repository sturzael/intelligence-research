"""A second counting evaluator, written separately from core.hpp in a different style (plain Python sets, machines added one at a time), for sizes that ../naive.py cannot reach.
Algorithms are in the format of ../naive.py. verdict(d, n, alg, once) -> (can disagree, can hang); once = the list runs once and then nothing happens any more."""
import subprocess, sys
from functools import lru_cache
from itertools import combinations
N0 = 2                                            # the third "value": nothing

def gives(d, n, G, h0, h1):
    need, pred = G; heard = h0 + h1
    if d * heard <= need * n: return frozenset([N0])
    ok = [v for v in (0, 1) if {'any': (h0, h1)[v] > 0, 'all': (h0, h1)[1 - v] == 0, 'min': (h0 == 0) if v else h0 > 0, 'most': (h0 < h1) if v else h1 <= h0}[pred]]
    return frozenset(ok or [N0])

class Size:
    def __init__(s, d, n): s.d, s.n = d, n; s.cache = {}
    def heard(s, x, net):                         # all ways to hear a field with x = (zeros, ones, silent)
        for i in range(x[0] + 1):
            for j in range(x[1] + 1):
                for l in (range(x[2] + 1) if net[0] is not None else (0,)):
                    if net[0] is None or s.d * (i + j + l) > net[0] * s.n: yield i, j
    def menus(s, x, net, Gs):                     # what the machines may write: one menu for everybody, whose entries are tuples (one value per guard)
        key = (x, net, tuple(Gs))
        if key not in s.cache:
            out = set()
            for i, j in s.heard(x, net):
                m = [()]
                for G in Gs: m = [t + (v,) for t in m for v in gives(s.d, s.n, G, i, j)]
                out.add(frozenset(m))
            s.cache[key] = out if net[1] else {frozenset().union(*out)}
        return s.cache[key]
    def sums(s, opts, k):                         # every total that k machines can reach when each picks one vector from opts
        key = ('sums', frozenset(opts), k)
        if key not in s.cache:
            if k == 0: s.cache[key] = {tuple([0] * len(next(iter(opts))))} if opts else {()}
            else: s.cache[key] = {tuple(a + b for a, b in zip(t, o)) for t in s.sums(opts, k - 1) for o in opts}
        return s.cache[key]
    def fields(s, menu): return s.sums(frozenset((int(v == 0), int(v == 1), int(v == N0)) for (v,) in menu), s.n)
    def ends(s, P, x):                            # menus offered by the last round of path P when the field x is sent
        key = ('ends', tuple(P), x)
        if key not in s.cache:
            m = s.menus(x, P[0][0], [P[0][1]])
            s.cache[key] = {frozenset(v for (v,) in t) for t in m} if len(P) == 1 else set().union(*[s.ends(P[1:], z) for t in m for z in s.fields(t)])
        return s.cache[key]
    def phase(s, ph):
        """(D, U): D[ones] = {(ones afterwards, set of values decided)}, U[ones, input of p] = {(ones afterwards, input of p afterwards)} when p decides nothing"""
        n = s.n; D = {o: set() for o in range(n + 1)}; U = {(o, u): set() for o in range(n + 1) for u in (0, 1) if u <= o and o - u <= n - 1}
        subsets = lambda vals, k: [frozenset(c) for r in range(min(len(vals), k) + 1) for c in combinations(sorted(vals), r)]
        for o in range(n + 1):
            src = {(n - o, o, 0)}
            for net, G in ph[0]: src = {z for x in src for m in s.menus(x, net, [G]) for z in s.fields(m)}
            def after(menu, old1, old0): return s.sums(frozenset([(v,) if v != N0 else (1,) for v in menu]), old1), s.sums(frozenset([(v,) if v != N0 else (0,) for v in menu]), old0)
            def through(menu, decs, und):         # the new inputs come from a menu of their own
                a, b = after(menu, o, n - o); news = {p[0] + q[0] for p in a for q in b}
                for t in news: D[o].update((t, W) for W in decs)
                if und:
                    for u in (0, 1):
                        if (o, u) in U:
                            a, b = after(menu, o - u, n - 1 - (o - u))
                            for v in menu: w = u if v == N0 else v; U[o, u].update((p[0] + q[0] + w, w) for p in a for q in b)
            for x in src:
                if ph[1] == 'apart':
                    for A in (s.ends(ph[2], x) if ph[2] else [frozenset([N0])]):
                        for B in (s.ends(ph[3], x) if ph[3] else [frozenset([N0])]): through(A, subsets(B - {N0}, n), N0 in B)
                    continue
                _, _, net, G, H, a, b = ph
                for J in s.menus(x, net, [G, H]):
                    def decide(z):                # z = (zeros, ones, silent) of the field that goes to the decision
                        if b: E = s.ends(b, z); return {W for B in E for W in subsets(B - {N0}, n)}, any(N0 in B for B in E)
                        return set(subsets([v for v in (0, 1) if z[v]], n)), z[N0] > 0
                    if a:
                        vec = frozenset((int(y == 0), int(y == 1), int(y == N0), int(z == 0), int(z == 1), int(z == N0)) for y, z in J); by = {}
                        for t in s.sums(vec, n): dd, uu = decide(t[3:]); e = by.setdefault(t[:3], [set(), False]); e[0] |= dd; e[1] |= uu
                        for y, (dd, uu) in by.items():
                            for A in s.ends(a, y): through(A, dd, uu)
                    else:
                        opt = {u: frozenset((u if y == N0 else y, int(z == 0), int(z == 1), int(z == N0)) for y, z in J) for u in (0, 1)}
                        mix = lambda k1, k0: {tuple(p + q for p, q in zip(f, g)) for f in (s.sums(opt[1], k1) if k1 else [(0, 0, 0, 0)]) for g in (s.sums(opt[0], k0) if k0 else [(0, 0, 0, 0)])}
                        for t in mix(o, n - o): D[o].update((t[0], W) for W in decide(t[1:])[0])
                        for u in (0, 1):
                            if (o, u) in U:
                                for t in mix(o - u, n - 1 - (o - u)):
                                    for y, z in J:
                                        w = u if y == N0 else y; c = [t[1], t[2], t[3]]; c[z] += 1
                                        if (decide(tuple(c))[1] if b else z == N0): U[o, u].add((t[0] + w, w))
        return D, U

def verdict(d, n, alg, once=False):
    S = Size(d, n); R = [S.phase(p) for p in alg]; cur = frozenset((o, frozenset()) for o in range(n + 1)); und = frozenset(R[0][1]); differ = False; seen = set()
    while (cur, und) not in seen:
        seen.add((cur, und))
        for D, U in R:
            cur = frozenset((t, W | V) for o, W in cur for t, V in D[o]); und = frozenset(y for x in und for y in U[x]); differ |= any(len(W) == 2 for _, W in cur)
        if once: break
    return differ, bool(und)

def main():
    """compare with evaltool on random algorithms: count2.py tool n howmany seed [denominators, comma separated]"""
    import random; from cmp_naive import rnd_phase, enc
    tool, n, many, seed = sys.argv[1], *map(int, sys.argv[2:5]); R = random.Random(seed); algs = []; ds = list(map(int, sys.argv[5].split(','))) if len(sys.argv) > 5 else [2, 3, 3, 4, 5]
    for _ in range(many): d = R.choice(ds); algs.append((d, [rnd_phase(R, d, 1, 2) for _ in range(R.randint(1, 2))]))
    out = subprocess.run([tool], input='\n'.join(f'{d} {n} {enc(a)}' for d, a in algs), capture_output=True, text=True, check=True).stdout.splitlines()
    ok = bad = pok = pbad = 0
    for (d, a), line in zip(algs, out):
        parts = line.split(' | '); v = tuple(x == '1' for x in parts[0].split()[1:3])
        if verdict(d, n, a) == v: ok += 1
        else: bad += 1; print('  differ', d, a)
        for ph, q in zip(a, parts[1:]):
            D, U = Size(d, n).phase(ph); w = []
            for o in range(n + 1): w += ['%x' % sum(1 << ((sum(1 << v for v in W)) * (n + 1) + t) for t, W in D[o])] + ['%x' % sum(1 << (b * (n + 1) + t) for t, b in U.get((o, u), ())) for u in (0, 1)]
            if w == q.split(): pok += 1
            else: pbad += 1
    print(f'count2.py against {tool}, n={n} seed={seed} d in {sorted(set(ds))}: verdict pairs agree {ok}, differ {bad}; phase relations agree {pok}, differ {pbad}')
if __name__ == '__main__': main()
