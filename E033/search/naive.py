"""Plain simulator written from the definitions: every input, every heard set, every machine. Optional timestamps (round 1 uses maxts).
usage: naive.py n ...   runs the named algorithms below and prints whether two machines can decide differently and whether somebody can wait for ever."""
import sys
from itertools import product
def out(rule, d, n, heard, ts=None):
    """heard: list of values (None = blank), ts: their timestamps or None"""
    uni, mult = rule; v = [x for x in heard if x is not None]; s = len(v)
    if s == 0: return None
    if len(set(v)) == 1: return v[0] if uni is not None and s * d > uni * n else None
    for k, op in mult:
        if s * d > k * n:
            if op == 'min': return min(v)
            if op == 'smor': return min(set(v), key=lambda x: (-v.count(x), x))
            if op == 'maxts':
                m = max(t for x, t in zip(heard, ts) if x is not None); return min(x for x, t in zip(heard, ts) if x is not None and t == m)
    return None
def step(rule, net, d, n, x, ts=None):
    h, same = net; menu = {}
    for S in product((0, 1), repeat=n):
        if h is None or sum(S) * d > h * n:
            q = [i for i in range(n) if S[i]]; menu[S] = out(rule, d, n, [x[i] for i in q], [ts[i] for i in q] if ts else None)
    vals = set(menu.values())
    return {(v,) * n for v in vals} if same else set(product(vals, repeat=n))
def norm(ts):
    r = sorted(set(ts)); return tuple(r.index(t) for t in ts)
def analyse(A, n, stamps=False):
    d, ir, rules, nets = A; J = len(nets) - 1; memo = {}; cache = {}
    def rnd(i, j, x, ts):
        k = (i, nets[j][i], x, ts)
        if k not in cache: cache[k] = step(rules[i], nets[j][i], d, n, x, ts)
        return cache[k]
    def phase(j, st):
        if (j, st) not in memo:
            x, ts = st; fs = rnd(0, j, x, ts if stamps else None)
            for i in range(1, ir): fs = {y for z in fs for y in rnd(i, j, z, None)}
            res = set()
            for f in fs:
                nx = tuple(a if a is not None else b for a, b in zip(f, x)); nt = norm(tuple(max(ts) + 1 if a is not None else t for a, t in zip(f, ts))) if stamps else ts
                es = {f}
                for i in range(ir, len(rules)): es = {y for z in es for y in rnd(i, j, z, None)}
                res |= {((nx, nt), c) for c in es}
            memo[j, st] = res
        return memo[j, st]
    S0 = [(x, (0,) * n) for x in product((0, 1), repeat=n)]; todo = [(0, s, (None,) * n) for s in S0]; seen = set(todo); dis = False; states = set()
    while todo:
        j, s, dec = todo.pop(); states.add(s)
        for j2, w in ((j, 0),) + (((j + 1, j + 1),) if j < J else ()):
            for s2, c in phase(w, s):
                e = tuple(a if a is not None else b for a, b in zip(dec, c))
                if 0 in e and 1 in e: dis = True; continue
                if (j2, s2, e) not in seen: seen.add((j2, s2, e)); todo.append((j2, s2, e))
        if dis: break
    if dis: return True, None
    stay = lambda w, s, good: any(c[0] is None and s2 in good for s2, c in phase(w, s))
    good = set(states)
    while True:
        k = {s for s in good if stay(0, s, good)}
        if k == good: break
        good = k
    for j in range(J, 0, -1):
        good = {s for s in states if stay(j, s, good)}
        while True:
            k = good | {s for s in states if stay(0, s, good)}
            if k == good: break
            good = k
    return False, any(s in good for s in S0)
F = (None, False); L = lambda k, s=False: (k, s)
named = {
 'late 3': ((3, 2, [(1, [(2, 'smor')]), (0, [(1, 'smor')]), (2, [])], [[F] * 3, [L(2), L(0, True), L(2)]]), False),
 'odd 2': ((2, 1, [(1, [(1, 'smor')]), (1, [])], [[F] * 2, [L(1, True), L(1)]]), False),
 'odd 3': ((3, 1, [(2, [(1, 'smor')]), (2, [])], [[F] * 2, [L(2, True), L(2)]]), False),
 'overlooked': ((6, 1, [(5, [(4, 'smor')]), (3, [])], [[L(4)] * 2, [L(5, True), L(4)]]), False),
 'timestamps, halves': ((2, 3, [(1, [(1, 'maxts')]), (0, [(1, 'smor')]), (1, []), (1, [])], [[F] * 4, [L(1), L(0, True), L(1), L(1)]]), True),
}
if __name__ == '__main__':
    for name, (A, t) in named.items():
        print(name, *[f'n={n}: disagree={r[0]} wait={r[1]};' for n in map(int, sys.argv[1:]) for r in [analyse(A, n, t)]], flush=True)
