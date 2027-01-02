"""Compares the output of dump (named.hpp) with lit.py, which tries every table of heard sets. usage: dump ... | cmp.py"""
import sys
from itertools import product
from lit import *
def key(a, t):
    ts = sorted(set(t)); k = []
    for x in ts: k += [sum(1 for p in range(len(a)) if t[p] == x and a[p] == v) for v in (0, 1)]
    return tuple(k)
def mkey(a, t, p): return key(a, t) + (sorted(set(t)).index(t[p]), a[p])
def sources(n, stamped):
    for a in product((0, 1), repeat=n):
        if not stamped: yield a, (0,) * n
        else:
            seen = set()
            for t in product(range(n), repeat=n):
                r = sorted(set(t)); t2 = tuple(r.index(x) for x in t)
                if t2 not in seen: seen.add(t2); yield a, t2
bad = tot = 0; rules = 0
for line in sys.stdin:
    d, n, st, ph, td, tu = line.rstrip('\n').split('\t'); d = int(d); n = int(n); st = st == '1'; ph = eval(ph)
    if not legal(d, st, [ph]): rules += 1
    D = set(); U = set()
    for a, t in sources(n, st):
        for a2, t2, c in phase(d, n, ph, st, a, t, 1000):
            if not st: t2 = (0,) * n
            s = {v for v in c if v is not None}; f = (1 if 0 in s else 0) | (2 if 1 in s else 0)
            D.add((key(a, t), f, key(a2, t2)))
            for v in (0, 1):
                if all(x == v for x in c): D.add((key(a, t), 4 + v, key(a2, t2)))
            for p in range(n):
                if c[p] is None: U.add((mkey(a, t, p), mkey(a2, t2, p)))
    tot += 1
    if D != set(eval(td)) or U != set(eval(tu)):
        bad += 1
        if bad < 4: print('DIFFERENT', d, n, st, ph, len(D), len(set(eval(td))), len(U), len(set(eval(tu))), flush=True)
print('compared', tot, 'effects, different:', bad, ', not legal by lit.py:', rules)
