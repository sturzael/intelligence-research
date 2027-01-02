"""Leaders.lean and Model.lean read aloud in Python. Nothing clever: a heard set is a whole n x n table S, every table is tried.
Only for n <= 3 (512 tables) and single rounds with n = 4. Used to check the faster programs.

link  = (way, hear, same, lead)      way 'all' | 'cast' | 'conv', hear None or c
guard = (k, pred)                    pred 'any' | 'min' | 'most' | 'all'
line  = list of (link, guard)        never empty
stage = (stem, mid, toInput, toDecision)
        stem = list of (link, guard); mid = ('fork', link, G, H) or ('apart',); the two lines are lists or None
"""
from itertools import product
from functools import lru_cache

def need(G): return 2 * G[0] if G[1] == 'most' else G[0]

def allows(d, n, G, h, v):
    if not need(G) * n < d * (h[0] + h[1]): return False
    p = G[1]
    if p == 'any': return 0 < h[v]
    if p == 'all': return h[1 - v] == 0
    if p == 'min': return h[0] == 0 if v else 0 < h[0]
    if p == 'most': return h[0] < h[1] if v else h[1] <= h[0]

def gives(d, n, G, h, w):
    return allows(d, n, G, h, w) if w is not None else not any(allows(d, n, G, h, v) for v in (0, 1))

def heard(x):
    n = len(x)
    return lambda S: tuple(sum(1 for q in range(n) if S[q] and x[q] == v) for v in (0, 1))

def is_latest(a, t, S, v):
    n = len(a)
    return any(S[q] and a[q] == v and all((not S[r]) or t[r] < t[q] or (t[r] == t[q] and (v == 0 or a[r] == 1)) for r in range(n)) for q in range(n))

def latest(a, t):
    return lambda S: tuple(sum(S) if is_latest(a, t, S, v) else 0 for v in (0, 1))

def inputs(stamped, a, t): return ('latest', a, t) if stamped else ('heard', a)

def link_ok(d, n, l, k, S):
    way, hear, same, lead = k
    if hear is not None and not all((way == 'conv' and p != l) or hear * n < d * sum(S[p]) for p in range(n)): return False
    if same and not all(S[p] == S[q] for p in range(n) for q in range(n)): return False
    if lead and not all(S[p][l] for p in range(n)): return False
    return True

def counts(k, l, S): return tuple(int(S[q] and (k[0] != 'cast' or q == l)) for q in range(len(S)))

def tables(n):
    rows = list(product((0, 1), repeat=n))
    return product(rows, repeat=n)

@lru_cache(maxsize=None)
def rnd(d, n, l, k, Gs, x):
    """All results of one round: a set of tuples with one field per guard in Gs."""
    x = (latest(x[1], x[2]) if x[0] == 'latest' else heard(x[1]))
    out = set()
    votes = (0, 1, None)
    for S in tables(n):
        if not link_ok(d, n, l, k, S): continue
        opts = []
        for p in range(n):
            if k[0] == 'conv' and p != l: opts.append([(None,) * len(Gs)]); continue
            h = x(counts(k, l, S[p]))
            opts.append([w for w in product(votes, repeat=len(Gs)) if all(gives(d, n, G, h, u) for G, u in zip(Gs, w))])
        for pick in product(*opts): out.add(tuple(tuple(pick[p][j] for p in range(n)) for j in range(len(Gs))))
    return out

def line_run(d, n, l, P, x):
    cur = None
    for k, G in P:
        if cur is None: cur = {y for (y,) in rnd(d, n, l, k, (G,), x)}
        else: cur = {y for z in cur for (y,) in rnd(d, n, l, k, (G,), ('heard', z))}
    return cur

def stage_run(d, n, l, st, x):
    """All (new inputs, decisions)."""
    stem, mid, a, b = st
    if stem:
        (k, G), rest = stem[0], stem[1:]
        return {r for (y,) in rnd(d, n, l, k, (G,), x) for r in stage_run(d, n, l, (rest, mid, a, b), ('heard', y))}
    blank = (None,) * n
    if mid[0] == 'apart':
        return set(product({blank} if a is None else line_run(d, n, l, a, x), {blank} if b is None else line_run(d, n, l, b, x)))
    _, k, G, H = mid
    out = set()
    for y, z in rnd(d, n, l, k, (G, H), x):
        out |= set(product({y} if a is None else line_run(d, n, l, a, ('heard', y)), {z} if b is None else line_run(d, n, l, b, ('heard', z))))
    return out

def phase(d, n, st, stamped, a, t, now):
    """All (new inputs, new times, decisions, leader) of one phase, every leader."""
    out = set()
    for l in range(n):
        for i, c in stage_run(d, n, l, st, inputs(stamped, a, t)):
            out.add((tuple(a[p] if i[p] is None else i[p] for p in range(n)), tuple(t[p] if i[p] is None else now + 1 for p in range(n)), c))
    return out

def solves(d, n, word, stamped):
    """(two decisions can differ, somebody can be undecided at the end) for a finite list of phases."""
    start = [(a, (0,) * n, (None,) * n, frozenset()) for a in product((0, 1), repeat=n)]
    runs = {(a, t, tuple(0 for _ in range(n)), s) for a, t, _, s in start}
    differ = False
    for now, st in enumerate(word):
        new = set(); memo = {}
        for a, t, done, s in runs:
            if (a, t) not in memo: memo[a, t] = phase(d, n, st, stamped, a, t, now)
            for a2, t2, c in memo[a, t]:
                s2 = s | {v for v in c if v is not None}
                if len(s2) == 2: differ = True
                new.add((a2, t2 if stamped else (0,) * n, tuple(int(done[p] or c[p] is not None) for p in range(n)), s2))
        runs = new
    return differ, any(not all(done) for _, _, done, _ in runs)

# ---- the rules
def le(G, H): return need(G) <= need(H) and (G[1] == 'any' or G[1] == H[1] or H[1] == 'all')
def guard_fits(d, on, k, G): return need(G) < d and (need(G) != 0 or G[1] == 'any') and (G[1] not in ('min', 'most') or on) and (k[1] is None or (k[1] < d and need(G) in (0, k[1])))
def link_fits(d, stamped, on, k, G): return guard_fits(d, on, k, G) and (k[0] != 'cast' or (need(G) == 0 and k[1] is None)) and (not k[3] or k[0] == 'cast') and (not (stamped and on) or G[1] == 'any')
def line_fits(d, stamped, on, P): return all(link_fits(d, stamped, on and i == 0, k, G) for i, (k, G) in enumerate(P)) and P[-1][0][0] != 'conv'
def stage_fits(d, stamped, st, r7=True):
    stem, mid, a, b = st; on = not stem
    if not all(link_fits(d, stamped, i == 0, k, G) for i, (k, G) in enumerate(stem)): return False
    if mid[0] == 'apart': return all(P is None or line_fits(d, stamped, on, P) for P in (a, b))
    _, k, G, H = mid
    if not (link_fits(d, stamped, on, k, G) and link_fits(d, stamped, on, k, H)): return False
    if not all(P is None or line_fits(d, stamped, False, P) for P in (a, b)): return False
    if (a is None or b is None) and (k[0] == 'conv' or (r7 and any(P is not None and P[0][0][0] == 'cast' for P in (a, b)))): return False
    return True
def stage_guards(st):
    stem, mid, a, b = st
    return [G for _, G in stem] + (list(mid[2:]) if mid[0] == 'fork' else []) + [G for P in (a, b) if P for _, G in P]
def legal(d, stamped, word, r7=True):
    gs = [G for st in word for G in stage_guards(st)]
    return all(stage_fits(d, stamped, st, r7) for st in word) and all(le(G, H) or le(H, G) for G in gs for H in gs)
def light(st):
    """No positive share right after a conv round."""
    stem, mid, a, b = st; after = False
    for k, G in stem:
        if after and need(G): return False
        after = k[0] == 'conv'
    if mid[0] == 'fork':
        if after and (need(mid[2]) or need(mid[3])): return False
        after = mid[1][0] == 'conv'
    for P in (a, b):
        af = after
        for k, G in P or []:
            if af and need(G): return False
            af = k[0] == 'conv'
    return True
