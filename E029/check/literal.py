"""A second, much slower reading of Model.lean and Leaders.lean, one definition at a time. Every round tries every relation S ("p hears q") among n machines, 2^(n*n) of them.
Reads algorithms in the format of slow.cpp, one per line: literal.py D STAMPED NMAX < FILE. Prints for every n: disagrees, hangs. Made to be compared with `slow read`."""
import sys, itertools
from functools import lru_cache
D, STAMPED, NMAX = int(sys.argv[1]), sys.argv[2] == '1', int(sys.argv[3])
ANY, MIN, MOST, ALL = range(4); EVERY, CAST, CONV = range(3)

def parse(s):
    w = s.split(); pos = 0
    def take():
        nonlocal pos; pos += 1; return w[pos - 1]
    link = lambda: tuple(int(take()) for _ in range(4))     # way, hear, same, lead
    guard = lambda: tuple(int(take()) for _ in range(2))    # k, pred
    def line():
        t = take()
        if t == '-': return None
        k, g = link(), guard()
        return (k, g, line() if t == 'M' else None)
    def stage():
        t = take()
        if t == 'A': return ('apart', line(), line())
        k, g = link(), guard()
        if t == 'S': return ('stem', k, g, stage())
        return ('fork', k, g, guard(), line(), line())
    out = []
    while pos < len(w): out.append(stage()); assert take() == ';'
    return out

need = lambda G: 2 * G[0] if G[1] == MOST else G[0]
def allows(n, G, h, v):
    if not need(G) * n < D * (h(False) + h(True)): return False
    if G[1] == ANY: return 0 < h(v)
    if G[1] == ALL: return h(not v) == 0
    if G[1] == MIN: return h(False) == 0 if v else 0 < h(False)
    return h(False) < h(True) if v else h(True) <= h(False)
def gives(n, G, h, u): return allows(n, G, h, u) if u is not None else not any(allows(n, G, h, v) for v in (False, True))

def relations(n, k, l):
    "All S with Link.ok"
    way, hear, same, lead = k; M = range(n)
    for bits in itertools.product((False, True), repeat=n * n):
        S = [bits[p * n:p * n + n] for p in M]
        if hear >= 0 and not all(hear * n < D * sum(S[p]) for p in M if way != CONV or p == l): continue
        if same and not all(S[p] == S[q] for p in M for q in M): continue
        if lead and not all(S[p][l] for p in M): continue
        yield S
def counts(k, l, S): return tuple(S[q] and (k[0] != CAST or q == l) for q in range(len(S)))
def heard(x): return lambda S: lambda v: sum(1 for q in range(len(S)) if S[q] and x[q] == v)
def latest(a, time):
    def sent(S):
        def is_latest(v): return any(S[q] and a[q] == v and all(time[r] < time[q] or (time[r] == time[q] and (v is False or a[r])) for r in range(len(S)) if S[r]) for q in range(len(S)))
        return lambda v: sum(S) if is_latest(v) else 0
    return sent
VOTES = (None, False, True)
def round2(n, l, k, G, H, X):
    "All pairs of fields (y, z)"
    out = set()
    for S in relations(n, k, l):
        opts = []
        for p in range(n):
            if k[0] == CONV and p != l: opts.append([(None, None)]); continue
            h = X(counts(k, l, S[p])); opts.append([(y, z) for y in VOTES for z in VOTES if gives(n, G, h, y) and gives(n, H, h, z)])
        for c in itertools.product(*opts): out.add((tuple(a for a, _ in c), tuple(b for _, b in c)))
    return out
def round1(n, l, k, G, X):
    out = set()
    for S in relations(n, k, l): out |= set(itertools.product(*[[None] if k[0] == CONV and p != l else [y for y in VOTES if gives(n, G, X(counts(k, l, S[p])), y)] for p in range(n)]))
    return out
def line_run(n, l, P, X):
    k, G, rest = P; r = round1(n, l, k, G, X)
    return r if rest is None else set().union(*[line_field(n, l, rest, z) for z in r])
@lru_cache(None)
def line_field(n, l, P, z): return line_run(n, l, P, heard(z))
@lru_cache(None)
def stage_field(n, l, A, y): return stage_run(n, l, A, heard(y))
def stage_run(n, l, A, X):
    "All pairs (i, c)"
    if A[0] == 'stem': return set().union(*[stage_field(n, l, A[3], y) for y in round1(n, l, A[1], A[2], X)])
    if A[0] == 'fork':
        out = set()
        for y, z in round2(n, l, A[1], A[2], A[3], X):
            out |= {(i, c) for i in ([y] if A[4] is None else line_field(n, l, A[4], y)) for c in ([z] if A[5] is None else line_field(n, l, A[5], z))}
        return out
    blank = {(None,) * n}
    return {(i, c) for i in (blank if A[1] is None else line_run(n, l, A[1], X)) for c in (blank if A[2] is None else line_run(n, l, A[2], X))}

def check(n, algo):
    # state: inputs, times, which values were decided, which machines never decided
    states = {(a, (0,) * n, frozenset(), (True,) * n) for a in itertools.product((False, True), repeat=n)}
    for t, A in enumerate(algo):
        memo, new = {}, set()
        for a, time, dec, idle in states:
            for l in range(n):
                key = (l, a, time if STAMPED else None)
                if key not in memo: memo[key] = stage_run(n, l, A, latest(a, time) if STAMPED else heard(a))
                for i, c in memo[key]:
                    new.add((tuple(a[p] if i[p] is None else i[p] for p in range(n)), tuple(time[p] if i[p] is None else t + 1 for p in range(n)), dec | {v for v in c if v is not None}, tuple(idle[p] and c[p] is None for p in range(n))))
        states = new
    return any(len(s[2]) == 2 for s in states), any(any(s[3]) for s in states)
for s in sys.stdin:
    if not s.strip() or s[0] == '#': continue
    A = parse(s); print(' '.join('%d:%d%d' % ((n,) + check(n, A)) for n in range(1, NMAX + 1)), flush=True)
    line_field.cache_clear(); stage_field.cache_clear()
