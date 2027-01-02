"""For algorithms that fit both the 2017 language and the core language of the CONCUR 2020 paper: build the bad run with d+1 machines
that the hand proof describes, then check it with a plain simulator. usage: runs.py samples seed maxd"""
import random, sys
samples, seed, maxd = map(int, sys.argv[1:4]); R = random.Random(seed)
B = None
def out(rule, d, n, vals):
    need, kind = rule; v = [x for x in vals if x is not B]
    if not len(v) * d > need * n: return B
    if kind == 'all': return v[0] if len(set(v)) == 1 else B
    if kind == 'min': return min(v)
    return 0 if v.count(0) >= v.count(1) else 1
def phase(A, prom, inp, heard):
    """one phase; checks the promises; returns new inputs and decisions"""
    d, r, ir, rules = A; n = len(inp); x = list(inp); new = list(inp)
    for i in range(r):
        S = heard[i](x)
        for p in range(n):
            if prom[i][0]: assert len(S[p]) * d > rules[i][0] * n, 'promise broken'
            if prom[i][1]: assert S[p] == S[0], 'same broken'
        x = [out(rules[i], d, n, [x[q] for q in S[p]]) for p in range(n)]
        if i == ir: new = [b if a is B else a for a, b in zip(x, inp)]
    return new, x
allhear = lambda x: [set(range(len(x)))] * len(x)
nohear = lambda x: [set()] * len(x)
def plan(A, want):
    """want[i][p] = value machine p should have after round i; finds heard sets that always keep the promise of the share"""
    d, r, ir, rules = A
    def mk(i):
        need, kind = rules[i]
        def f(x):
            n = len(x); S = []; c = {v: [q for q in range(n) if x[q] is v or x[q] == v and x[q] is not B] for v in (0, 1, B)}
            for p in range(n):
                v = want[i][p]
                if v is B: s = set(range(n)) if c[0] and c[1] and kind == 'all' else set((c[B] + c[0] + c[1])[:need + 1])
                elif kind == 'most': s = set(c[v][:need // 2 + 1] + c[1 - v][:need // 2]); s |= set(c[v][:need + 1 - len(s) + need // 2 + 1]) if len(s) < need + 1 else set()
                elif kind == 'min': s = set(range(n)) if v == 0 else set(c[1])
                else: s = set(c[v])
                S.append(s)
            return S
        return f
    return [mk(i) for i in range(r)]
cnt = dict(disagree=0, wait=0, solves=0)
for _ in range(samples):
    d = R.randint(2, maxd); N = d + 1; r = R.randint(2, 5); ir = R.randint(0, r - 2)
    p1 = R.choice(['all', 'min', 'most', 'most', 'most']); k = R.randint(1, (d - 1) // 2) if d > 2 else 0
    if p1 == 'most' and k == 0: p1 = 'min'
    first = 2 * k if p1 == 'most' else R.randint(1, d - 1)
    rules = [(first, p1)] + [(R.randint(1, d - 1), 'all') for _ in range(r - 1)]; A = (d, r, ir, rules)
    glob = [(R.random() < .5, False) for _ in range(r)]; M = R.randint(0, 4)
    spec = [[(g[0] or R.random() < .7, R.random() < .4) for g in glob] for _ in range(M)]
    b = rules[ir + 1][0]; a = k if p1 == 'most' else first
    agree = {'most': a + b >= d, 'all': a + max(a, b) >= d, 'min': False}[p1]
    uni = [p1 != 'all' and s[0] == (True, True) and all(s[i][0] for i in range(1, ir + 1)) for s in spec]
    dec = [all(x[0] for x in s) for s in spec]
    term = any(uni[i] and dec[j] for i in range(M) for j in range(i, M))
    if not agree:
        # phase 1: all but machine m decide 1 and the inputs stay as they are; phase 2: everybody takes 0
        z = 1 if p1 == 'min' else N - (max(a, b) + 1)
        inp = [0] * z + [1] * (N - z); m = 0
        w1 = lambda p, i: (inp[p] if i == ir else (1 if p != m else 0)) if i == 0 else ((1 if inp[p] else B) if i == ir else (1 if p != m else B))
        if p1 == 'all': w1 = lambda p, i: (1 if inp[p] else B) if i == ir else (1 if p != m else B)
        want = [[w1(p, i) for p in range(N)] for i in range(r)]
        new, c = phase(A, glob, inp, plan(A, want))
        assert new == inp and c[1:] == [1] * d and c[m] is B, ('first phase', A, glob, inp, new, c)
        new, c = phase(A, glob, inp, plan(A, [[0] * N] * r)); assert c == [0] * N, ('second', A, new, c)
        cnt['disagree'] += 1
    if not term:
        z = 1 if p1 == 'min' else N // 2; inp = [0] * z + [1] * (N - z); start = inp
        def quiet(prom, x, mixed):
            """a phase in which nobody decides; from mixed inputs nothing changes unless the promises force one value on all"""
            gap = [i for i in range(r) if not prom[i][0]]
            if p1 == 'all' and mixed: return phase(A, prom, x, [allhear] * r)
            early = [i for i in gap if i <= ir]
            if early: return phase(A, prom, x, [nohear if i == early[0] else allhear for i in range(r)])
            if mixed and not prom[0][1]:
                w = [[x[p] for p in range(N)]] + [[B] * N] * (r - 1); q = plan(A, w)
                return phase(A, prom, x, [q[0]] + [allhear] * (r - 1))
            return phase(A, prom, x, [nohear if i == gap[0] else allhear for i in range(r)])
        x = inp
        for s in spec:
            x, c = quiet(s, x, len(set(x)) == 2); assert c == [B] * N, ('someone decided', A, s, x, c)
        y, c = quiet(glob, x, len(set(x)) == 2); assert y == x and c == [B] * N, ('tail', A, glob, x, y, c)
        cnt['wait'] += 1
    if agree and term: cnt['solves'] += 1
print('samples', samples, 'seed', seed, 'd up to', maxd, cnt, 'every constructed run is legal and bad')
