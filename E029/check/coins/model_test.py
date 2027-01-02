"""Compares the Lean model (Link, Stage, Guard, Algorithm.bit of Coins.lean, evaluated by Lean) with by-hand/naive_ext.py, which was written from the thesis.
For random single phases with coins: all triples (old inputs, decisions, new inputs). usage: model_test.py seed count"""
import random, subprocess, sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H + '/../by-hand')
from naive_ext import phase_results, R
from itertools import product
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
P = {'any': 'any', 'min': 'min', 'smor': 'most', 'all': 'all'}
def guard(d, cp, first, hear):
    if cp == 'cast': return (0, 'any')
    while True:
        p = rng.choice(['any', 'all'] + (['min', 'smor'] if first else []))
        k = rng.randrange(d)
        if hear is not None: k = rng.choice([0, hear])
        if k == 0: p = 'any'
        if p == 'smor' and k % 2: continue
        return (k, p)
def link(d, ok):
    cp = rng.choice(ok)
    return dict(cp=cp, hear=None if cp == 'cast' or rng.random() < .5 else rng.randrange(d), same=rng.random() < .25, ls=cp == 'cast' and rng.random() < .5)
def lk(l): return f"⟨.{l['cp']}, ⟨{'none' if l['hear'] is None else 'some %d' % l['hear']}, {str(l['same']).lower()}⟩, {str(l['ls']).lower()}⟩"
def gd(g): return f"⟨{g[0] // 2 if g[1] == 'smor' else g[0]}, .{P[g[1]]}⟩"
ctr = [0]
def fresh(): ctr[0] += 1; return f'f{ctr[0]}'
def rd(src, l, upd, lucky): return R(src, l['cp'], upd, hear=l['hear'], same=l['same'], ls=l['ls'], lucky=lucky and any(u[0] == 'inp' for u in upd))
def line(d, src, end, first, m, lucky):
    """(naive rounds, Lean term)"""
    rs = []; t = []
    for i in range(m):
        last = i + 1 == m; l = link(d, ['all', 'cast'] if last else ['all', 'cast', 'conv']); g = guard(d, l['cp'], first and i == 0, l['hear'])
        dst = end if last else fresh(); rs.append(rd(src, l, [(dst, *g)], lucky)); t.append((l, g)); src = dst
    s = f'(.last {lk(t[-1][0])} {gd(t[-1][1])})'
    for l, g in reversed(t[:-1]): s = f'(.more {lk(l)} {gd(g)} {s})'
    return rs, s
def phase(d, lucky):
    src = 'inp'; rs = []; stem = []
    for _ in range(rng.choice([0, 0, 1])):
        l = link(d, ['all', 'cast', 'conv']); g = guard(d, l['cp'], src == 'inp', l['hear']); f = fresh(); rs.append(rd(src, l, [(f, *g)], lucky)); stem.append((l, g)); src = f
    first = src == 'inp'
    if rng.random() < .6:
        a, b = rng.choice([0, 0, 1]), rng.choice([0, 0, 1])
        l = link(d, ['all', 'cast', 'conv'] if a and b else ['all', 'cast']); g, h = guard(d, l['cp'], first, l['hear']), guard(d, l['cp'], first, l['hear'])
        y, z = fresh() if a else 'inp', fresh() if b else 'dec'; rs.append(rd(src, l, [(y, *g), (z, *h)], lucky)); A = B = 'none'
        if b: r, s = line(d, z, 'dec', False, b, lucky); rs += r; B = f'(some {s})'
        if a: r, s = line(d, y, 'inp', False, a, lucky); rs += r; A = f'(some {s})'
        t = f'(.fork {lk(l)} {gd(g)} {gd(h)} {A} {B})'
    else:
        a, b = rng.choice([0, 1, 1, 2]), rng.choice([0, 1]); A = B = 'none'
        if b: r, s = line(d, src, 'dec', first, b, lucky); rs += r; B = f'(some {s})'
        if a: r, s = line(d, src, 'inp', first, a, lucky); rs += r; A = f'(some {s})'
        t = f'(.apart {A} {B})'
    for l, g in reversed(stem): t = f'(.stem {lk(l)} {gd(g)} {t})'
    return rs, t
tests = []
for _ in range(N):
    d = rng.choice([1, 2, 2, 3, 3]); n = rng.choice([2, 3, 3]); lucky = rng.random() < .5; lt = [[rng.randrange(2) for _ in range(d + 1)] for _ in range(d + 1)]
    rs, t = phase(d, lucky); tests.append((d, n, lucky, lt, rs, t))
src = open(H + '/Eval.lean').read()
for i, (d, n, lucky, lt, rs, t) in enumerate(tests):
    tab = '[' + ', '.join('[' + ', '.join(['false', 'true'][x] for x in r) + ']' for r in lt) + ']'
    src += f'#eval IO.println (show_ {d} {n} {str(lucky).lower()} {tab} {t})\n'
open('/tmp/ModelTest.lean', 'w').write(src)
out = subprocess.run(['lean', '/tmp/ModelTest.lean'], capture_output=True, text=True)
lines = out.stdout.strip().split('\n'); assert len(lines) == N, (len(lines), out.stdout[:1500], out.stderr[:500])
bad = size = 0
for (d, n, lucky, lt, rs, t), got in zip(tests, lines):
    want = set(); c = lambda v: '-' if v is None else str(v)
    for a in product((0, 1), repeat=n):
        for new, dec in phase_results(d, n, rs, a, 'rand', lambda x, y: lt[x][y]): want.add(''.join(map(c, a)) + ':' + ''.join(map(c, dec)) + ':' + ''.join(map(c, new)))
    got = set(got.split()); size += len(want)
    if got != want: bad += 1; print('DIFFER', d, n, lucky, lt, t, 'only Lean', sorted(got - want)[:4], 'only thesis', sorted(want - got)[:4])
print(f'seed {sys.argv[1]}: {N} random phases, {size} outcomes, {bad} phases differ; lucky in {sum(x[2] for x in tests)}')
