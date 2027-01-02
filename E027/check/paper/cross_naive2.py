"""My checkers (paper notation) against the project's naive.py (Model.lean notation) on random repeating algorithms.
Usage: cross_naive.py seed d nmin nmax seconds limit longest max_phases
Like cross_naive.py, but the phases come from build.py: branches interleaved, field names used again, one field sent in two rounds."""
import importlib.util
import random
import signal
import sys
import time
import build
import gen
import paper_slow as P
import translate

spec = importlib.util.spec_from_file_location('naive', sys.path[0] + '/../naive.py')
sys.dont_write_bytecode = True
naive = importlib.util.module_from_spec(spec)
spec.loader.exec_module(naive)

seed, d, lo, hi, secs, limit, mr, mp = map(int, sys.argv[1:9])


class Slow(Exception):
    pass


def one():
    guards = gen.chain(rng, d)
    ph = {f'P{i}': build.random_phase(rng, guards, mr) for i in range(rng.randint(1, mp))}
    assert P.legal(list(ph.values()), True)
    return ph, tuple((name, tuple(gen.random_label(rng, list(ph.values()), r) for r in ph[name])) for name in (rng.choice(sorted(ph)) for _ in range(rng.randint(1, 3))))


def ring(*_):
    raise Slow


signal.signal(signal.SIGALRM, ring)
rng = random.Random(seed)
t0, done, bad, skipped, bad2 = time.time(), 0, 0, 0, 0
tally, shapes, odd = {}, {}, {'a field sent in two rounds': 0, 'a field name written twice in a phase': 0, 'branches interleaved': 0, 'phases': 0}


def features(ph):
    w = [u for _, ins in ph for _, u in ins]
    src = [(P.lu(ph, r[0], i), r[0]) for i, r in enumerate(ph, 1)]
    odd['phases'] += 1
    odd['a field sent in two rounds'] += len(set(src)) < len(src)
    odd['a field name written twice in a phase'] += len(set(w)) < len(w)
    odd['branches interleaved'] += any(a[0] > b[0] for a, b in zip(src, src[1:]))
while time.time() - t0 < secs:
    algs = []
    for _ in range(40):
        ph, cyc = one()
        algs.append((ph, ((), cyc)))
    res = gen.fast(algs, hi)
    for (ph, w), r in zip(algs, res):
        trees = translate.to_trees(ph, w[1], d)
        for q in ph.values():
            features(q)
        for n in range(lo, hi + 1):
            try:
                signal.alarm(limit)
                differ, hang = naive.check(d, n, trees)
                signal.alarm(0)
            except Slow:
                skipped += 1
                continue
            theirs = (not differ, not hang)
            tally[n, theirs] = tally.get((n, theirs), 0) + 1
            done += 1
            if theirs != r[n - 1]:
                bad += 1
                print('DIFFERENT', n, 'naive', theirs, 'mine', r[n - 1], ph, w, trees)
        for t in trees:
            s = (len(t[0]), t[1], len(t[-2]), len(t[-1]))
            shapes[s] = shapes.get(s, 0) + 1
        if time.time() - t0 > secs:
            break
print(f'seed {seed} d {d} n={lo}..{hi}: {done} comparisons, {skipped} given up, {bad} differences, {time.time()-t0:.0f} s')
print({f'n={n} agr={a:d} term={t:d}': c for (n, (a, t)), c in sorted(tally.items())})
print('phase shapes (stem length, kind, rounds to input, rounds to decision):', len(shapes), sorted(shapes.items(), key=lambda x: -x[1])[:30])
print(odd)
