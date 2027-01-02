"""My checkers (paper notation) against the project's naive.py (Model.lean notation) on random repeating algorithms.
Usage: cross_naive.py seed d nmin nmax seconds limit max_rounds max_phases"""
import importlib.util
import random
import signal
import sys
import time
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


def ring(*_):
    raise Slow


signal.signal(signal.SIGALRM, ring)
rng = random.Random(seed)
t0, done, bad, skipped, bad2 = time.time(), 0, 0, 0, 0
tally, shapes = {}, {}
while time.time() - t0 < secs:
    algs = []
    for _ in range(40):
        ph, (_, cyc) = gen.random_alg(rng, d, True, mr, mp)
        algs.append((ph, ((), cyc)))
    res = gen.fast(algs, hi)
    for (ph, w), r in zip(algs, res):
        trees = translate.to_trees(ph, w[1], d)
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
