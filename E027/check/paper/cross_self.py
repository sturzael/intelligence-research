"""Compare my two engines (literal and count-based).
Usage: cross_self.py seed d N seconds limit_per_case [wide]   (wide: dead ends and 3 updates, thesis R1)"""
import random
import signal
import sys
import time
import gen
import paper_slow as P

seed, d, N, secs, limit = map(int, sys.argv[1:6])
wide = len(sys.argv) > 6


class Slow(Exception):
    pass


def ring(*_):
    raise Slow


signal.signal(signal.SIGALRM, ring)
rng = random.Random(seed)
t0, done, bad, skipped = time.time(), 0, 0, 0
tally = {}
while time.time() - t0 < secs:
    algs = [gen.random_alg(rng, d, not wide, 3, 2) for _ in range(20)]
    res = gen.fast(algs, N)
    for (ph, w), r in zip(algs, res):
        a = P.Alg(ph, w)
        assert not a.empty
        try:
            for n in range(1, N + 1):
                signal.alarm(limit)
                got = (a.agreement(n), a.termination(n))
                signal.alarm(0)
                tally[n, got] = tally.get((n, got), 0) + 1
                if got != r[n - 1]:
                    bad += 1
                    print('DIFFERENT', n, got, r[n - 1], ph, w)
            done += 1
        except Slow:
            skipped += 1
        if time.time() - t0 > secs:
            break
print(f'seed {seed} d {d} n<={N} wide {wide}: {done} algorithms done, {skipped} given up, {bad} differences, {time.time()-t0:.0f} s')
print({f'n={n} agr={a:d} term={t:d}': c for (n, (a, t)), c in sorted(tally.items())})
