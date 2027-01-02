"""Timestamps: the short summary of a state (m0, m1) used by search.cpp against full states (every order of times, watched machine with its own time and value).
Random words and words of kept phases, both sizes. usage: tscheck.py seed seconds d N n mode"""
import random, subprocess, sys, time, os, tempfile
import crosscheck2 as c2
from crosscheck import rphase
from drive import chains
seed, secs, d, N, n, mode = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
rng = random.Random(seed); t0 = time.time(); tot = 0; stats = {}; lib = {}
for ch in chains(d, mode):
    f = tempfile.mktemp(dir='.'); subprocess.run(['./search', str(d), str(N), str(n), 'all', ch, 'quiet', f'dump={f}'] + mode.split('+'), capture_output=True); lib[ch] = [l.split(' |')[0] for l in open(f)]; os.remove(f)
while time.time() - t0 < secs:
    ch = rng.choice(list(lib))
    words = [[rng.choice(lib[ch]) if rng.random() < .7 else rphase(rng, d, ch.split(','), 'lead' in mode, True, False, 2) for _ in range(rng.choice([1, 2, 3, 4, 5]))] for _ in range(200)]
    A = c2.fast('./search', d, N, n, mode, ch, words); B = c2.fast('./search', d, N, n, mode, ch, words, None, ['fullts'])
    for w, a, b in zip(words, A, B):
        tot += 1; stats[a] = stats.get(a, 0) + 1
        if a != b: print('MISMATCH', d, N, n, mode, ch, '\n'.join(w), 'summary', a, 'full', b); sys.exit(1)
print(f'd={d} N={N} n={n} {mode}: {tot} words, summary and full states agree. (disagree_N, hang_N, disagree_n, hang_n):', dict(sorted(stats.items())), flush=True)
