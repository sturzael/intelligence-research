"""Like crosscheck2, but the words are made of the delicate phases that the search keeps (query all). usage: crosscheck3.py seed seconds d N n mode"""
import random, subprocess, sys, time, os, tempfile
import crosscheck2 as c2
from crosscheck import parse
from drive import chains
seed, secs, d, N, n, mode = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]; c2.BUDGET = 1500000
rng = random.Random(seed); t0 = time.time(); tot = skipped = 0; stats = {}; lib = {}
for ch in chains(d, mode):
    f = tempfile.mktemp(dir='.'); subprocess.run(['./search', str(d), str(N), str(n), 'all', ch, 'quiet', f'dump={f}'] + [x for x in mode.split('+') if x != 'core'], capture_output=True); lib[ch] = [l.split(' |')[0] for l in open(f)]; os.remove(f)
while time.time() - t0 < secs:
    ch = rng.choice(list(lib)); words = [[rng.choice(lib[ch]) for _ in range(rng.choice([1, 2, 2, 3, 3]))] for _ in range(40)]; lt = [rng.randrange(2) for _ in range((d + 1) ** 2)] if 'rand' in mode and rng.random() < .5 else None
    F = c2.fast('./search', d, N, n, mode, ch, words, lt); ph = [[parse(x) for x in w] for w in words]; A = c2.naive(d, N, mode, ph, lt, False, 30); B = c2.naive(d, n, mode, ph, lt, False, 30)
    for w, f, a, b in zip(words, F, A, B):
        if a is None or b is None: skipped += 1; continue
        e = a + b; tot += 1; stats[e] = stats.get(e, 0) + 1
        if e != f: print('MISMATCH', d, N, n, mode, ch, lt, '\n'.join(w), 'naive', e, 'fast', f); sys.exit(1)
    skipped += 40 - min(len(A), len(B))
print(f'd={d} N={N} n={n} {mode}: {tot} words of kept phases agree ({skipped} too slow for the naive program). (disagree_N, hang_N, disagree_n, hang_n):', dict(sorted(stats.items())), flush=True)
