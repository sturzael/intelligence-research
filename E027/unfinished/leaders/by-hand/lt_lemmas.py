"""One-phase lemmas for toss rules Lt(t0, t1): all of them for d=2 (k=0), or k random ones. usage: lt_lemmas.py d nlist k seed"""
import random, subprocess, sys
from drive import chains
d = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2].split(',')]; k = int(sys.argv[3]); rng = random.Random(int(sys.argv[4]))
pairs = [(a, b) for a in range(d + 1) for b in range(d + 1) if a + b <= d + 1]
def tab(bits):
    t = [0] * (d + 1) ** 2
    for (a, b), x in zip(pairs, bits): t[a * (d + 1) + b] = x
    return ''.join(map(str, t))
L = [tab([i >> j & 1 for j in range(len(pairs))]) for i in range(1 << len(pairs))] if k == 0 else [tab([rng.randrange(2) for _ in pairs]) for _ in range(k)]
bad = runs = pairs_ = outs = 0
for n in ns:
    for ch in chains(d, 'rand'):
        for t in L:
            r = subprocess.run(['./search', str(d), str(d + 1), str(n), 'all', ch, 'lead', 'rand', 'lemma', 'quiet', 'lt=' + t], capture_output=True, text=True); runs += 1
            if r.returncode or 'INCOMPLETE' in r.stdout or 'lemmas hold' not in r.stdout: bad += 1; print('NOT FINE', d, n, ch, t, r.stdout[:600], r.stderr[:200], flush=True)
    print(f'd={d} n={n}: so far {runs} runs over {len(L)} toss rules, {bad} not fine', flush=True)
