"""Randomised algorithms: can a value be decided that was nobody's input? Word search (query valid) for d+1 against n. usage: valid_all.py d nlist number_of_random_toss_rules seed"""
import random, subprocess, sys
from drive import chains
d = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2].split(',')]; k = int(sys.argv[3]); rng = random.Random(int(sys.argv[4])); runs = bad = inc = 0
L = [None] + [''.join(rng.choice('01') for _ in range((d + 1) ** 2)) for _ in range(k)]
for n in ns:
    for m in (['rand'], ['lead', 'rand']):
        for ch in chains(d, 'rand'):
            for t in L:
                r = subprocess.run(['./search', str(d), str(d + 1), str(n), 'valid', ch, 'quiet'] + m + ([f'lt={t}'] if t else []), capture_output=True, text=True); runs += 1
                if 'INCOMPLETE' in r.stdout: inc += 1
                if r.returncode or 'none' not in r.stdout: bad += 1; print('FOUND', d, n, m, ch, t, r.stdout[:800], r.stderr[:200], flush=True)
    print(f'd={d} n={n}: so far {runs} runs, {bad} counterexamples, {inc} incomplete', flush=True)
