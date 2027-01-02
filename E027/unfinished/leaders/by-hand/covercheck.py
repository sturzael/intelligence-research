"""Random phases (up to 3 rounds per path) must each be matched or beaten by one of the phases the search keeps. usage: covercheck.py seed count d N n mode"""
import random, subprocess, sys
from crosscheck import rphase
from drive import chains
seed, cnt, d, N, n, mode = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]; rng = random.Random(seed); tot = bad = 0
for ch in chains(d, mode):
    for q in ('agree', 'cons', 'all'):
        L = [rphase(rng, d, ch.split(','), 'lead' in mode, 'ts' in mode, 'rand' in mode, 2) for _ in range(cnt)]
        r = subprocess.run(['./search', str(d), str(N), str(n), q, ch, 'cover', 'quiet'] + [x for x in mode.split('+') if x != 'core'], input='\n'.join(L) + '\n', capture_output=True, text=True)
        tot += cnt; bad += r.returncode != 0
        if r.returncode: print(ch, q, r.stdout[:1500], r.stderr[:300])
print(f'd={d} N={N} n={n} {mode}: {tot} random phases checked against the kept ones, {bad} runs with a phase not covered', flush=True)
