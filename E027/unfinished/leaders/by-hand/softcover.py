"""Random phases without "conv, then positive share" must be matched or beaten by a phase kept with the flag soft. usage: softcover.py seed count"""
import random, subprocess, sys
from crosscheck import rphase
from drive import chains
from given import hard
rng = random.Random(int(sys.argv[1])); cnt = int(sys.argv[2])
for d, n in ((2, 1), (3, 2), (3, 1)):
    for mode in ('lead', 'ts+lead', 'rand+lead'):
        tot = bad = 0
        for ch in chains(d, mode):
            L = [p for p in (rphase(rng, d, ch.split(','), True, 'ts' in mode, 'rand' in mode, 2) for _ in range(cnt)) if not hard(p)]
            r = subprocess.run(['./search', str(d), str(d + 1), str(n), 'all', ch, 'cover', 'quiet', 'soft'] + mode.split('+'), input='\n'.join(L) + '\n', capture_output=True, text=True)
            tot += len(L); bad += r.returncode != 0
            if r.returncode: print(ch, r.stdout[:800], r.stderr[:200])
        print(f'd={d} N={d+1} n={n} {mode} soft: {tot} random phases, {bad} runs with a phase not covered', flush=True)
