"""Every random phase must appear in the closed set of phases. Usage: cross_closure.py seed d lo hi count guards..."""
import os, random, subprocess, sys
from fractions import Fraction as F
import build, gen, paper_slow as P
seed, d, lo, hi, count = map(int, sys.argv[1:6]); gs = sys.argv[6:]
here = os.path.dirname(os.path.abspath(__file__))
dump = set(subprocess.run([here + '/closure', str(d), str(lo), str(hi), 'all'] + gs, env={'DUMP': '1'}, capture_output=True, text=True, check=True).stdout.split())
name = {'any': 'any', 'min': 'min', 'smor': 'smor', 'all': 'all='}
guards = [(F(g.split(':')[0]), name[g.split(':')[1]]) for g in gs]
rng = random.Random(seed)
lines, seen = [], []
ths = sorted({g[0] for g in guards})
for _ in range(count):
    ph = build.random_phase(rng, guards, 3)
    labels = []
    for send, ins in ph:
        l = set()
        if rng.random() < .4: l.add('uf')
        good = [c for c in ths if all(g[0] in (0, c) for g, _ in ins)]
        if good and rng.random() < .6: l.add(('th', rng.choice(good)))
        labels.append(frozenset(l))
    line = gen.to_line({'P': ph}, ((), (('P', tuple(labels)),)), 1).split()
    lines.append(' '.join(line[2:-3])); seen.append((ph, labels))
out = subprocess.run([here + '/relations', str(lo), str(hi)], input='\n'.join(lines) + '\n', capture_output=True, text=True, check=True).stdout.split()
assert len(out) == count
miss = [i for i, o in enumerate(out) if o not in dump]
print(f'd {d} machines {lo},{hi} guards {" ".join(gs)}: {count} random phases of up to 10 rounds, {len(miss)} not in the closed set; they hit {len(set(out))} of {len(dump)} members')
for i in miss[:3]: print('MISSING', seen[i])
