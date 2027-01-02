"""Compare two evaluators line by line on random algorithms. Usage: cmp_brute.py <tool1> <tool2> <n> <how many> <seed> [max stem] [max path] [max phases] [denominators, comma separated]"""
import sys, random, subprocess, time
from cmp_naive import rnd_phase, enc
t1, t2, n, many, seed = sys.argv[1], sys.argv[2], *map(int, sys.argv[3:6])
ms, mp, mph = map(int, sys.argv[6:9]) if len(sys.argv) > 8 else (2, 2, 3)
ds = list(map(int, sys.argv[9].split(','))) if len(sys.argv) > 9 else [1, 2, 2, 3, 3, 4, 5]
R = random.Random(seed); lines = []
for _ in range(many):
    d = R.choice(ds); lines.append(f'{d} {n} {enc([rnd_phase(R, d, ms, mp) for _ in range(R.randint(1, mph))])}')
t = time.time(); o = [subprocess.run([x], input='\n'.join(lines), capture_output=True, text=True, check=True).stdout.splitlines() for x in (t1, t2)]
ok = bad = pok = pbad = 0; first = None; tally = {}
for l, a, b in zip(lines, *o):
    a, b = a.split(' | '), b.split(' | '); va, vb = a[0].split()[1:], b[0].split()[1:]; tally[tuple(vb)] = tally.get(tuple(vb), 0) + 1
    if va == vb: ok += 1
    else: bad += 1; first = first or (l, va, vb)
    for p, q in zip(a[1:], b[1:]):
        if p.strip() == q.strip(): pok += 1
        else: pbad += 1; first = first or (l, p, q)
assert len(o[0]) == len(o[1]) == len(lines)
print(f'{t1} against {t2}, n={n} seed={seed}: verdict pairs agree {ok}, differ {bad}; phase relations agree {pok}, differ {pbad}; verdicts (disagree, hang) {tally}; {time.time() - t:.0f}s')
if first: print('  first difference:', first)
