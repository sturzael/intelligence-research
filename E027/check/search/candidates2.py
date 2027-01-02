"""The brief's candidates B_d (claim 3) and A_d (claim 4) at every size 1..top with the second counting evaluator, and at small sizes with ../naive.py and the machine-by-machine C++ code."""
import subprocess, sys, time
sys.path.insert(0, sys.path[0] + '/..')
import naive, count2
from cmp_naive import enc
from witness import legal
def B(d): return [([], 'fork', (d - 1, False), (d - 1, 'min'), (d - 1, 'all'), [], [])]
def A(d):
    any0, last = (0, 'any'), ((d - 1, False), (0, 'any'))
    return [([], 'fork', (1, False), (1, 'min'), (1, 'all'), [], [last]), ([((None, False), any0)], 'apart', [((None, True), any0)], [last]), ([], 'apart', [], [((1, False), (1, 'min')), ((d - 1, False), (d - 1, 'all'))])]
for name, f in (('B', B), ('A', A)):
    for d in range(2, 8):
        alg = f(d); lim = d + 1 if name == 'B' else 2 * d + 1; top = min(lim + 1, 15); txt = enc(alg); rows = {}
        for n in range(1, top + 1):
            r = {'count2': count2.verdict(d, n, alg)}
            l = subprocess.run(['bin/evaltool'], input=f'{d} {n} {txt}', capture_output=True, text=True, check=True).stdout.split(' | ')[0].split(); r['evaltool'] = (l[1] == '1', l[2] == '1')
            if n <= 5: l = subprocess.run(['bin/brute'], input=f'{d} {n} {txt}', capture_output=True, text=True, check=True).stdout.split(' | ')[0].split(); r['brute'] = (l[1] == '1', l[2] == '1')
            if n <= 3: r['naive'] = tuple(map(bool, naive.check(d, n, alg)))
            assert len(set(r.values())) == 1, (name, d, n, r); rows[n] = r['count2']
        print(f'{name}_{d}: legal {legal(d, alg)}. can disagree at {[n for n in rows if rows[n][0]]}, can hang at {[n for n in rows if rows[n][1]]}, sizes checked 1..{top} (all evaluators agree)', flush=True)
