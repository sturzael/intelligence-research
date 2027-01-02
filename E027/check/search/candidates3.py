"""B_d and A_d for larger d, with the separately written counting evaluator only (the fast one stops at 15 machines). candidates3.py <d from> <d to>"""
import sys, time
sys.argv, args = [sys.argv[0]], sys.argv[1:]
import count2
from witness import legal
def B(d): return [([], 'fork', (d - 1, False), (d - 1, 'min'), (d - 1, 'all'), [], [])]
def A(d):
    any0, last = (0, 'any'), ((d - 1, False), (0, 'any'))
    return [([], 'fork', (1, False), (1, 'min'), (1, 'all'), [], [last]), ([((None, False), any0)], 'apart', [((None, True), any0)], [last]), ([], 'apart', [], [((1, False), (1, 'min')), ((d - 1, False), (d - 1, 'all'))])]
for d in range(int(args[0]), int(args[1]) + 1):
    t = time.time(); r = {n: count2.verdict(d, n, B(d)) for n in range(1, d + 3)}
    print(f'B_{d}: legal {legal(d, B(d))}. can disagree at {[n for n in r if r[n][0]]}, can hang at {[n for n in r if r[n][1]]}, sizes checked 1..{d + 2}; {time.time() - t:.0f}s', flush=True)
    t = time.time(); r = {n: count2.verdict(d, n, A(d)) for n in range(1, 2 * d + 3)}
    print(f'A_{d}: legal {legal(d, A(d))}. can hang at {[n for n in r if r[n][1]]}, can disagree at {[n for n in r if r[n][0]]}, sizes checked 1..{2 * d + 2}; {time.time() - t:.0f}s', flush=True)
