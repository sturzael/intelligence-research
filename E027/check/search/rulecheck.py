"""The real counterexamples that rules.cpp finds once some of the paper's rules are dropped, checked with the separate evaluators (count2.py, brute up to 5 machines)."""
import count2
from witness import parse, legal, tool
L = [('claim 1 without R4 (a share of 0 with `all`)', 3, 5, '2 1 3 -1 0 0 0 1 0 0 0 1 0 0 3 1 0 1 0 0 0 0 5 0 0 0 3 1 0 0 0 1 0 0 3 0 1 0 0 0 0 0 3 3 -1 0 0 0 1 0 0 0 1 0 0 3'),
     ('solving at d+1 but not at n, without R4', 3, 5, '2 2 5 0 0 0 3 1 0 0 0 1 0 0 3 0 1 0 0 0 0 0 3 0 5 0 0 0 3 1 0 0 0 1 0 0 3 0 1 0 0 0 0 0 3 4 1 0 0 0 0 0 0 3 1 0 0 0 1 0 0 3 1 0 1 0 1 0 5 0 0 0 3 1 0 0 0 1 0 0 3 0 1 0 0 0 0 0 3 4 1 0 0 0 0 0 0 3 1 0 0 0 1 0 0 3'),
     ('claim 1 without R2 and without the network rule', 4, 7, '3 2 2 -1 0 1 3 2 0 0 0 1 2 0 2 0 1 3 2 2 0 1 3 -1 0 0 0 1 -1 0 1 0 1 -1 0 2 3 0 2 1 0 0 0 2 0 1 3 1 -1 0 2 3'),
     ('solving at d+1 but not at n, without R2, R3 and the network rule', 4, 7, '3 2 4 1 0 1 3 0 1 0 0 1 0 1 3 2 0 0 0 1 2 0 1 1 2 1 2 2 0 2 2 2 0 1 3 1 2 0 1 3 1 2 0 1 1 0 4 2 0 2 2 0 1 0 0 1 0 1 3 2 0 0 0 1 2 1 1 1')]
for name, m, n, txt in L:
    d, rest = int(txt.split()[0]), ' '.join(txt.split()[1:]); alg = parse(list(map(int, rest.split())))
    print(f'{name}: d={d}, {len(alg)} phases, legal in the core language: {legal(d, alg)}')
    for s in range(1, n + 2): r = {'count': tool('bin/evaltool', d, s, rest), 'count2': count2.verdict(d, s, alg, True), **({'brute': tool('bin/brute', d, s, rest)} if s <= 5 else {})}; assert len(set(r.values())) == 1, r; print(f'   n={s}: (can disagree, can hang) = {r["count"]}   ({", ".join(r)} agree)', flush=True)
