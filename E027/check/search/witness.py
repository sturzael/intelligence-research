"""Faults that a chosen size m misses: let the search find an algorithm for (m, n), then check it with separate evaluators.
count = evaltool (counting, the code the search uses), count2 = count2.py (counting, written separately), brute = machine by machine in C++ (sizes up to 5, or 6 if asked), naive = built on ../naive.py (sizes up to 3, or 4 for d = 2 on request).
Legality is checked by a small Python copy of the rules in ../Model.lean."""
import subprocess, sys, time
sys.path.insert(0, sys.path[0] + '/..')
import naive, count2
from itertools import product
P = ['any', 'min', 'most', 'all']
def parse(nums):
    it = iter(nums); nx = lambda: next(it)
    def rnd(): h, s, k, p = nx(), nx(), nx(), nx(); return ((None if h < 0 else h, bool(s)), (k, P[p]))
    alg = []
    for _ in range(nx()):
        stem = [rnd() for _ in range(nx())]
        if nx(): h, s, a, b, c, e = (nx() for _ in range(6)); head = [stem, 'fork', (None if h < 0 else h, bool(s)), (a, P[b]), (c, P[e])]
        else: head = [stem, 'apart']
        i = [rnd() for _ in range(nx())]; c = [rnd() for _ in range(nx())]; alg.append(tuple(head + [i, c]))
    return alg
def legal(d, alg):
    """Model.lean: fits for every round, and all guards comparable. A guard here is (need, pred); for `most` need = 2k."""
    def fits(w, g, on): return g[0] < d and (g[0] or g[1] == 'any') and (g[1] != 'most' or g[0] % 2 == 0) and (g[1] not in ('min', 'most') or on) and (w[0] is None or (w[0] < d and g[0] in (0, w[0])))
    G = []; ok = True
    def path(Q, on):
        nonlocal ok
        for w, g in Q: ok = ok and bool(fits(w, g, on)); on = False; G.append(g)
        return on
    for ph in alg:
        on = path(ph[0], True)
        if ph[1] == 'apart': path(ph[2], on); path(ph[3], on)
        else:
            _, _, w, g, h, a, b = ph; ok = ok and bool(fits(w, g, on)) and bool(fits(w, h, on)); G.extend([g, h]); path(a, False); path(b, False)
    le = lambda g, h: g[0] <= h[0] and (g[1] == 'any' or g[1] == h[1] or h[1] == 'all')
    return ok and all(le(g, h) or le(h, g) for g in G for h in G)
def once_naive(d, n, alg):
    cur = {(i, False, False) for i in product((0, 1), repeat=n)}; und = {(i, p) for i, _, _ in cur for p in range(n)}; differ = False
    for ph in alg:
        st = {}
        for i in {c[0] for c in cur} | {c[0] for c in und}:
            st[i] = {(tuple(o if u is None else u for o, u in zip(i, y)), tuple(u is None for u in c), 0 in c, 1 in c) for y, c in naive.phase(d, n, ph, i)}
        cur = {(j, a or x, b or y) for i, a, b in cur for j, _, x, y in st[i]}; und = {(j, p) for i, p in und for j, u, _, _ in st[i] if u[p]}
        differ = differ or any(a and b for _, a, b in cur)
    return differ, bool(und)
def tool(t, d, n, txt): v = subprocess.run([t, 'once'], input=f'{d} {n} {txt}', capture_output=True, text=True, check=True).stdout.split(' | ')[0].split(); return bool(int(v[1])), bool(int(v[2]))
if __name__ == '__main__':
    jobs = [l.split() for l in sys.argv[1:]] if len(sys.argv) > 1 else [x.split() for x in
        ['agree 2 1 2', 'agree 2 2 3', 'cons 2 2 3', 'term 2 1 5', 'term 2 2 5', 'term 2 3 5', 'term 2 4 5', 'term 2 3 4', 'term 2 4 3', 'agree 3 1 4', 'agree 3 2 4', 'agree 3 3 4', 'cons 3 3 4', 'agree 3 3 2', 'agree 3 6 4',
         'term 3 1 7', 'term 3 2 7', 'term 3 3 7', 'term 3 4 7', 'term 3 5 7', 'term 3 6 7', 'term 3 5 4', 'term 3 6 4', 'term 3 9 4', 'agree 4 4 5', 'cons 4 4 5', 'agree 4 8 5', 'term 4 8 9', 'term 4 11 5', 'term 4 12 5']]
    for mode, d, m, n in jobs:
        d, m, n = int(d), int(m), int(n); o = subprocess.run(['bin/search', mode, str(d), str(m), str(n)], capture_output=True, text=True).stdout.splitlines()
        L = [l.split()[2:] for l in o if l.startswith('  ALG')]
        if not L: print(mode, d, m, n, 'search found nothing'); continue
        txt = ' '.join(min(L, key=len)); alg = parse(list(map(int, txt.split()))); res = {}
        for size in (m, n):
            res[size] = {'count': tool('bin/evaltool', d, size, txt), 'count2': count2.verdict(d, size, alg, True)}
            if size <= 5: res[size]['brute'] = tool('bin/brute', d, size, txt)
            if size <= 3: res[size]['naive'] = once_naive(d, size, alg)
        want = {'agree': lambda v, w: not v[0] and w[0], 'term': lambda v, w: not v[1] and w[1], 'cons': lambda v, w: v == (False, False) and w[1]}[mode]
        good = all(len(set(r.values())) == 1 for r in res.values()) and want(res[m]['count'], res[n]['count'])
        print(f'{mode} d={d}: {m} machines miss a fault of {n} machines. {len(alg)} phases, legal {legal(d, alg)}. ' + '; '.join(f'n={s} (disagree, hang): ' + ', '.join(f'{k} {v}' for k, v in r.items()) for s, r in res.items()) + f'. {"CONFIRMED" if good else "PROBLEM"}\n    ALG {d} {txt}', flush=True)
