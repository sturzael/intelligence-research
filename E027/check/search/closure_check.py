"""Step 1 of the search done a second time in plain Python (count2.py, no shared code): how many different paths to the inputs, paths to the decision and stems are there, for every length?
Starts from single rounds and adds one legal round until nothing new appears. Prints the counts; compare with bin/lengths. Usage: closure_check.py mode d m n"""
import subprocess, sys
import count2
mode, d, m, n = sys.argv[1], *map(int, sys.argv[2:5]); S = [count2.Size(d, k) for k in (m, n)]
P = ['any', 'min', 'most', 'all']
def fits(on, h, G): need, p = G; return need < d and (need or p == 'any') and (p != 'most' or need % 2 == 0) and (p not in ('min', 'most') or on) and (h is None or (h < d and need in (0, h)))
le = lambda g, h: g[0] <= h[0] and (g[1] == 'any' or g[1] == h[1] or h[1] == 'all')
G = [(k, p) for k in range(d) for p in P if fits(True, None, (k, p))]; ok = [frozenset()]
for g in G: ok += [s | {g} for s in ok if all(le(g, h) or le(h, g) for h in s)]
orders = [s for s in ok if not any(s < t for t in ok)]
comps = [[(a, b, k - a - b) for a in range(k + 1) for b in range(k + 1 - a)] for k in (m, n)]
def down(menus): return frozenset(t for M in menus for t in (frozenset(v for i, v in enumerate(sorted(M)) if c >> i & 1) for c in range(1, 1 << len(M))))
def dec(i, F):                                     # what matters about a path to the decision at the small (i = 0) and the large size
    k = (m, n)[i]; has = lambda *v: any(set(v) <= M for M in F); D = (has(0), has(1), has(0, 1) and k >= 2); N = has(2)
    return {'agree': D, 'cons': (D, N) if i == 0 else N, 'term': N}[mode]
total = {'paths to the input': {}, 'paths to the decision': {}, 'stems': {}}
for O in orders:
    nets = [(h, s) for h in [None, *range(d)] for s in (False, True)]; R = {on: [((h, s), g) for h, s in nets for g in O if fits(on, h, g)] for on in (False, True)}
    fam = {r: [{x: down(frozenset(v for (v,) in t) for t in Z.menus(x, r[0], [r[1]])) for x in C} for Z, C in zip(S, comps)] for r in R[False]}
    reach = [{M: Z.fields(frozenset((v,) for v in M)) for M in down([frozenset([0, 1, 2])])} for Z in S]
    sig = lambda f: tuple(tuple(f[i][x] for x in comps[i]) for i in (0, 1))
    def close(first, grow, key):                   # breadth first: the number of rounds found is the smallest possible
        seen = set(); level = []; count = {}; k = 1
        for f in first:
            if key(f) not in seen: seen.add(key(f)); level.append(f)
        while level:
            count[k] = len(level); new = []
            for f in level:
                for g in grow(f):
                    if key(g) not in seen: seen.add(key(g)); new.append(g)
            level = new; k += 1
        return count
    def front(f):                                  # one more round in front of a path whose last round offers f[i][x]
        for r in R[False]:
            yield [{x: frozenset().union(*[f[i][z] for z in frozenset().union(*[reach[i][M] for M in fam[r][i][x]])]) for x in comps[i]} for i in (0, 1)]
    dk = lambda f: tuple(tuple(dec(i, f[i][x]) for x in comps[i]) for i in (0, 1))
    def behind(f):                                 # one more round behind a stem that offers f[i][ones]
        for r in R[False]: yield [{o: frozenset().union(*[fam[r][i][z] for z in frozenset().union(*[reach[i][M] for M in f[i][o]])]) for o in f[i]} for i in (0, 1)]
    starts = [[{o: down(frozenset(v for (v,) in t) for t in Z.menus((k - o, o, 0), r[0], [r[1]])) for o in range(k + 1)} for Z, k in zip(S, (m, n))] for r in R[True]]
    for name, c in (('paths to the input', close([fam[r] for r in R[False]], front, sig)), ('paths to the decision', close([fam[r] for r in R[False]], front, dk)), ('stems', close(starts, behind, lambda f: tuple(tuple(f[i].items()) for i in (0, 1))))):
        for k, v in c.items(): total[name][k] = total[name].get(k, 0) + v
mine = f'{mode} d={d} m={m} n={n}, {len(orders)} orders of guards together:' + ''.join(f'  {name}:' + ''.join(f' {v} with {k} round{"s" if k > 1 else ""},' for k, v in sorted(t.items())) for name, t in sorted(total.items()))
cpp = subprocess.run(['bin/lengths', mode, str(d), str(m), str(n)], capture_output=True, text=True, check=True).stdout.strip().replace(' (0 = every size at once)', '')
print(mine); print('   ' + ('same as the C++ program' if mine.split() == cpp.split() else 'DIFFERENT from the C++ program: ' + cpp), flush=True)
