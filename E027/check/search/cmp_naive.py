"""Compare the counting code (core.hpp through evaltool) with ../naive.py on random small algorithms.
Usage: cmp_naive.py <tool> <n> <how many> <seed> [max stem] [max path] [max phases]
Two comparisons per algorithm: the two verdicts (can disagree, can hang), and for every phase the full relation old inputs -> new inputs with what is decided / with machine p undecided."""
import sys, random, subprocess, time
sys.path.insert(0, sys.path[0] + '/..')
import naive
from itertools import product
PR = {'any': 0, 'min': 1, 'most': 2, 'all': 3}

def rnd_net_guards(R, d, first, k):
    """k guards that fit one random net (rules R3, R4 and the network rule)"""
    hear = R.choice([None] * 2 + list(range(d))); same = R.random() < .4
    out = []
    for _ in range(k):
        if hear is None: need = R.randrange(d)
        else: need = R.choice([0, hear])
        preds = ['any'] if need == 0 else ['any', 'all'] + ((['min'] + (['most'] if need % 2 == 0 else [])) if first else [])
        out.append((need, R.choice(preds)))
    return (hear, same), out
def rnd_path(R, d, first, lo, hi):
    P = []
    for i in range(R.randint(lo, hi)):
        w, (g,) = rnd_net_guards(R, d, first and i == 0, 1); P.append((w, g))
    return P
def rnd_phase(R, d, ms, mp):
    stem = rnd_path(R, d, True, 0, ms); on = not stem
    if R.random() < .45: return (stem, 'apart', rnd_path(R, d, on, 0, mp), rnd_path(R, d, on, 0, mp))
    w, (g, h) = rnd_net_guards(R, d, on, 2)
    return (stem, 'fork', w, g, h, rnd_path(R, d, False, 0, mp), rnd_path(R, d, False, 0, mp))
def enc_round(r): (h, s), (n, p) = r; return [-1 if h is None else h, int(s), n, PR[p]]
def enc(alg):
    o = [len(alg)]
    for ph in alg:
        o.append(len(ph[0])); [o.extend(enc_round(r)) for r in ph[0]]
        if ph[1] == 'apart': o.append(0); a, b = ph[2], ph[3]
        else:
            o.append(1); _, _, w, G, H, a, b = ph; o += [-1 if w[0] is None else w[0], int(w[1]), G[0], PR[G[1]], H[0], PR[H[1]]]
        for P in (a, b): o.append(len(P)); [o.extend(enc_round(r)) for r in P]
    return ' '.join(map(str, o))
def naive_rel(d, n, ph):
    D = [0] * (n + 1); U = [[0, 0] for _ in range(n + 1)]
    for inp in product((0, 1), repeat=n):
        s = sum(inp)
        for i, c in naive.phase(d, n, ph, inp):
            new = tuple(o if u is None else u for o, u in zip(inp, i)); t = sum(new)
            W = (1 if 0 in c else 0) | (2 if 1 in c else 0)
            for V in range(4):
                if V & ~W == 0: D[s] |= 1 << (V * (n + 1) + t)
            for p in range(n):
                if c[p] is None: U[s][inp[p]] |= 1 << (new[p] * (n + 1) + t)
    return ' '.join('%x %x %x' % (D[s], U[s][0], U[s][1]) for s in range(n + 1))

if __name__ == '__main__':
    tool, n, many, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    ms, mp, mph = (list(map(int, sys.argv[5:8])) + [2, 2, 3][len(sys.argv) - 5:]) if len(sys.argv) > 5 else (2, 2, 3)
    R = random.Random(seed); algs = []
    for _ in range(many):
        d = R.choice([1, 2, 2, 3, 3, 4, 5]); algs.append((d, [rnd_phase(R, d, ms, mp) for _ in range(R.randint(1, mph))]))
    out = subprocess.run([tool], input='\n'.join(f'{d} {n} {enc(a)}' for d, a in algs), capture_output=True, text=True, check=True).stdout.splitlines()
    t = time.time(); okv = okp = badv = badp = 0; tally = {}; first = None; lim = float(sys.argv[8]) if len(sys.argv) > 8 else 1e9
    for (d, a), line in zip(algs, out):
        if time.time() - t > lim: break
        parts = line.split(' | '); leg, x, y = map(int, parts[0].split())
        v = naive.check(d, n, a); tally[v] = tally.get(v, 0) + 1
        if (bool(x), bool(y)) == v: okv += 1
        else: badv += 1; first = first or (d, a, v, (x, y))
        for ph, q in zip(a, parts[1:]):
            if naive_rel(d, n, ph) == q.strip(): okp += 1
            else: badp += 1; first = first or (d, ph, naive_rel(d, n, ph), q)
    print(f'n={n} seed={seed}: verdict pairs agree {okv}, differ {badv}; phase relations agree {okp}, differ {badp}; verdicts seen (disagree, hang): {tally}; {time.time() - t:.0f}s')
    if first: print('  first difference:', first)
