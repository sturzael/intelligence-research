"""Random core ConsL algorithms in the paper's notation, and translation to check.cpp's input."""
import random
import subprocess
from fractions import Fraction as F
import paper_slow as P

PRED = {'any': 0, 'smor': 1, 'min': 2, 'all=': 3}


def chain(rng, d):
    """A random maximal chain of legal guards whose thresholds (halved for smor) are multiples of 1/d."""
    sel = rng.choice(('min', 'smor'))
    ths = [F(i, d) for i in range(1, d)]
    ok = lambda g: g[1] != 'smor' or (g[0] / 2 * d).denominator == 1
    grid = [(t, p) for t in ths for p in ('any', sel, 'all=') if ok((t, p))]
    out = [(F(0), 'any')]
    while True:
        up = [g for g in grid if g != out[-1] and P.below(out[-1], g) and
              not any(h not in (g, out[-1]) and P.below(out[-1], h) and P.below(h, g) for h in grid)]
        if not up:
            return out
        out.append(rng.choice(up))


def random_phase(rng, guards, rounds, only_leaves, names=('a', 'b', 'c')):
    while True:
        ph, have = [], ['inp']
        for _ in range(rounds):
            send = rng.choice(have)
            k = rng.choice((1, 1, 2) if only_leaves else (1, 1, 2, 2, 3))
            upd = rng.sample(('inp', 'dec') + names, k)
            ins = []
            for f in upd:
                g = rng.choice(guards)
                if g[1] in ('min', 'smor') and send != 'inp':
                    g = guards[0]
                ins.append((g, f))
            ph.append((send, tuple(ins)))
            have += [f for f in upd if f not in have and f not in ('inp', 'dec')]
        ph = tuple(ph)
        if P.legal([ph], only_leaves):
            return ph


def random_label(rng, phases, rnd):
    out = set()
    if rng.random() < .35:
        out.add('uf')
    ths = sorted({g[0] for g in P.guards_of(phases)})
    good = [c for c in ths if all(g[0] in (0, c) for g, _ in rnd[1])]
    if good and rng.random() < .6:
        out.add(('th', rng.choice(good)))
        if rng.random() < .1:
            out.add(('th', rng.choice(good)))
    return frozenset(out)


def random_alg(rng, d, only_leaves=True, max_rounds=4, max_phases=3):
    guards = chain(rng, d)
    phases = {f'P{i}': random_phase(rng, guards, rng.randint(1, max_rounds), only_leaves)
              for i in range(rng.randint(1, max_phases))}
    plist = list(phases.values())
    assert P.legal(plist, only_leaves)
    part = lambda k: tuple((name, tuple(random_label(rng, plist, r) for r in phases[name]))
                           for name in (rng.choice(sorted(phases)) for _ in range(k)))
    return phases, (part(rng.randint(0, 3)), part(rng.randint(1, 2)))


def to_line(phases, word, N):
    num = {'inp': 0, 'dec': 1}
    seq, idx = [], {}
    def ref(entry):
        if entry not in idx:
            idx[entry] = len(seq)
            name, labels = entry
            s = [str(len(phases[name]))]
            for (send, ins), lab in zip(phases[name], labels, strict=True):
                for f in [send] + [u for _, u in ins]:
                    num.setdefault(f, len(num))
                s += [str(num[send]), str(len(ins))]
                for (t, p), u in ins:
                    s += [str(t.numerator), str(t.denominator), str(PRED[p]), str(num[u])]
                cs = [l[1] for l in lab if l != 'uf']
                s += [str(int('uf' in lab)), str(len(cs))]
                for c in cs:
                    s += [str(c.numerator), str(c.denominator)]
            seq.append(' '.join(s))
        return str(idx[entry])
    pre, cyc = [ref(e) for e in word[0]], [ref(e) for e in word[1]]
    return ' '.join([str(N), str(len(seq))] + seq + [str(len(pre))] + pre + [str(len(cyc))] + cyc)


def fast(algs, N):
    """[(agreement, termination) for n = 1..N] for each algorithm, by the count-based engine."""
    text = '\n'.join(to_line(ph, w, N) for ph, w in algs) + '\n'
    out = subprocess.run([__file__.rsplit('/', 1)[0] + '/check'], input=text, text=True,
                         capture_output=True, check=True).stdout.splitlines()
    assert len(out) == len(algs)
    return [[(c[0] == 'A', c[1] == 'T') for c in line.split()] for line in out]
