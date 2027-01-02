"""The two Lean examples and the paper's core-language algorithms, written in the paper's own notation and run with my programs."""
import signal
from fractions import Fraction as F
import gen, paper_slow as P, translate

L, TH = P.lab, P.th
ANY, MIN, ALL, SMOR = 'any', 'min', 'all=', 'smor'
Z = F(0)

def strict(d):
    c = F(d - 1, d); w = (L(TH(c)),)
    ph = {'decide': (('inp', (((c, ALL), 'dec'),)),), 'adopt': (('inp', (((c, MIN), 'inp'),)),)}
    return ph, ((), (('decide', w), ('adopt', w)))

def cycle(d):
    lo, hi = F(1, d), F(d - 1, d)
    ph = {'thin': (('inp', (((lo, MIN), 'inp'), ((lo, ALL), 'vote'))), ('vote', (((Z, ANY), 'dec'),))),
          'level': (('inp', (((lo, ANY), 'a'), ((lo, ANY), 'b'))), ('a', (((Z, ANY), 'inp'),)), ('b', (((Z, ANY), 'dec'),))),
          'finish': (('inp', (((lo, MIN), 'v'),)), ('v', (((hi, ALL), 'dec'),)))}
    return ph, ((), (('thin', (L(TH(lo)), L(TH(hi)))), ('level', (L(), L('uf'), L(TH(hi)))), ('finish', (L(TH(lo)), L(TH(hi))))))

def report(name, alg, want_d, N, slow_to=0):
    ph, w = alg
    plist = list(ph.values())
    a = P.Alg(ph, w)
    print(f'{name}: R1-R4 (CAV) {P.legal(plist, True)}, all promises usable (L3) {not a.empty}, least d {P.denominator(plist)} (wanted {want_d}), RT {rt(plist)}')
    r = gen.fast([alg], N)[0]
    print('   counts engine  agree/terminate for n=1..%d:' % N, ' '.join(('A' if x else '-') + ('T' if y else '-') for x, y in r))
    if slow_to:
        s = [(a.agreement(n), a.termination(n)) for n in range(1, slow_to + 1)]
        print('   literal engine agree/terminate for n=1..%d:' % slow_to, ' '.join(('A' if x else '-') + ('T' if y else '-') for x, y in s), 'same' if s == r[:slow_to] else 'DIFFERENT')
    return r

def rt(plist):
    return not any({g[1] for g, _ in ins} >= {MIN, ALL} for ph in plist for _, ins in ph)

if __name__ == '__main__':
    for d in range(2, 7):
        r = report(f'strict({d})', strict(d), d, min(2 * d + 3, 13), {2: 5, 3: 5, 4: 5}.get(d, 0))
        assert all(r[n - 1] == ((n <= d), (n <= d)) for n in range(1, len(r) + 1))
    for d in range(2, 6):
        r = report(f'cycle({d})', cycle(d), d, min(2 * d + 3, 13), {2: 4, 3: 3}.get(d, 0))
        assert all(r[n - 1][1] == (n <= 2 * d) for n in range(1, len(r) + 1)), r
        print('   agreement holds exactly for n =', [n for n in range(1, len(r) + 1) if r[n - 1][0]])
    print('translation to Model.lean notation, strict(2):', translate.to_trees(strict(2)[0], strict(2)[1][1], 2))
    print('translation to Model.lean notation, cycle(3):', translate.to_trees(cycle(3)[0], cycle(3)[1][1], 3))
