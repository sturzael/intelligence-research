"""Random words of phases: fast program (search ... eval) against the naive simulator (every machine, every heard set, every leader)."""
import random, subprocess, sys, time
from naive_ext import check, R
from drive import chains
PRED = {'any': 'any', 'min': 'min', 'mst': 'smor', 'all': 'all', 'mts': 'maxts'}

def parse(line):
    """'stem... P|J net:g,h I[...] D[...]' -> list of rounds for the naive simulator"""
    a, b, c = line.index('I['), line.index('] D['), line.rindex(']')
    head = line[:a].split(); I = line[a+2:b].split(); D = line[b+4:c].split(); rounds = []; k = [0]
    def fresh(): k[0] += 1; return f'f{k[0]}'
    def add(src, tok, dsts):
        net, gs = tok.split(':'); gs = gs.split(',')
        upd = [(f, int(g[3]), PRED[g[:3]]) for f, g in zip(dsts, gs)]
        cp = {'A': 'all', 'B': 'cast', 'C': 'conv'}[net[0]]; r = net[1:]
        if cp == 'cast': rounds.append(R(src, cp, upd, ls=r == 'l', same=r == 's'))
        else: rounds.append(R(src, cp, upd, hear=None if r[0] == '-' else int(r[0]), same=r.endswith('s')))
    def path(src, toks, end):
        for i, t in enumerate(toks):
            lucky = t.endswith('!'); dst = end if i + 1 == len(toks) else fresh(); add(src, t.rstrip('!'), [dst]); rounds[-1]['lucky'] = lucky; src = dst
    joint = None
    if head[-1] == 'P': head.pop()
    else: joint = head.pop(); assert head.pop() == 'J'
    cur = 'inp'
    for t in head: f = fresh(); add(cur, t, [f]); cur = f
    if joint is None:
        # separate rounds: order does not matter for the phase; do the decision path first so that inp is still the old one when it is sent
        if D != ['-']: path(cur, D, 'dec')
        if I != ['-']: path(cur, I, 'inp')
    else:
        y = 'inp' if I in (['.'], ['!']) else fresh(); z = 'dec' if D == ['.'] else fresh(); add(cur, joint, [y, z]); rounds[-1]['lucky'] = I == ['!']
        if y != 'inp': path(y, I, 'inp')
        if z != 'dec': path(z, D, 'dec')
    return rounds

def nets(d, lead):
    r = ['A' + h + s for h in ['-'] + [str(c) for c in range(d)] for s in ('', 's')]
    return r + (['B-', 'Bs', 'Bl'] + ['C' + h for h in ['-'] + [str(c) for c in range(d)]] if lead else [])
def fits(net, g, inp, ts):
    need, p = int(g[3]), g[:3]
    if net[0] == 'B': return g == 'any0' and not (inp and ts)
    if not inp and p in ('min', 'mst', 'mts'): return False
    if inp and ts and p != 'mts': return False
    return net[1] == '-' or need == 0 or need == int(net[1])
def rnd(rng, d, ch, lead, ts, inp, conv=True, joint=False):
    while True:
        n = rng.choice(nets(d, lead)); gs = [rng.choice(ch) for _ in range(2 if joint else 1)]
        if (conv or n[0] != 'C') and all(fits(n, g, inp, ts) for g in gs): return n + ':' + ','.join(gs)
def rphase(rng, d, ch, lead, ts, rand, maxlen):
    stem = [rnd(rng, d, ch, lead, ts, i == 0) for i in range(rng.choice([0, 0, 1, 1, 2][:maxlen + 3]))]; root = not stem; bang = '!' if rand and rng.random() < .4 else ''
    def path(first_inp, lo):
        L = rng.choice([lo, 1, 1, 2] if maxlen > 1 else [lo, 1, 1]); return [rnd(rng, d, ch, lead, ts, first_inp and i == 0, conv=i + 1 < L) for i in range(L)]
    if rng.random() < .5:
        I = path(root, 1); D = path(root, 1); I[-1] += bang
        if rng.random() < .15: I = ['-']
        elif rng.random() < .15: D = ['-']
        return ' '.join(stem + ['P', 'I[' + ' '.join(I) + ']', 'D[' + ' '.join(D) + ']'])
    while True:
        I, D = path(False, 0), path(False, 0); j = rnd(rng, d, ch, lead, ts, root, joint=True)
        if j[0] == 'C' and (not I or not D): continue
        if not I and D and D[0][0] == 'B' or not D and I and I[0][0] == 'B': continue      # R7
        if I: I[-1] += bang
        return ' '.join(stem + ['J', j, 'I[' + (' '.join(I) or bang or '.') + ']', 'D[' + (' '.join(D) or '.') + ']'])

if __name__ == '__main__':
    seed, secs, d, N, n, mode = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]; extra = sys.argv[7:]
    exe = './search'; rng = random.Random(seed); lead, ts, rand = 'lead' in mode, 'ts' in mode, 'rand' in mode; t0 = time.time(); tot = 0; stats = {}
    while time.time() - t0 < secs:
        ch = rng.choice(chains(d, mode)); words = [[rphase(rng, d, ch.split(','), lead, ts, rand, 2 if max(N, n) < 4 else 1) for _ in range(rng.choice([1, 2, 2, 3]))] for _ in range(20)]
        lt = None
        if rand and rng.random() < .7: lt = [rng.randrange(2) for _ in range((d + 1) ** 2)]
        Lt = (lambda a, b: lt[a * (d + 1) + b]) if lt else (lambda a, b: 0 if a else 1)
        args = [exe, d, N, n, 'all', ch, 'eval', 'quiet'] + [x for x in mode.split('+') if x != 'core'] + (['lt=' + ''.join(map(str, lt))] if lt else []) + extra
        o = subprocess.run([str(a) for a in args], input='\n\n'.join('\n'.join(w) for w in words) + '\n\n', capture_output=True, text=True)
        res = [tuple(map(int, l.split())) for l in o.stdout.split('\n') if l]
        if len(res) != len(words): print('BROKEN', o.stderr, len(res)); sys.exit(1)
        for w, r in zip(words, res):
            if time.time() - t0 > secs: break
            ph = [parse(x) for x in w]; exp = []
            for m in (N, n): a, h = check(d, m, ph, mode='ts' if ts else 'rand' if rand else 'plain', Lt=Lt, ties_any='tieany' in extra); exp += [int(a), int(h)]
            tot += 1; stats[tuple(exp)] = stats.get(tuple(exp), 0) + 1
            if tuple(exp) != r: print('MISMATCH', d, N, n, mode, ch, lt, '\n'.join(w), 'naive', exp, 'fast', r); sys.exit(1)
    print(f'd={d} N={N} n={n} {mode} {extra}: {tot} random words agree. (disagree_N, hang_N, disagree_n, hang_n) counts:', dict(sorted(stats.items())), flush=True)
