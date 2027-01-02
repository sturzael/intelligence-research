"""Random words of phases: fast program (search ... eval) against naive.cpp (every machine, every heard set, every leader).
usage: crosscheck2.py seed seconds d N n mode [flags for both, e.g. tieany]"""
import random, subprocess, sys, time
from crosscheck import rphase, parse
from drive import chains
BUDGET = 400000
PR = {'any': 0, 'min': 1, 'smor': 2, 'all': 3, 'maxts': 4}; CP = {'all': 0, 'cast': 1, 'conv': 2}
def enc(word):
    out = [str(len(word))]
    for ph in word:
        names = {'inp': 0, 'dec': 1}
        for r in ph:
            for f in [r['send']] + [u[0] for u in r['upd']]: names.setdefault(f, len(names))
        out.append(str(len(ph)))
        for r in ph:
            out.append(' '.join(map(str, [names[r['send']], CP[r['cp']], -1 if r['hear'] is None else r['hear'], int(r['same']), int(r['ls']), int(r['lucky']), len(r['upd'])] + [x for f, k, p in r['upd'] for x in (names[f], k, PR[p])])))
    return '\n'.join(out)
def naive(d, n, mode, words, lt=None, tie=False, tmo=30):
    """results for as many words as finish within tmo seconds"""
    inp = f"{d} {n} {1 if 'ts' in mode else 2 if 'rand' in mode else 0} {int(tie)} {''.join(map(str, lt)) if lt else '-'}\n" + '\n'.join(enc(w) for w in words) + '\n'
    p = subprocess.Popen(['./naive', str(BUDGET)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    try: o, _ = p.communicate(inp, timeout=tmo)
    except subprocess.TimeoutExpired: p.kill(); o, _ = p.communicate()
    return [None if '?' in l else tuple(map(int, l.split())) for l in o.split('\n') if len(l.split()) == 2]
def fast(exe, d, N, n, mode, ch, words, lt=None, extra=()):
    a = [exe, d, N, n, 'all', ch, 'eval', 'quiet'] + [x for x in mode.split('+') if x != 'core'] + (['lt=' + ''.join(map(str, lt))] if lt else []) + list(extra)
    o = subprocess.run([str(x) for x in a], input='\n\n'.join('\n'.join(w) for w in words) + '\n\n', capture_output=True, text=True)
    r = [tuple(map(int, l.split())) for l in o.stdout.split('\n') if l]
    if len(r) != len(words): print('BROKEN', o.stderr, len(r)); sys.exit(1)
    return r
if __name__ == '__main__':
    seed, secs, d, N, n, mode = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]; extra = sys.argv[7:]
    rng = random.Random(seed); lead, ts, rand = 'lead' in mode, 'ts' in mode, 'rand' in mode; t0 = time.time(); tot = 0; stats = {}; skipped = 0
    while time.time() - t0 < secs:
        ch = rng.choice(chains(d, mode)); words = [[rphase(rng, d, ch.split(','), lead, ts, rand, 2) for _ in range(rng.choice([1, 2, 2, 3]))] for _ in range(40)]
        lt = [rng.randrange(2) for _ in range((d + 1) ** 2)] if rand and rng.random() < .7 else None
        F = fast('./search', d, N, n, mode, ch, words, lt, extra); ph = [[parse(x) for x in w] for w in words]
        A = naive(d, N, mode, ph, lt, 'tieany' in extra, 20); B = naive(d, n, mode, ph, lt, 'tieany' in extra, 20)
        for w, f, a, b in zip(words, F, A, B):
            if a is None or b is None: skipped += 1; continue
            e = a + b; tot += 1; stats[e] = stats.get(e, 0) + 1
            if e != f: print('MISMATCH', d, N, n, mode, ch, lt, '\n'.join(w), 'naive', e, 'fast', f); sys.exit(1)
        skipped += 40 - min(len(A), len(B))
    print(f'd={d} N={N} n={n} {mode} {extra}: {tot} random words agree ({skipped} too slow for the naive program). (disagree_N, hang_N, disagree_n, hang_n):', dict(sorted(stats.items())), flush=True)
