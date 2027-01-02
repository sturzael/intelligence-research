"""Random long phases built from a tree, in the paper's notation, with interleaved branches and reused field names."""
import paper_slow as P


def build(rng, guards, stem, kind, a, b, pool=('a', 'b', 'c', 'd')):
    """stem rounds, then kind 'fork' (one round, two fields) or 'apart' (two rounds) or 'one', then a more rounds to inp, b more to dec."""
    eph = [g for g in guards if g[1] in ('any', 'all=')]
    # rounds as (source node, [(target node, kind)]), nodes are ids; 0 is the input, 'I' and 'D' the two ends
    fresh = iter(range(1, 99))
    rounds, node = [], 0
    for _ in range(stem):
        t = next(fresh); rounds.append((node, [t])); node = t

    def chain(n, k, end):
        out = []
        for i in range(k):
            t = end if i == k - 1 else next(fresh)
            out.append((n, [t])); n = t
        return out
    if kind == 'fork':
        x = 'I' if a == 0 else next(fresh)
        y = 'D' if b == 0 else next(fresh)
        both = [x, y]; rng.shuffle(both)
        rounds.append((node, both))
        A, B = chain(x, a, 'I') if a else [], chain(y, b, 'D') if b else []
    else:
        A, B = chain(node, a, 'I') if a else [], chain(node, b, 'D') if b else []
    for _ in range(300):                     # interleave the branches; a round sending inp must precede the update of inp
        mix, p, q = [], list(A), list(B)
        while p or q:
            mix.append((p if p and (not q or rng.random() < .5) else q).pop(0))
        all_r = rounds + mix
        names = {0: 'inp', 'I': 'inp', 'D': 'dec'}
        for _, ts in all_r:
            for t in ts:
                names.setdefault(t, rng.choice(pool))
        ph, want = [], []
        made = {0: 0}
        for i, (s, ts) in enumerate(all_r, 1):
            use = guards if s == 0 else eph
            ph.append((names[s], tuple((rng.choice(use), names[t]) for t in ts)))
            want.append((made[s], names[s]))
            for t in ts:
                made[t] = i
        ph = tuple(ph)
        if P.once_per_list([ph]) and all((P.lu(ph, r[0], i), r[0]) == w for (i, r), w in zip(enumerate(ph, 1), want)) and P.legal([ph], True):
            return ph
    return None


def random_shape(rng, longest):
    kind = rng.choice(('fork', 'apart', 'apart', 'one'))
    stem = rng.randint(0, longest)
    a, b = rng.randint(0, longest), rng.randint(0, longest)
    if kind == 'apart':
        a, b = max(a, 1), max(b, 1)
    if kind == 'one':
        kind = 'apart'
        if rng.random() < .5: a, b = max(a, 1), 0
        else: a, b = 0, max(b, 1)
    return stem, kind, a, b


def random_phase(rng, guards, longest=3):
    while True:
        ph = build(rng, guards, *random_shape(rng, longest))
        if ph:
            return ph
