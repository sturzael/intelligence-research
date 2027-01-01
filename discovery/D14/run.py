"""Compressed pair counts retain both types of selection error."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import comb

from ring_observations import observe, programs


def examples(d, alphabet):
    groups = defaultdict(Counter)
    for word in programs(d, alphabet):
        features = tuple(word.count(c) for c in alphabet)
        groups[observe(d, word)][features, observe(2*d+2, word)] += 1
    hist = Counter()
    for group in groups.values():
        for a, b in combinations_with_replacement(group, 2):
            count = comb(group[a], 2) if a == b else group[a]*group[b]
            if count:
                diff = tuple(x-y for x, y in zip(a[0], b[0]))
                hist[diff, a[1] == b[1]] += count
    return hist


def fit_error(weights, hist):
    merges = splits = 0
    for (diff, same), count in hist.items():
        match = sum(a*b for a, b in zip(weights, diff)) == 0
        if match and not same:
            merges += count
        if not match and same:
            splits += count
    return dict(merges=merges, splits=splits)


def learn(dim, training):
    errors = {w: sum(fit_error(w, training).values())
              for w in product(range(-2, 3), repeat=dim)}
    best = min(errors.values())
    options = sorted(w for w, e in errors.items() if e == best)
    chosen = min(options, key=lambda w: (sum(map(abs, w)), w))
    return dict(attempts=len(errors), min_errors=best, minimisers=options,
                chosen=chosen, histogram=sorted(Counter(errors.values()).items()))


def run():
    for alphabet in ('LRS', 'LRST'):
        training = Counter()
        for d in range(3, 6):
            training.update(examples(d, alphabet))
        fit = learn(len(alphabet), training)
        yield dict(alphabet=alphabet, train_pairs=training.total(), **fit)
        models = dict(learned=fit['chosen'], empty=(0,)*len(alphabet),
                      length=(1,)*len(alphabet),
                      swaps=tuple(int(c == 'S') for c in alphabet),
                      left=tuple(int(c == 'L') for c in alphabet))
        for d in range(6, 9):
            data = examples(d, alphabet)
            yield dict(d=d, alphabet=alphabet, pairs=data.total(),
                       breaks=sum(c for (_, same), c in data.items() if not same),
                       errors={m: fit_error(w, data) for m, w in models.items()})
