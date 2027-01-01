from itertools import product
from vocabulary import BASE, apply, inverse, start, sweep


def dictionary(n):
    # Reuse the prefix once. Each new string costs one primitive.
    actions = {'': start(n)}
    for length in range(1, 7):
        for ops in product(BASE, repeat=length):
            word = ''.join(ops)
            actions[word] = apply(actions[word[:-1]], word[-1])
    return actions


def learn():
    best, rules = {}, {}
    for word, state in dictionary(5).items():
        if state in best:
            rules[word] = best[state]
        else:
            best[state] = word
    return rules


def search(n, forbidden, target=None):
    # Each entry stores the actual local path from that side's origin.
    origin = start(n)
    layers = [[origin], [target]]
    paths = [{origin: ''}, {target: ''}]
    used = checks = 0
    while layers[0] and layers[1]:
        side = int(target is not None and len(layers[1]) < len(layers[0]))
        new = []
        for state in layers[side]:
            for op in BASE:
                if target is not None and used == 3000:
                    return None, used, checks
                word = paths[side][state] + (inverse(op) if side else op)
                if forbidden:
                    checks += 1
                    if any(word[-i:] in forbidden for i in range(2, min(6, len(word))+1)):
                        continue
                used += 1
                dest = apply(state, word[-1])
                if dest in paths[side]:
                    continue
                paths[side][dest] = word
                if target is not None and dest in paths[1-side]:
                    return paths[0][dest] + inverse(paths[1][dest]), used, checks
                new.append(dest)
        layers[side] = new
    return paths[0] if target is None else None, used, checks


def run():
    rules = learn()
    for n in (6, 7):
        truth = sweep(n, ())
        order = list(truth)
        actions = dictionary(n)
        guarded = {w for w, r in rules.items() if actions[w] == actions[r]}
        for name, forbidden in [('base', set()), ('cancel', {'LR', 'RL', 'SS'}),
                                ('raw', set(rules)), ('guard', guarded)]:
            paths, used, checks = search(n, forbidden)
            wrong = [t for t in paths if len(paths[t]) != len(truth[t][0])]
            missing = [t for t in order if t not in paths]
            yield dict(n=n, method=name, rules=len(forbidden), used=used, checks=checks,
                       training=len(actions)-1 if name in ('raw', 'guard') else 0,
                       calibration=len(actions)-1 if name == 'guard' else 0,
                       missing=len(missing), wrong=len(wrong), examples=(missing+wrong)[:3])
            if n == 7:
                for group, targets in [('hard', order[-64:]), ('broad', order[1::79][:64])]:
                    trials = []
                    for target in targets:
                        path, cost, queries = search(n, forbidden, target)
                        if path is not None:
                            assert apply(start(n), path) == target
                        trials.append([target, path, cost, queries])
                    yield dict(n=n, method=name, group=group, trials=trials)
