from vocabulary import apply, solve, start, sweep, train


def run():
    chosen = train()
    order = list(sweep(7, ()))
    for group, targets in [('hard', order[-64:]), ('broad', order[1::79][:64])]:
        assert len(targets) == 64
        for target in targets:
            results = {}
            for label, words in chosen.items():
                for both in (False, True):
                    path, cost = solve(target, words, both, 3000)
                    assert cost <= 3000
                    if path is not None:
                        assert apply(start(7), path) == target
                    results[label + ('_both' if both else '_forward')] = [path, cost]
            yield dict(group=group, target=target, trials=results)
