from vocabulary import LIBRARIES, apply, start, sweep, train


def run():
    chosen = train()
    for n in (5, 6, 7):
        for words in [()] + LIBRARIES:
            states = sweep(n, words)
            for target, (path, _, _) in states.items():
                assert apply(start(n), ''.join(path)) == target
            yield dict(n=n, vocabulary=words, selected=[k for k,v in chosen.items() if v == words],
                       targets=len(states), effort=sum(v[1] for v in states.values()),
                       compiled=sum(v[2] for v in states.values()),
                       words=sum(len(v[0]) for v in states.values()),
                       sweep_cost=max(v[1] for v in states.values()))
