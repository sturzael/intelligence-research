def predict(k, a, x):
    return -x + a*x*(x-1)  # y = 0


def run():
    for k in range(-5, 6):
        alternatives = (-1, 0, 1)
        probes = range(5)
        predictions = [{a: predict(k, a, x) for a in alternatives} for x in probes]
        chosen = max(probes, key=lambda x: len(set(predictions[x].values())))
        for truth in alternatives:
            for x, table in enumerate(predictions):
                observed = predict(k, truth, x)
                remaining = [a for a in alternatives if table[a] == observed]
                yield dict(k=k, truth=truth, x=x, planned=x == chosen,
                           observed=observed, remaining=remaining)
