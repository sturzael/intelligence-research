from forms import fits, observe, product, samples, search


def run():
    for k in range(-5, 6):
        data = observe(k, samples)
        test = observe(k, product(range(-4, 5), repeat=2))
        for n in (1, 3):
            candidates = search(data[:n])
            yield dict(k=k, data=data[:n], checked=169, candidates=candidates,
                       surviving=[p for p in candidates if fits(*p, test)])
