from itertools import product


def observations(hidden, points):
    for x, y in points:
        yield x, y, x+y-hidden*(2*y+1), y+1


def errors(s, data):
    return sum((a+s*b*b, b) != (x+s*y*y+y, y+1) for x, y, a, b in data)


def run():
    train = list(product(range(-2, 3), repeat=2))
    test = sorted(set(product(range(-5, 6), repeat=2)) - set(train))
    for hidden in range(-4, 5):
        counts = [errors(s, observations(hidden, train)) for s in range(-6, 7)]
        best = counts.index(min(counts))-6
        yield dict(hidden=hidden, train_errors=counts, selected=best,
                   test_errors=errors(best, observations(hidden, test)),
                   identity_errors=errors(0, observations(hidden, test)))
