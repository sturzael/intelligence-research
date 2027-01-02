from itertools import product

samples = [(1, 0), (0, 1), (1, 1)]


def step(k, x, y):
    return y, k*y - x


def value(b, c, x, y):
    return x*x + b*x*y + c*y*y


def fits(b, c, observations):
    return all(value(b, c, x, y) == value(b, c, u, v)
               for x, y, u, v in observations)


def observe(k, points):
    return [(x, y, *step(k, x, y)) for x, y in points]


def search(observations):
    return [(b, c) for b, c in product(range(-6, 7), repeat=2)
            if fits(b, c, observations)]
