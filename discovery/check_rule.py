"""Check whether two L/R/S programs agree at every size from d onwards."""
from argparse import ArgumentParser

from ring_observations import observe


def check(first, second):
    if set(first + second) - set('LRS'):
        raise ValueError('Use L, R and S only')
    d = max(3, len(first), len(second))
    n = d+1
    bit = lambda w: w.count('R') > w.count('L')
    if observe(n, first) != observe(n, second):
        return d, n
    if bit(first) != bit(second):
        # At 2d+1 matching outputs would force the same signed count.
        witness = 2*d+1
        assert observe(witness, first) != observe(witness, second)
        return d, witness
    return d, None


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('first')
    parser.add_argument('second')
    args = parser.parse_args()
    try:
        d, size = check(args.first, args.second)
    except ValueError as e:
        parser.error(str(e))
    if size is None:
        print(f'Equivalent on every ring of at least {d} tiles.')
    else:
        print(f'Counterexample on {size} tiles.')
        for w in (args.first, args.second):
            print(w or '(empty)', [ord(c)-65 for c in observe(size, w)])
