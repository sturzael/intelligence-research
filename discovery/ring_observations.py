"""Deterministic data for D13 and D14. Uses the original list simulator."""
from itertools import product

from vocabulary import apply


def programs(d, alphabet='LRS'):
    for length in range(d + 1):
        for tokens in product(alphabet, repeat=length):
            if length + tokens.count('T') <= d:
                yield ''.join(tokens)


def ordered(n):
    return ''.join(chr(65 + i) for i in range(n))


def observe(n, word):
    return apply(ordered(n), word.replace('T', 'LL'))
