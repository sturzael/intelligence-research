"""Only the observation generator knows the meaning of the alphabet."""
from itertools import combinations, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from lab.observations import groups, play

NAMES = tuple(map("".join, permutations("012")))


def cells(g):
    for cell in groups(g, g+1, 2*g):
        labels = {}
        output = []
        for w in cell:
            trace = tuple(play(w, m, g) for m in range(2*g+1, 3*g+3))
            output.append((w, labels.setdefault(trace, len(labels))))
        yield output


def volume(g):
    count = sum(3**k for k in range(g+2))
    moves = sum(k * 3**k for k in range(g+2))
    return dict(g=g, words=count, simulations=count*(g+3), primitive_moves=moves*(g+3))


def sample(g):
    strings, pairs = [], []
    for cell in cells(g):
        strings.extend(w for w, _ in cell)
        pairs.extend((x, y, a == b) for (x, a), (y, b) in combinations(cell, 2))
    return g, strings, pairs


def rename(name, row):
    g, strings, pairs = row
    tr = str.maketrans("LRX", name)
    code = {s: s.translate(tr) for s in strings}
    return (g, sorted(code.values()),
            sorted((min(code[x], code[y]), max(code[x], code[y]), eq) for x, y, eq in pairs))
