"""The separate labeller. Only ordered lists of word classes go to the search."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from lab.observations import play

DECODE = str.maketrans("012", "LRX")


def simulate(g, extra):
    d = g+extra
    horizon = 2*d+g
    sizes = list(range(2*g+1, horizon+1))
    start = perf_counter_ns()
    source = defaultdict(list)
    letters = count = 0
    for n in range(d+1):
        for tokens in product("012", repeat=n):
            w = "".join(tokens)
            letters += n
            count += 1
            source[play(w.translate(DECODE), 2*g, g)].append(w)
    middle = perf_counter_ns()
    cells = []
    for group in source.values():
        future = defaultdict(list)
        for w in group:
            plain = w.translate(DECODE)
            future[tuple(play(plain, m, g) for m in sizes)].append(w)
        cells.append(list(future.values()))
    end = perf_counter_ns()
    info = dict(g=g, d=d, through=horizon, words=count, moves=letters, initial=len(cells),
                future_simulations=len(sizes)*count, future_moves=len(sizes)*letters)
    return cells, info, dict(source_ns=middle-start, direct_ns=end-middle)


def first_split(g, xy, limit):
    if not xy:
        return None
    x, y = (w.translate(DECODE) for w in xy)
    return next((m for m in range(2*g+1, limit+1) if play(x, m, g) != play(y, m, g)), None)
