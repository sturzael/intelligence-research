"""Apply a saved program. No label access in make_tag. Combine pairs by counts."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
from time import perf_counter_ns

from solver import run_tag

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "R03"))
from synthesis import read


def make_tag(model, g):
    if "program" in model:
        return lambda w: run_tag(model["program"], g, w)

    def evaluate(w):
        result = []
        for register in model["updates"]:
            x = 0
            for t in w:
                m, b = register[int(t)]
                x = m*x+b
            result.append(x)
        return read(model["bits"], (*result, g))
    return evaluate


def pairs(n):
    return n*(n-1)//2


def tag_cost(model):
    if "program" in model:
        return 1+sum(t[0] == 2 for t in model["program"])
    return len(model["updates"])


def score(g, cells, info, models):
    timings = {}
    results = {}
    volumes = Counter()
    for name, model in models.items():
        if model is None:
            results[name] = None
            continue
        tick = perf_counter_ns()
        tag = make_tag(model, g)
        tagged = {w: tag(w) for c in cells for group in c for w in group}
        timings[name] = perf_counter_ns() - tick
        size = len(tagged[""])
        row = Counter()
        for cell in cells:
            if len(cell) == 1 and len(cell[0]) == 1:
                continue
            for beyond in (False, True):
                # Subtract the shorter subset from the total to get pairs
                # with at least one newly allowed word.
                agg = Counter()
                stable = joint = 0
                for group in cell:
                    counts = Counter(tagged[w] for w in group if not beyond or len(w) <= g+1)
                    agg.update(counts)
                    stable += pairs(counts.total())
                    joint += sum(map(pairs, counts.values()))
                s = pairs(agg.total())
                accepted = sum(map(pairs, agg.values()))
                for key, value in (("pairs", s), ("different", s-stable),
                                   ("merges", accepted-joint), ("splits", stable-joint)):
                    if not beyond:
                        row[key] += value
                    row["new_"+key] += (-value if beyond else value)
        for key in ("pairs", "different", "new_pairs", "new_different"):
            if key in volumes:
                assert row[key] == volumes[key]
            volumes[key] = row.pop(key)
        results[name] = dict(bits=size, attained=len(set(tagged.values())),
                             letter_steps=tag_cost(model)*info["moves"], **row)
    # The reference labels are the direct method. Zero errors by construction.
    return dict(**volumes, results=results), timings
