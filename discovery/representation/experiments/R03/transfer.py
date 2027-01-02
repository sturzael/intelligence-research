"""Score every frozen minimum-cost representative without enumerating duplicate pairs."""
from collections import Counter
from itertools import combinations_with_replacement
import json
from pathlib import Path

from data import tasks, volume
from synthesis import read


def formulas():
    with Path(__file__).with_name("fit.jsonl").open() as f:
        rows = list(map(json.loads, f))
    return next(row["winners"] for row in rows[1:] if row["features"] == "abg")


def histograms(g):
    """Multiplicities of comparisons grouped by the two inputs, label and length flag."""
    counts = Counter()
    witnesses = {}
    for cell in tasks(g):
        buckets = Counter()
        first = {}
        for w, row, label in cell:
            key = (row, label, len(w) > 6)
            buckets[key] += 1
            first.setdefault(key, w)
        for x, y in combinations_with_replacement(buckets, 2):
            count = (buckets[x]*(buckets[x]-1)//2 if x == y else buckets[x]*buckets[y])
            if count:
                key = (*sorted((x[0], y[0])), x[1] == y[1], x[2] or y[2])
                counts[key] += count
                # Equal rows inside a single bucket cannot generate an error.
                if x != y:
                    witnesses.setdefault(key, [first[x], first[y]])
    return counts, witnesses


def score(tags, counts, examples):
    result = dict(merges=0, splits=0, longer_merges=0, longer_splits=0)
    for key, weight in counts.items():
        x, y, same, longer = key
        if (tags[x] == tags[y]) != same:
            kind = "splits" if same else "merges"
            result[kind] += weight
            result["longer_" + kind] += longer * weight
            result.setdefault(kind + "_example", examples[key])
    return result


def evaluate(g, fits):
    counts, examples = histograms(g)
    inputs = {r for key in counts for r in key[:2]}
    cases = {"r02": lambda a, b, g: (b < 0, a > 0, a < 0),
             "integers": lambda a, b, g: (a, b),
             "sign": lambda a, b, g: a < 0,
             "drift": lambda a, b, g: a}
    controls = {k: score({r: f(*r) for r in inputs}, counts, examples)
                for k, f in cases.items()}
    candidates = [score({r: read(pair, r) for r in inputs}, counts, examples)
                  for pair in fits]
    def total(same=None, long_only=False):
        return sum(weight for (_, _, stable, long), weight in counts.items()
                   if (same is None or stable == same) and (long or not long_only))
    return {**volume(g), "pairs": total(), "stable": total(True),
            "longer_pairs": total(long_only=True), "longer_stable": total(True, True),
            "controls": controls, "candidates": candidates}


def run():
    fits = formulas()
    for g in range(6, 11):
        yield evaluate(g, fits)


if __name__ == "__main__":
    for record in run():
        print(json.dumps(record, sort_keys=True), flush=True)
