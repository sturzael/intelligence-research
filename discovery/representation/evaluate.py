"""R02 evaluator. Read the frozen tables and print all 15 records."""
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path

from lab.learn import CONTROLS, machine_tag, affine_tag
from lab.observations import groups, play

ROOT = Path(__file__).resolve().parent / "experiments"


def models():
    tags = dict(CONTROLS)
    machine = json.loads((ROOT / "R01/fit.jsonl").read_text().splitlines()[1])["machine"]
    affine = json.loads((ROOT / "R02/fit.jsonl").read_text())["winner"]
    if machine is not None:
        tags["machine"] = lambda w: machine_tag(machine, w)
    if affine is not None:
        tags["affine"] = lambda w: affine_tag(affine, w)
    return tags


def grid():
    for n in range(5, 10):
        yield "size", 2, 3, n
    for d in range(4, 9):
        yield "length", 2, d, d + 1
    for g in range(3, 8):
        yield "gap", g, g + 1, 2 * g


def score(regime, gap, d, n, tags):
    horizon = max(n + 1, 2*d + gap)
    results = {k: dict(merges=0, splits=0, new_merges=0, new_splits=0)
               for k in tags}
    total = new = distinct = words = needed = 0
    for cell in groups(gap, d, n):
        words += len(cell)
        labels = defaultdict(lambda: len(labels))
        rows = []
        for word in cell:
            signature = tuple(play(word, m, gap) for m in range(n+1, horizon+1))
            rows.append((word, labels[signature], tuple(f(word) for f in tags.values())))
        needed = max(needed, len(labels))
        for (a, i, left), (b, j, right) in combinations(rows, 2):
            unseen = max(len(a), len(b)) > 3
            new += unseen
            total += 1
            distinct += i != j
            for k, x, y in zip(tags, left, right, strict=True):
                if (x == y) != (i == j):
                    e = "merges" if i != j else "splits"
                    record = results[k]
                    record[e] += 1
                    record["new_" + e] += unseen
                    record.setdefault(e + "_example", [a, b])
    return dict(regime=regime, gap=gap, d=d, n=n, through=horizon, words=words,
                pairs=total, new_pairs=new, different=distinct, needed=needed, errors=results)


if __name__ == "__main__":
    fixed = models()
    for task in grid():
        print(json.dumps(score(*task, fixed), sort_keys=True), flush=True)
