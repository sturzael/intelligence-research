"""Fit only on the three registered starting tasks. Write records to stdout."""
from itertools import combinations
import json

from data import tasks, volume
from synthesis import synthesize


def observations():
    rows = set()
    constraints = {}
    volumes = []
    for g in (3, 4, 5):
        pairs = stable = 0
        for cell in tasks(g):
            rows.update(r for _, r, _ in cell)
            for (x, u, a), (y, v, b) in combinations(cell, 2):
                pairs += 1
                stable += a == b
                key = (*sorted((u, v)), a == b)
                constraints.setdefault(key, dict(g=g, words=[x, y], readings=[u, v]))
        volumes.append({**volume(g), "pairs": pairs, "stable": stable})
    return rows, constraints, volumes


def fit(features, data, constraints):
    def project(row):
        return tuple(val for name, val in zip("abg", row, strict=True) if name in features)

    rows = sorted(set(map(project, data)))
    idx = {row: i for i, row in enumerate(rows)}
    yes, no = {}, {}
    for (x, y, same), source in constraints.items():
        key = tuple(sorted((idx[project(x)], idx[project(y)])))
        (yes if same else no).setdefault(key, source)
    result = dict(features=features, distinct_rows=len(rows),
                  equal_pairs=len(yes), unequal_pairs=len(no))
    conflicts = [p for p in no if p in yes or p[0] == p[1]]
    if conflicts:
        p = min(conflicts)
        return dict(**result, conflicts=len(conflicts), split=no[p],
                    keep=yes.get(p, "reflexivity"), winners=[])
    result.update(synthesize(features, rows, sorted(yes), sorted(no)))
    return result


def run():
    rows, constraints, volumes = observations()
    yield {"training": volumes}
    for arm in ("abg", "ab", "ag"):
        yield fit(arm, rows, constraints)


if __name__ == "__main__":
    for record in run():
        print(json.dumps(record, sort_keys=True))
