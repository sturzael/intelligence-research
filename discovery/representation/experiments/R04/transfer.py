"""One score per distinct decoded model. Count all within-cell pairs exactly."""
from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
from time import perf_counter_ns

from samples import cells, volume

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"R03"))
from synthesis import read


def models():
    # Decode only after selection. Coalesce identical update and readout programs.
    by_model = defaultdict(list)
    for record in map(json.loads, (HERE/"fit.jsonl").read_text().splitlines()):
        if winner := record.get("winner"):
            name = record["name"]
            updates = [[rule[int(d)] for d in name] for rule in winner["updates"]]
            key = json.dumps([updates, winner["bits"]])
            by_model[key].append(record["mode"] + "-" + name)
    for key, runs in by_model.items():
        updates, bits = json.loads(key)
        yield dict(runs=runs, updates=updates, bits=bits)


def make_tag(model, g):
    steps = dict(zip("LRX", zip(*model["updates"], strict=True), strict=True))
    lookup = {}

    def tag(w):
        a = b = 0
        for token in w:
            (m, c), (n, d) = steps[token]
            a, b = m*a+c, n*b+d
        if (a, b) not in lookup:
            lookup[a, b] = read(model["bits"], (a, b, g))
        return lookup[a, b]
    return tag


def pairs(counts):
    return sum(n*(n-1)//2 for n in counts.values())


def score(g):
    fitted = list(models())
    tags = [make_tag(m, g) for m in fitted]
    sizes = Counter()
    errors = [Counter() for _ in fitted]
    for cell in cells(g):
        if len(cell) < 2:
            continue
        # Count everything once, then subtract pairs with both lengths <= 6.
        tagged = [(len(w), label, tuple(tag(w) for tag in tags)) for w, label in cell]
        short = [item for item in tagged if item[0] <= 6]
        for subset, sign in ((tagged, 1), (short, -1)):
            if len(subset) < 2:
                continue
            total = len(subset)*(len(subset)-1)//2
            stable = pairs(Counter(y for _, y, _ in subset))
            for key, count in (("pairs", total), ("different", total-stable)):
                if sign > 0:
                    sizes[key] += count
                sizes["new_"+key] += sign*count
            for i, error in enumerate(errors):
                accepted = pairs(Counter(t[i] for _, _, t in subset))
                joint = pairs(Counter((y, t[i]) for _, y, t in subset))
                for key, count in (("merges", accepted-joint), ("splits", stable-joint)):
                    if sign > 0:
                        error[key] += count
                    error["new_"+key] += sign*count
    return dict(**volume(g), **sizes, results=[
        dict(**m, **e) for m, e in zip(fitted, errors, strict=True)])


if __name__ == "__main__":
    import resource
    for gap in range(6, 12):
        start = perf_counter_ns()
        result = score(gap)
        clock = dict(g=gap, wall_ns=perf_counter_ns()-start,
                     peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
        print(json.dumps(result, sort_keys=True), flush=True)
        print(json.dumps(clock, sort_keys=True), file=sys.stderr, flush=True)
