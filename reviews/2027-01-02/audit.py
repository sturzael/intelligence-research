"""Run from the review folder with the path of the pinned E025 directory."""
from pathlib import Path
import hashlib
import os
import sys
import tempfile

root = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(root))
with tempfile.TemporaryDirectory() as build:
    os.environ["E025_BUILD"] = build
    import arms as a


class Counter:
    """Replace solver execution with accounting. No training or exam scores."""
    tests = 0

    def grow(self, families, seeds, x, h, start, stop):
        self.tests += 2 * (stop-start) * len(families)
        return x

    def test(self, families, seeds, x, repeats):
        self.tests += len(families) * repeats
        return a.np.zeros(len(families), dtype=int)

    def lives(self, practice, seeds, h, count, length, population, step):
        self.tests += 2 * len(practice) * population * length * count
        return h


W, _ = a.load()
names = a.families(W, False)
who, home, practice = a.places(names, 16)
learn, exam = set(), set()
for f in names:
    rows = sorted(W[f], key=lambda r: hashlib.sha256(("E025 split " + r[0]).encode()).digest())
    for i, (name, _) in enumerate(rows):
        if name in learn or name in exam:
            raise ValueError("repeated name " + name)
        (learn if i < len(rows)//2 else exam).add(name)
for k, group, other in zip(who, home, practice, strict=True):
    if set(group) & set(other) or any(a.OF[names[i]] == k for i in other):
        raise ValueError("family overlap " + k)
print("Theorems, scored families, lines, practice, exam, overlap")
print(sum(map(len, W.values())), len(names), len(who), len(learn), len(exam), len(learn & exam))
print("Method, solver tests per line, difference from target")
for arm, fn, args in [
    ("Solver 0.05", a.train, (.05, 100)),
    ("Look 1", a.descendants, (1, (.2, .15))),
    ("Look 10", a.descendants, (10, (.2, .15))),
    ("Look 300", a.descendants, (300, (.6, .5))),
    ("Own 16/10", a.own_solving, (16, 10, (.05, 0.))),
    ("Search 10", a.search, (10,)),
    ("Search 1000", a.search, (1000,)),
]:
    counter = Counter()
    fn(counter, practice[:1], *args, seed=25)
    print(arm, counter.tests, counter.tests-a.WORK)
