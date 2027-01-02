"""Read-only replay, independent observations and Lean kernel checks."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from collections import Counter
import unittest

from evaluate import grid, models
from local_gate import line_key
from lab.observations import words, play

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FITS = [HERE / "experiments" / name / "fit.jsonl" for name in ("R01", "R02")]
GRID = HERE / "experiments/R02/raw.jsonl"


def reference(word, n, gap):
    # Swap physical labels at the cursor. No list rotations.
    ring = list(range(n))
    cursor = 0
    for token in word:
        if token == "X":
            i, j = cursor % n, (cursor + gap) % n
            ring[j], ring[i] = ring[i], ring[j]
        else:
            cursor += 1 if token == "L" else -1
    return bytes(ring[(cursor + i) % n] for i in range(n))


def independent_tags(word):
    # Mirror the Lean formulas without reading fit.jsonl.
    state = a = b = 0
    for token in word:
        if token == "L":
            a += 1
            b -= 1
            state = (1, 2, 0, 4, 3, 6, 5)[state]
        elif token == "R":
            a -= 1
            b += 1
            state = (2, 0, 1, 4, 3, 6, 5)[state]
        else:
            b = -b
            state = (0, 3, 5, 1, 4, 2, 6)[state]
    return {"machine": state, "affine": (b < 0, a > 0, a < 0)}


class Recheck(unittest.TestCase):
    def test_frozen_files(self):
        for script, files in (("fit.py", FITS), ("evaluate.py", [GRID])):
            actual = subprocess.check_output([sys.executable, "-B", str(HERE / script)])
            self.assertEqual(actual, b"".join(f.read_bytes() for f in files))

    def test_r03(self):
        subprocess.run([sys.executable, "-B", HERE / "experiments/R03/check.py"], check=True)

    def test_r04(self):
        subprocess.run([sys.executable, "-B", HERE / "experiments/R04/check.py"], check=True)

    def test_r05(self):
        subprocess.run([sys.executable, "-B", HERE / "experiments/R05/check.py"], check=True)

    def test_local_gate(self):
        cycle = ((0, 1), (0, 4))
        self.assertEqual(line_key(4, "X", cycle), (0, {(0, 1), (1, 4), (4, 0)}))
        self.assertEqual(line_key(4, "XXX", cycle), line_key(4, "", cycle))
        self.assertEqual(line_key(4, "RXL"), (0, {(-1, 3), (3, -1)}))
        self.assertEqual(line_key(4, "XXX", ()), (0, set()))
        self.assertEqual(line_key(4, "XX"), line_key(4, ""))
        self.assertNotEqual(line_key(4, "LLXLLX"), line_key(4, "XLLXLL"))
        for args in ((0, ""), (1, "LLLL"), (2, "T"), (3, "", ((0,4),)), (3, "", ((-1,0),))):
            with self.assertRaises(ValueError):
                line_key(*args)

    def test_length_boundary(self):
        for g in range(2, 7):
            trip = "L"*(g+1) + "X" + "R"*(g+1)
            p, q = "X" + trip, trip + "X"
            with self.assertRaises(ValueError):
                line_key(g, p)
            for n in range(2*g, 3*g+5):
                self.assertEqual(reference(p, n, g) == reference(q, n, g), n != 2*g+1)

    def test_witnesses(self):
        group = ("LLX", "LXR", "RRX", "RXL", "XLL", "XRR")
        for word in group:
            self.assertEqual(reference(word, 4, 2), bytes([0, 3, 2, 1]))
        self.assertEqual(len({reference(w, 5, 2) for w in group}), 6)
        for tag in ("machine", "affine"):
            self.assertEqual(len({independent_tags(w)[tag] for w in group}), 6)
        for gap in (1, 2):
            for word in words(3):
                for n in (4, 5):
                    self.assertEqual(play(word, n, gap), reference(word, n, gap))

    def test_frozen_formulas(self):
        fitted = models()
        for word in words(8):
            for key, value in independent_tags(word).items():
                self.assertEqual(fitted[key](word), value)

    def test_records(self):
        # Independent accounting via sizes of intersections of partitions.
        rows = [json.loads(line) for line in GRID.read_text().splitlines()]
        self.assertEqual(len(rows), 15)
        for row, case in zip(rows, grid(), strict=True):
            kind, gap, d, n = case
            self.assertEqual((row["regime"], row["gap"], row["d"], row["n"]), case)
            stop = max(n + 1, 2*d + gap)
            self.assertEqual(row["through"], stop)
            data = {}
            for word in words(d):
                obs = tuple(reference(word, m, gap) for m in range(n, stop + 1))
                data[word] = (obs[0], obs[1:])
            self.assertEqual(len(data), row["words"])
            for name, tag in models().items():
                errors = row["errors"][name]
                stats = []
                for maxlen in (d, 3):
                    cells, future, seen, joint = (Counter() for _ in range(4))
                    for word, (out, label) in data.items():
                        if len(word) <= maxlen:
                            val = tag(word)
                            cells[out] += 1
                            future[out, label] += 1
                            seen[out, val] += 1
                            joint[out, label, val] += 1
                    totals = [sum(c*(c-1)//2 for c in counts.values())
                              for counts in (cells, future, seen, joint)]
                    all_pairs, stable, accept, correct = totals
                    stats.append((all_pairs, accept-correct, stable-correct))
                    if maxlen == d:
                        self.assertEqual(all_pairs-stable, row["different"])
                        self.assertEqual(max(Counter(o for o, _ in future).values()), row["needed"])
                for idx, key in enumerate(("pairs", "merges", "splits")):
                    record = row if idx == 0 else errors
                    self.assertEqual(stats[0][idx], record[key])
                    self.assertEqual(stats[0][idx]-stats[1][idx], record["new_" + key])
                    if idx and record[key]:
                        a, b = errors[key + "_example"]
                        self.assertNotEqual(a, b)
                        self.assertEqual(data[a][0], data[b][0])
                        self.assertEqual(data[a][1] == data[b][1], key == "splits")
                        self.assertEqual(tag(a) == tag(b), key == "merges")


def proofs():
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "version 4.24.0," not in version:
        raise SystemExit("Run with Lean 4.24.0")
    with tempfile.TemporaryDirectory() as build:
        env = dict(os.environ, LEAN_PATH=build)
        for path in [Path("discovery/Cutoff.lean")] + [
            Path("discovery/representation/proofs") / (name + ".lean")
            for name in ("Horizon", "Six", "Opposite", "Readout", "Context", "Anonymity",
                         "Residues", "Edge", "Repair", "Small", "Large", "AffineLimit",
                         "Online", "MemoryLimit", "LocalGate", "Boundary")
        ]:
            target = Path(build) / path.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lean", "-t0", "-DwarningAsError=true", "-o", target, path],
                           env=env, cwd=ROOT, check=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for verification")
    if sys.argv[1:2] == ["--python"]:
        sys.argv.pop(1)
    else:
        proofs()
    unittest.main(verbosity=2)
