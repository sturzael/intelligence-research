"""Reproduce R03 and cross-check its labels using the older analytic theorem."""
from collections import Counter, defaultdict
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import unittest

from synthesis import read

HERE = Path(__file__).resolve().parent
FIT = [json.loads(s) for s in (HERE/"fit.jsonl").read_text().splitlines()]
RAW = [json.loads(s) for s in (HERE/"raw.jsonl").read_text().splitlines()]
PAIRS = FIT[1]["winners"]


def independent(word, g):
    # Execute exchanges on a stationary circle with a moving cursor.
    x = 0
    sites = []
    cells = list(range(2*g))
    for op in word:
        if op == "X":
            sites.append(x)
            j, k = x % (2*g), (x+g) % (2*g)
            cells[j], cells[k] = cells[k], cells[j]
        else:
            x += 1 if op == "L" else -1
    order = bytes(cells[x % (2*g):] + cells[:x % (2*g)])
    # Fold the second register backwards by the parity of later swaps.
    sign, y = 1, 0
    for op in reversed(word):
        if op == "X":
            sign = -sign
        else:
            y += sign if op == "R" else -sign
    # Opposite.exact_tag, used here only after freezing and scoring.
    flag = any(2*i-x == g or (x == g and i != 0) for i in sites)
    return order, (x, y, g), (x < 0, flag)


def tally(g, max_length):
    # Partition by output permutation. Within each cell count via class
    # sizes and intersections, independently of the pair histogram code.
    groups = defaultdict(Counter)
    for length in range(max_length+1):
        for word in product("LRX", repeat=length):
            out, feature, truth = independent(word, g)
            groups[out][feature, truth] += 1
    labels = ("r02", "drift", "sign", "integers")
    tags = {}
    for group in groups.values():
        for feature, _ in group:
            if feature not in tags:
                a, b, gap = feature
                tags[feature] = [(b < 0, a > 0, a < 0), a, a < 0, (a, b)] + [
                    read(pair, feature) for pair in PAIRS]
                if tags[feature][4] != (a < 0, a == b or (a < gap and b < gap)):
                    raise AssertionError("Primary readout differs from Readout.lean")
    names = list(labels) + list(range(len(PAIRS)))
    counts = {name: [0, 0] for name in names}
    pairs = stable = 0

    def choose(values):
        return sum(v*(v-1)//2 for v in values)

    for group in groups.values():
        if len(group) == 1:
            pairs += choose(group.values())
            stable += choose(group.values())
            continue
        positives = Counter()
        for (_, truth), v in group.items():
            positives[truth] += v
        pairs += choose([sum(group.values())])
        same = choose(positives.values())
        stable += same
        for idx, name in enumerate(names):
            accepted = Counter()
            joint = Counter()
            for (feature, truth), v in group.items():
                tag = tags[feature][idx]
                accepted[tag] += v
                joint[tag, truth] += v
            right = choose(joint.values())
            counts[name][0] += choose(accepted.values())-right
            counts[name][1] += same-right
    return pairs, stable, counts


class Replay(unittest.TestCase):
    def test_bytes(self):
        for name, result in [("train", "fit"), ("transfer", "raw")]:
            output = subprocess.check_output([sys.executable, "-B", HERE/(name+".py")])
            self.assertEqual(output, (HERE/(result+".jsonl")).read_bytes())

    def test_conflict(self):
        small = [independent(w, 4) for w in ("LLXRR", "RRXLL")]
        big = [independent(w, 5) for w in ("XLLXRR", "LLXRRX")]
        for group in [small, big]:
            self.assertEqual(group[0][0], group[1][0])
            self.assertEqual([r[1][:2] for r in group], [(0, 4), (0, -4)])
        self.assertNotEqual(small[0][2], small[1][2])
        self.assertEqual(big[0][2], big[1][2])

    def test_all_representatives(self):
        self.assertEqual(len(PAIRS), 62)
        self.assertEqual([r["g"] for r in RAW], list(range(6, 11)))
        for row in FIT[0]["training"] + RAW:
            total, stable, counts = tally(row["g"], row["g"]+1)
            self.assertEqual((total, stable), (row["pairs"], row["stable"]))
            if "candidates" not in row:
                self.assertTrue(all(counts[i] == [0, 0] for i in range(len(PAIRS))))
                continue
            self.assertEqual(len(row["candidates"]), len(PAIRS))
            short, stable_short, earlier = tally(row["g"], 6)
            self.assertEqual((total-short, stable-stable_short),
                             (row["longer_pairs"], row["longer_stable"]))
            for name, pair in counts.items():
                result = row["candidates"][name] if isinstance(name, int) else row["controls"][name]
                self.assertEqual(pair, [result["merges"], result["splits"]], (row["g"], name))
                self.assertEqual([curr-old for curr, old in zip(pair, earlier[name], strict=True)],
                                 [result["longer_merges"], result["longer_splits"]])


if __name__ == "__main__":
    unittest.main(verbosity=2)
