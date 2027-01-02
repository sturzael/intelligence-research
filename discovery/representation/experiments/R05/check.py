"""R05 replay and independent checks. No imports from the simulator or selector."""
from collections import Counter, defaultdict
from itertools import combinations, product
import json
from pathlib import Path
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from online import tag, compare
from local_gate import line_key

PLAIN = str.maketrans("012", "LRX")


def records(name):
    return list(map(json.loads, (HERE/name).read_text().splitlines()))


def reference(word, n, g):
    ring = list(range(n))
    a = 0
    for c in word:
        if c == "2":
            i, j = a % n, (a+g) % n
            ring[i], ring[j] = ring[j], ring[i]
        else:
            a += 1 if c == "0" else -1
    return bytes(ring[a % n:] + ring[:a % n])


def features(word, g):
    # Read from the other end. Each later X reverses a turn in the old b.
    a = b = 0
    sign = 1
    suffixes = []
    for c in reversed(word):
        if c == "2":
            suffixes.append(a)
            sign *= -1
        else:
            x = 1 if c == "0" else -1
            a += x
            b += sign*x
    old = (a < 0, a == b or max(a, b) < g)
    repaired = ((a >= 2, a >= -1, sum(a > 2*s for s in suffixes) % 2 == 1))
    return (a, b), old, repaired


def ordered(pair):
    x, y = sorted(pair, key=lambda w: (len(w), w))
    return (len(y), len(x)+len(y), x, y)


def independent(g, d):
    stop = 2*d+g
    by_order = defaultdict(dict)
    total = Counter()
    attained = [set(), set()]
    stream_codes = set()
    # Cross-check the later theorem across ALL words, even when starting
    # orders differ. A bijection of partitions checks both error directions.
    maps = [({}, {}) for _ in range(3)]
    for length in range(d+1):
        for tokens in product("012", repeat=length):
            w = "".join(tokens)
            total["moves"] += length
            total["words"] += 1
            order = reference(w, 2*g, g)
            trace = tuple(reference(w, n, g) for n in range(2*g+1, stop+1))
            keys = (line_key(g, w.translate(PLAIN)), trace[1:3], trace[-1])
            for kind, (key, (fwd, rev)) in enumerate(zip(keys, maps, strict=True)):
                if fwd.setdefault(key, trace) != trace or rev.setdefault(trace, key) != key:
                    raise AssertionError(("local gate", kind, g, d, w))
            ab, old, repair = features(w, g)
            attained[0].add(old)
            attained[1].add(repair)
            by_order[order][w] = (trace, old, repair, ab)
    del maps
    total["initial"] = len(by_order)
    total["future_simulations"] = total["words"]*(stop-2*g)
    total["future_moves"] = total["moves"]*(stop-2*g)
    truth = defaultdict(set)
    links = defaultdict(set)
    examples = {"merge": None, "split": None}
    max_clique = 0
    for order, cell in by_order.items():
        head = {}
        types = {}
        nt = Counter()
        no = Counter()
        joint = Counter()
        fwd, rev = {}, {}
        code_to_label, label_to_code = {}, {}
        first = next(iter(cell))
        first_trace = cell[first][0]
        for idx, (w, (label, old, repair, ab)) in enumerate(cell.items()):
            if (fwd.setdefault(repair, label) != label or rev.setdefault(label, repair) != repair):
                raise AssertionError(("repair disagrees", g, w))
            # Post hoc proof implementation, verified against the same frozen grid.
            code = tag(g, iter(w.translate(PLAIN)))
            stream_codes.add(code)
            if (code_to_label.setdefault(code, label) != label or
                    label_to_code.setdefault(label, code) != code):
                raise AssertionError(("one-pass tag", g, w))
            comparison = compare(g, iter(first.translate(PLAIN)), iter(w.translate(PLAIN)))
            if comparison["agree_on_every_larger_ring"] is not (first_trace == label):
                raise AssertionError(("one-pass comparison", g, first, w))
            # Each pair enters only with its second word in shortlex order.
            counts = (idx, idx-nt[label], no[old]-joint[label, old], nt[label]-joint[label, old])
            for k, z in zip(("pairs", "different", "merges", "splits"), counts, strict=True):
                total[k] += z
                if len(w) > g+1:
                    total["new_"+k] += z
            nt[label] += 1
            no[old] += 1
            joint[label, old] += 1
            other = head.setdefault(label, ab)
            links[ab].add(other)
            links[other].add(ab)
            truth[ab].add((order, label))
            types.setdefault((label, old), w)
        max_clique = max(max_clique, len(nt))
        for (x, a), (y, b) in combinations(types, 2):
            if (x == y) == (a == b):
                continue
            kind = "merge" if a == b else "split"
            candidate = ordered([types[x, a], types[y, b]])
            if examples[kind] is None or candidate < examples[kind]:
                examples[kind] = candidate
    conflict = False
    left = set(links)
    while left:
        stack = [left.pop()]
        chosen = {}
        while stack:
            v = stack.pop()
            for order, label in truth[v]:
                if chosen.setdefault(order, label) != label:
                    conflict = True
            stack.extend(links[v] & left)
            left.difference_update(links[v])
    if d == g+2 and stream_codes != set(range(max_clique)):
        raise AssertionError(("wrong output range", g, stream_codes, max_clique))
    return total, examples, max_clique, conflict, list(map(len, attained))


class Check(unittest.TestCase):
    def test_replay(self):
        for script, name in (("fit.py", "fit.jsonl"), ("transfer.py", "raw.jsonl")):
            actual = subprocess.check_output([sys.executable, "-B", HERE/script], stderr=subprocess.PIPE)
            self.assertEqual(actual, (HERE/name).read_bytes())

    def test_online_domain(self):
        with self.assertRaises(ValueError):
            tag(2, "")
        with self.assertRaises(ValueError):
            tag(3, "LLLRRR")
        with self.assertRaises(ValueError):
            tag(4, "LX?")
        self.assertIsNone(compare(4, "L", "R")["agree_on_every_larger_ring"])
        self.assertIs(compare(4, "XLLXLL", "LLXLLX")["agree_on_every_larger_ring"], False)
        self.assertIs(compare(4, "LXLX", "LLXRXL")["agree_on_every_larger_ring"], True)
        words = ["".join(t) for n in range(6) for t in product("012", repeat=n)]
        outputs = {w: reference(w, 6, 3) for w in words}
        for u, v in combinations(words, 2):
            self.assertEqual(compare(3, u.translate(PLAIN), v.translate(PLAIN))["same_at_start"],
                             outputs[u] == outputs[v])

    def test_selection(self):
        frozen = records("fit.jsonl")
        self.assertEqual([r["extra"] for r in frozen], [1, 2])
        inherited = next(r["winner"] for r in records("../R04/fit.jsonl")
                         if r.get("mode") == "guided" and r["name"] == "012")
        self.assertEqual(frozen[0]["r04"]["winner"], inherited)
        self.assertEqual(inherited["updates"], [[[1,1],[1,-1],[1,0]], [[1,1],[1,-1],[-1,0]]])
        self.assertEqual(inherited["bits"], [["<","a","0"],
            ["or", ["=","a","b"], ["and", ["<","a","g"], ["<","b","g"]]]])
        self.assertEqual(frozen[1]["r04"]["immediate_conflicts"], 62128)
        self.assertIsNone(frozen[1]["r04"]["winner"])
        for arm in ("repair", "cold"):
            self.assertEqual(frozen[0][arm]["program"], [[0,0], [0,1]])
            self.assertEqual(frozen[1][arm]["program"],
                             [[1,0,0,2,">="], [1,0,0,-1,">="], [2,"2",2,-1,0,1]])
            for row in frozen:
                self.assertLessEqual(row[arm].get("work", {}).get("visits", 0), 2_000_000)

    def test_grid(self):
        rows = [task for row in records("fit.jsonl") for task in row["tasks"]]
        rows += records("raw.jsonl")
        self.assertCountEqual([(r["g"], r["d"]-r["g"]) for r in rows],
                              list(product(range(3, 9), (1, 2))))
        for row in rows:
            g, d = row["g"], row["d"]
            with self.subTest(g=g, d=d):
                total, examples, clique, clash, used = independent(g, d)
                for k in ("words","moves","initial","future_simulations","future_moves",
                          "pairs","different","new_pairs","new_different"):
                    self.assertEqual(row[k], total[k], k)
                self.assertEqual(row["through"], 2*d+g)
                for name, tag in row["results"].items():
                    if name == "r04" and d == g+2:
                        self.assertIsNone(tag)
                        continue
                    alt = d == g+2 and name in ("cold","repair")
                    self.assertEqual(tag["bits"], 3 if alt else 2)
                    self.assertEqual(tag["attained"], used[alt])
                    self.assertEqual(tag["letter_steps"], total["moves"]*(2 if alt or name=="r04" else 1))
                    for k in ("merges","splits","new_merges","new_splits"):
                        self.assertEqual(tag[k], 0 if alt else total[k])
                diag = row["diagnosis"]
                self.assertEqual(len(diag["clique"]), clique)
                self.assertTrue(all(len(w) <= d for w in diag["clique"]))
                def before(w):
                    return reference(w, 2*g, g)
                def after(w):
                    return tuple(reference(w, n, g) for n in range(2*g+1, 2*d+g+1))
                self.assertEqual(len(set(map(before, diag["clique"]))), 1)
                self.assertEqual(len(set(map(after, diag["clique"]))), clique)
                for kind, best in examples.items():
                    self.assertEqual(diag[kind], list(best[2:]) if best else None)
                if diag["merge"]:
                    x, y = diag["merge"]
                    self.assertEqual(diag["first_difference"], next(
                        i for i, (a,b) in enumerate(zip(after(x),after(y)), 2*g+1) if a != b))
                self.assertEqual(bool(diag["conflict"]), clash)
                if clash:
                    x, y = diag["conflict"]["separate"]
                    self.assertTrue(max(len(x),len(y)) <= d)
                    self.assertEqual(before(x), before(y))
                    self.assertNotEqual(after(x), after(y))
                    v = features(x,g)[0]
                    for a,b in diag["conflict"]["join"]:
                        self.assertEqual(v, features(a,g)[0])
                        self.assertEqual((before(a),after(a)), (before(b),after(b)))
                        v = features(b,g)[0]
                    self.assertEqual(v, features(y,g)[0])


if __name__ == "__main__":
    unittest.main(verbosity=2)
