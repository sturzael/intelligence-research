"""Read-only R04 replay, independent cursor semantics and transcription checks."""
from collections import Counter
from itertools import combinations, permutations, product
import json
from pathlib import Path
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
NAMES = tuple(map("".join, permutations("012")))


def rows(file):
    return list(map(json.loads, (HERE/file).read_text().splitlines()))


def cursor(w, g, n):
    ring = list(range(n))
    a, sites = 0, []
    for op in w:
        if op == 'X':
            sites.append(a)
            i, j = a % n, (a+g) % n
            ring[i], ring[j] = ring[j], ring[i]
        else:
            a += 1 if op == 'L' else -1
    return bytes(ring[a % n:] + ring[:a % n]), a, sites


def words(g):
    for length in range(g+2):
        yield from map("".join, product("LRX", repeat=length))


def check_counts(g):
    # Compute the second counter backwards. Each later exchange reverses
    # a turn's sign. The 1-x variant adds one exactly at odd parity.
    # Compare partitions in BOTH directions as each new word arrives.
    total, stable, nwords, nmoves = 0, 0, 0, 0
    cells = {}
    for w in words(g):
        order, a, sites = cursor(w, g, 2*g)
        flip, b = 1, 0
        for op in reversed(w):
            if op == 'X':
                flip *= -1
            else:
                b += flip if op == 'L' else -flip
        # Opposite.exact_tag
        truth = (a < 0, any(2*i-a == g or (a == g and i != 0) for i in sites))
        tags = []
        for x, y in ((a, b), (a, -b), (-a, -b)):
            tags.append((x < 0, x == y or (x < g and y < g)))
        x, y = -a, -b+len(sites)%2
        tags.append((x < 0, y < 0 or (x < g and y < g)))
        # Same numeric tag in different starting cells has no implications.
        if order not in cells:
            cells[order] = [0, {}, {}, {}]
        bucket = cells[order]
        _, counts, forward, inverse = bucket
        for i, tag in enumerate(tags):
            if (forward.setdefault((i, tag), truth) != truth or
                    inverse.setdefault((i, truth), tag) != tag):
                raise AssertionError((g, w, i, truth, tag))
        total += bucket[0]
        stable += counts.get(truth, 0)
        bucket[0] += 1
        counts[truth] = counts.get(truth, 0)+1
        nwords += 1
        nmoves += len(w)
        if len(w) == 6:
            old_total, old_stable = total, stable
    return dict(words=nwords, simulations=nwords*(g+3), primitive_moves=nmoves*(g+3),
                pairs=total, different=total-stable, new_pairs=total-old_total,
                new_different=total-stable-old_total+old_stable)


def expected(mode, name):
    # Literal correspondence to Anonymity.decoded and Readout.tag.
    reverse = mode != 'fixed' and name[0] > name[1]
    alt = (mode, name) == ('random', '210')
    a = -1 if reverse else 1
    b = -1 if mode == 'fixed' else a
    updates = [[[1, a], [1, -a], [1, 0]], [[1, b], [1, -b], [-1, int(alt)]]]
    atom = ['<', 'b', '0'] if alt else ['=', 'a', 'b']
    bits = [['<', 'a', '0'], ['or', atom, ['and', ['<', 'a', 'g'], ['<', 'b', 'g']]]]
    return dict(updates=updates, bits=bits)


class Verify(unittest.TestCase):
    def test_replay(self):
        for script, data in [('train.py', 'fit.jsonl'), ('transfer.py', 'raw.jsonl')]:
            out = subprocess.check_output([sys.executable, '-B', HERE/script],
                                          stderr=subprocess.PIPE)
            self.assertEqual(out, (HERE/data).read_bytes())

    def test_samples(self):
        from samples import sample, rename
        for g in range(2, 6):
            observations = sample(g)
            cells = {}
            labels = {}
            for w in words(g):
                order, _, _ = cursor(w, g, 2*g)
                cells.setdefault(order, []).append(w)
                labels[w] = tuple(cursor(w, g, n)[0] for n in range(2*g+1, 3*g+3))
            pairs = [(x, y, labels[x] == labels[y])
                     for c in cells.values() for x, y in combinations(c, 2)]
            for name in NAMES:
                gap, alphabet, renamed = rename(name, observations)
                self.assertEqual(gap, g)
                self.assertEqual(alphabet, sorted(alphabet))
                self.assertEqual(renamed, sorted(renamed))
                def decode(w):
                    return w.translate(str.maketrans(name, "LRX"))
                self.assertEqual(sorted(map(decode, alphabet)), sorted(labels))
                decoded = [(min(decode(x), decode(y)), max(decode(x), decode(y)), same)
                           for x, y, same in renamed]
                self.assertEqual(sorted(decoded), sorted((min(x,y), max(x,y), same)
                                                         for x,y,same in pairs))

    def test_obstructions(self):
        witnesses = [r for r in rows('fit.jsonl') if r.get('mode') == 'exception']
        self.assertEqual([r['name'] for r in witnesses], list(NAMES))
        for r in witnesses:
            group = [w.translate(str.maketrans(r['name'], 'LRX')) for w in r['witness']]
            self.assertEqual(len(group), 6)
            self.assertTrue(all(len(w) <= 3 for w in group))
            self.assertEqual(len({cursor(w, 2, 4)[0] for w in group}), 1)
            self.assertEqual(len({cursor(w, 2, 5)[0] for w in group}), 6)
        x, y = 'XLLL', 'LLLX'
        self.assertEqual(Counter(x), Counter(y))
        self.assertEqual(cursor(x, 3, 6)[0], cursor(y, 3, 6)[0])
        self.assertNotEqual(cursor(x, 3, 7)[0], cursor(y, 3, 7)[0])

    def test_transcription(self):
        winners = {}
        for row in rows('fit.jsonl')[1:]:
            mode, name = row['mode'], row['name']
            if mode == 'exception':
                continue
            self.assertLessEqual(len(row['searches']), 8)
            self.assertLessEqual(row['visited'], row['total_pairs'])
            if mode == 'diagnostic':
                self.assertEqual((row['immediate_conflicts'], row['closure_conflicts'],
                                  row['clique_conflicts'], row['survivors']),
                                 (60892, 1216, 0, 20))
            if mode == 'guided':
                self.assertEqual(row['visited'], 14)
                self.assertEqual([s['ties'] for s in row['searches']], [62])
            if mode == 'random':
                self.assertEqual(row['seed'], 20270102+NAMES.index(name))
            if mode == 'additive':
                self.assertEqual(row['immediate_conflicts'], 105)
            if not row['winner']:
                self.assertTrue(mode in ('diagnostic', 'additive') or
                                (mode, name, len(row['searches'])) == ('random', '012', 8))
                continue
            model = expected(mode, name)
            for abc, rule in zip(row['winner']['updates'], model['updates'], strict=True):
                # name gives the digit assigned to each physical op L,R,X.
                # Encode the mathematical table, the inverse of transfer.py.
                self.assertEqual(abc, [rule[name.index(c)] for c in "012"])
            self.assertEqual(row['winner']['bits'], model['bits'])
            winners[mode+'-'+name] = model
        self.assertEqual(len(winners), 17)
        for row in rows('raw.jsonl'):
            seen = []
            for result in row['results']:
                seen += result['runs']
                for run in result['runs']:
                    self.assertEqual({key: result[key] for key in ('bits', 'updates')}, winners[run])
            self.assertEqual(sorted(seen), sorted(winners))

    def test_anonymous_execution(self):
        # Execute the stored tables on digit strings, without decoding
        # any coefficients. In particular 120 and 201 are not involutions.
        from samples import sample, rename
        sys.path.insert(0, str(HERE.parent/"R03"))
        from synthesis import read
        for g in (3, 4, 5):
            training = sample(g)
            for name in NAMES:
                _, strings, pairs = rename(name, training)
                for r in rows("fit.jsonl"):
                    if r.get("name") != name or not r.get("winner"):
                        continue
                    choices = r["winner"]
                    predictions = {}
                    for word in strings:
                        values = []
                        for rule in choices["updates"]:
                            x = 0
                            for token in word:
                                m, c = rule[int(token)]
                                x = m*x+c
                            values.append(x)
                        predictions[word] = read(choices["bits"], (*values, g))
                    self.assertTrue(all((predictions[x] == predictions[y]) == same
                                        for x, y, same in pairs))

    def test_independent(self):
        grid = rows('raw.jsonl')
        self.assertEqual([r['g'] for r in grid], list(range(6, 12)))
        for row in grid:
            for key, count in check_counts(row['g']).items():
                self.assertEqual(row[key], count)
            for result in row['results']:
                for key in ('merges', 'splits', 'new_merges', 'new_splits'):
                    self.assertEqual(result[key], 0)


if __name__ == '__main__':
    unittest.main(verbosity=2)
