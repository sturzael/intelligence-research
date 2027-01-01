"""Additional checks. Recompute D14 by direct pair enumeration and label motion."""
import json
import runpy
import unittest
from collections import defaultdict
from itertools import combinations
from pathlib import Path

from check_rule import check

root = Path(__file__).parent


def records(name):
    return [json.loads(s) for s in (root/name/'raw.jsonl').read_text().splitlines()]


def generate(limit, alphabet, prefix=''):
    yield prefix
    for c in alphabet:
        price = 2 if c == 'T' else 1
        if price <= limit:
            yield from generate(limit-price, alphabet, prefix+c)


def indices(word, n):
    # Track a label's index directly, with no cursor or list rotations.
    def follow(i):
        for c in word:
            if c == 'S':
                if i < 2:
                    i = 1-i
            else:
                i = (i + {'L': -1, 'R': 1, 'T': -2}[c]) % n
        return i
    return tuple(map(follow, range(n)))


class Transfer(unittest.TestCase):
    def test_pairs(self):
        for row in records('D14'):
            if 'chosen' in row:
                weights = dict(zip(row['alphabet'], row['chosen'], strict=True))
                continue
            d = row['d']
            groups = defaultdict(list)
            for w in generate(d, row['alphabet']):
                tag = sum(weights[c] for c in w)
                groups[indices(w, d)].append((indices(w, 2*d+2), tag))
            pairs = breaks = errors = 0
            for group in groups.values():
                for (a, i), (b, j) in combinations(group, 2):
                    pairs += 1
                    breaks += a != b
                    errors += (a == b) != (i == j)
            self.assertEqual((pairs, breaks, errors), (row['pairs'], row['breaks'], 0))

    def test_bit_and_witnesses(self):
        for row in records('D15'):
            n, d = row['n'], row['d']
            self.assertEqual(row['sign']['errors'] == 0, n > d)
            self.assertEqual(row['needed'] <= 2, n > d)
            for key in ('plain', 'sign', 'parity'):
                if row[key]['errors']:
                    p, q = row[key]['example']
                    self.assertEqual(indices(p, n), indices(q, n))
                    self.assertNotEqual(indices(p, 2*d+2), indices(q, 2*d+2))

    def test_counterexamples(self):
        for row in records('D13'):
            n, d = row['n'], row['d']
            self.assertEqual(row['plain']['broken'] == 0, n > 2*d)
            self.assertEqual(row['counter']['broken'] == 0, n >= d)
            if n <= 2*d:
                p, q = 'L'*min(n, d), 'R'*max(0, n-d)
                self.assertEqual(indices(p, n), indices(q, n))
                self.assertNotEqual(indices(p, n+1), indices(q, n+1))
            if n < d:
                p, q = 'S' + 'L'*n, 'L'*n + 'S'
                self.assertEqual(indices(p, n), indices(q, n))
                self.assertNotEqual(indices(p, n+1), indices(q, n+1))

    def test_checker(self):
        for a, b in combinations(generate(3, 'LRS'), 2):
            d, witness = check(a, b)
            if witness is not None:
                self.assertNotEqual(indices(a, witness), indices(b, witness))
            else:
                for size in range(d, 10):
                    self.assertEqual(indices(a, size), indices(b, size))
        with self.assertRaises(ValueError):
            check('T', 'LL')

    def test_filter(self):
        pilot = runpy.run_path(str(root/'D16'/'run.py'))
        rules, _ = pilot['table'](7, pilot['learned_weights']())
        edges = [dict(row) for row in pilot['compile_filter'](rules)]
        for w in generate(9, 'LRS'):
            node = 0
            for op in w:
                node = edges[node].get(op)
                if node is None:
                    break
            banned = any(w[i:j] in rules for i in range(len(w))
                         for j in range(i+1, min(len(w), i+6)+1))
            self.assertEqual(node is None, banned)

    def test_coverage(self):
        for row in records('D16'):
            if row['method'] != 'unguarded':
                self.assertEqual((row['missing'], row['longer']), (0, 0))
            if row['method'] == 'bit':
                self.assertEqual(row['rules'], 908)


if __name__ == '__main__':
    unittest.main()
