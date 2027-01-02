"""Check every label and guess, plus the selector's time boundary."""
import json
from pathlib import Path
import runpy
import unittest

root = Path(__file__).resolve().parent
pilot = runpy.run_path(str(root/'D07/run.py'))


class Tests(unittest.TestCase):
    def test_checked_guess(self):
        for y in range(8):
            for guess in [None, *range(8)]:
                agent = pilot['Learner']('cache')
                if guess is not None:
                    agent.cache[0] = guess
                result = pilot['trial'](agent, 0, y)
                self.assertEqual(len(result[1]), 3 if guess is None else 1 if guess == y else 4)
                self.assertEqual(agent.cache[0], y)

    def test_selection_uses_prior_costs(self):
        names = ['update', 'cache', 'bits']
        lines = [line for d in ('D08', 'D09') for line in (root/d/'raw.jsonl').read_text().splitlines()]
        self.assertEqual(len(lines), 64)
        for line in lines:
            trace = json.loads(line)['trace']
            self.assertEqual(len(trace), 32)
            for i, row in enumerate(trace):
                history = trace[max(0, i-8):i]
                costs = [sum(t[j] for t in history) for j in (5, 6, 7)]
                self.assertEqual(row[2], names[costs.index(min(costs))])
                self.assertEqual(row[3], 'cache' if i >= 8 else 'update')
                self.assertEqual(row[7], 3)


if __name__ == '__main__':
    unittest.main()
