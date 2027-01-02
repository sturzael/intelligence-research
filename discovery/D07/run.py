"""One fresh set of learners per stream. Only the oracle sees the label."""
from collections import Counter
from itertools import product

LAWS = tuple(product(range(1, 8, 2), range(8)))
METHODS = ('update', 'freeze', 'cache', 'frequency', 'bits')
STREAMS = ('stable', 'switch', 'square', 'alternate')


def environment(stream):
    for i, x in enumerate([0, 1]*4 + [2, 3, 4, 5, 6, 7, 0, 1]*2):
        y = 3*x + 1
        if i >= 8:
            if stream == 'square':
                y = x*x + 2
            elif stream == 'switch' or (stream == 'alternate' and i % 2):
                y = 5*x + 6
        yield x, y % 8


class Learner:
    def __init__(self, method):
        self.method = method
        self.rules = LAWS
        self.counts = Counter()
        self.cache = {}

    def solve(self, x, query):
        cost = 0
        guess = None
        if self.method in ('update', 'freeze'):
            predictions = {(a, b): (a*x+b) % 8 for a, b in self.rules}
            cost = len(predictions)
            if len(set(predictions.values())) == 1:
                guess = next(iter(predictions.values()))
        elif self.method == 'cache':
            guess = self.cache.get(x)
        elif self.method == 'frequency' and self.counts:
            guess = min(self.counts, key=lambda k: (-self.counts[k], k))

        if guess is not None and query('equal', guess):
            answer = guess
        else:
            answer = sum(query('bit', i) << i for i in range(3))

        reset = False
        if self.method == 'update' or (self.method == 'freeze' and len(self.rules) > 1):
            self.rules = tuple(r for r, y in predictions.items() if y == answer)
            if not self.rules:
                reset = True
                self.rules = tuple((a, b) for a, b in LAWS if (a*x+b) % 8 == answer)
                cost += len(LAWS)
        elif self.method == 'cache':
            self.cache[x] = answer
        elif self.method == 'frequency':
            self.counts[answer] += 1
        return answer, guess, cost, reset


def trial(agent, x, y):
    replies = []

    def query(kind, arg):
        assert len(replies) < 4
        assert (kind == 'equal' and arg in range(8)) or (kind == 'bit' and arg in range(3))
        result = int(y == arg) if kind == 'equal' else (y >> arg) & 1
        replies.append(str(result))
        return result

    answer, guess, cost, reset = agent.solve(x, query)
    assert answer == y
    return [guess, ''.join(replies), cost, reset]


def run():
    for stream in STREAMS:
        agents = {m: Learner(m) for m in METHODS}
        for i, (x, y) in enumerate(environment(stream)):
            yield dict(stream=stream, episode=i, x=x, y=y,
                       **{m: trial(agent, x, y) for m, agent in agents.items()})


if __name__ == '__main__':
    import json
    from pathlib import Path
    rows = [json.loads(line) for line in Path(__file__).with_name('raw.jsonl').read_text().splitlines()]
    for stream in STREAMS:
        for m in METHODS:
            data = [r[m] for r in rows if r['stream'] == stream]
            q = [len(d[1]) for d in data]
            print(stream, m, sum(q), sum(q[8:]), sum(q[8:14]), sum(q[8:16]),
                  sum(q[16:]), sum(d[2] for d in data), sum(d[3] for d in data))
