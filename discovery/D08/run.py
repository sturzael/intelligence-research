"""Replay counterfactual policies only after obtaining the selected answer."""
import json
from collections import deque
from pathlib import Path
import runpy

pilot = runpy.run_path(str(Path(__file__).resolve().parents[1]/'D07/run.py'))
Learner = pilot['Learner']
trial = pilot['trial']
METHODS = ('update', 'cache', 'bits')
FAMILIES = ('linear', 'square', 'blocks', 'drift')


def label(family, i, x):
    if i < 8:
        return (7*x+3) % 8
    if family == 'linear' or (family == 'blocks' and i//8 % 2):
        return (3*x+2) % 8
    return (x*x+x+1+(i if family == 'drift' else 0)) % 8


def run(shifts=(0, 0, 0, 0)):
    for family in FAMILIES:
        for offset in range(8):
            agents = {m: Learner(m) for m in METHODS}
            recent = {m: deque(maxlen=8) for m in METHODS}
            trace = []
            for i in range(32):
                x = (5*i+offset+shifts[i//8]) % 8
                selected = min(METHODS, key=lambda m: sum(recent[m]))
                simple = 'cache' if x in agents['cache'].cache else 'update'
                y = label(family, i, x)
                result = trial(agents[selected], x, y)
                guess, replies = result[:2]
                recovered = guess if len(replies) == 1 else int(replies[-3:][::-1], 2)
                assert recovered == y
                outcomes = {selected: result}
                for m in METHODS:
                    if m != selected:
                        outcomes[m] = trial(agents[m], x, recovered)
                    recent[m].append(len(outcomes[m][1]))
                trace.append([x, recovered, selected, simple, outcomes['update'][2],
                              *[len(outcomes[m][1]) for m in METHODS]])
            yield dict(family=family, offset=offset, trace=trace)


def report(path):
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    for family in FAMILIES:
        for start in (0, 8):
            trials = [t for row in rows if row['family'] == family for t in row['trace'][start:]]
            costs = [[t[5+METHODS.index(t[j])] for j in (2, 3)] + t[5:] for t in trials]
            print(family, start, *map(sum, zip(*costs)), sum(t[4] for t in trials))


if __name__ == '__main__':
    report(Path(__file__).with_name('raw.jsonl'))
