"""Print one deterministic JSON record per fit. No evaluation grid here."""
import json
from lab.learn import learn, affine
from lab.observations import training

if __name__ == "__main__":
    for g in (1, 2):
        print(json.dumps(dict(gap=g, **learn(training(g))), sort_keys=True))
    print(json.dumps(dict(gap=2, **affine(training(2))), sort_keys=True))
