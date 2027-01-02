#!/usr/bin/env python3
"""python3 score.py RAW_DIR [summary.json]"""
import glob, json, sys
import numpy as np
Q = [json.load(open(f)) for f in sorted(glob.glob(sys.argv[1] + "/*.json"))]; I = {k: np.concatenate([R["improve"][k] for R in Q]) for k in Q[0]["improve"]}; rng = np.random.default_rng(23)
def gap(d): x = np.sort([rng.choice(d, len(d)).mean() for _ in range(5000)]); return [round(float(v), 2) for v in (d.mean(), x[125], x[4874])]
T = {k: [round(float(v.mean()), 2), round(float(np.median(np.concatenate([R["boldness"][k] for R in Q]))), 3)] for k, v in I.items()}; print(len(I["start"]), "lines: score, median boldness")
for k, v in T.items(): print(f"  {k:16s}", *v)
D = lambda k: I[f"descendants {k}"]; top = max((k for k in I if k.startswith("set")), key=lambda k: I[k].mean())
X = {"1 descendants 20 minus start": gap(D(20) - I["start"]), "2 descendants 20 minus self 20": gap(D(20) - I["self 20"]), "3 descendants 20 minus coin 20": gap(D(20) - I["coin 20"]), "4 first ten rounds minus last ten": gap(D(10) - I["start"] - (D(20) - D(10))), f"5 descendants 20 minus {top}": gap(D(20) - I[top]), "late: descendants 20 minus 10": gap(D(20) - D(10)), "self 20 minus start": gap(I["self 20"] - I["start"])}
for k, v in X.items(): print(f"  {k:36s} {v}")
V = list(X.values()); P = {str(i + 1): bool(V[i][1] > 0) if i < 4 else bool(V[i][1] <= 0) for i in range(5)}; print("predictions passed:", P)
if len(sys.argv) > 2: json.dump(dict(lines=len(I["start"]), table=T, gaps=X, passed=P), open(sys.argv[2], "w"), indent=1)
