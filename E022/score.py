#!/usr/bin/env python3
"""python3 score.py RAW_DIR [summary.json]   Every score is log10 of how far the error fell: 1 means ten times smaller, 2 a hundred."""
import glob, json, sys
import numpy as np
Q = [json.load(open(f)) for f in sorted(glob.glob(sys.argv[1] + "/*.json"))]; get = lambda d, k: np.concatenate([R[d][k] for R in Q]); rng = np.random.default_rng(22); G = (0, 10, 30, 100, 300)


def gap(a, b):  # paired within a line, 95% range from resampling lines
    d = a - b; x = np.sort([rng.choice(d, len(d)).mean() for _ in range(5000)]); return [round(float(v), 2) for v in (d.mean(), x[125], x[4874])]


s = lambda a, g, k="other": get("solve", f"{a} {g} {k}"); i = lambda k: get("improve", k); n = len(s("self", 0)); print(n, "lines"); T = {}
for a in ("frozen", "random", "restart", "fixed", "self"):
    T[a] = {k: [round(float(s(a, g, k).mean()), 2) for g in G] for k in ("same", "changed", "other")}; T[a]["boldness"] = [round(float(np.median(get("boldness", f"{a} {g}"))), 3) for g in G]; print(a, T[a])
T["improve"] = {k: round(float(i(k).mean()), 2) for k in Q[0]["improve"]}; print("improving from a fresh start:", T["improve"])
X = {"1 self 300 minus 0, other": gap(s("self", 300), s("self", 0)), "1 self 300 minus restart 300, other": gap(s("self", 300), s("restart", 300)), "2 self 300 same minus other": gap(s("self", 300, "same"), s("self", 300)), "3 self 300 minus fixed 300, other": gap(s("self", 300), s("fixed", 300)),
     "4 transplant self 300 minus self 0": gap(i("self 300"), i("self 0")), "4 transplant self 300 minus random 300": gap(i("self 300"), i("random 300")), "late: self 300 minus 100, other": gap(s("self", 300), s("self", 100)), "first ten: self 10 minus 0, other": gap(s("self", 10), s("self", 0))}
for k, v in X.items(): print(f"  {k:42s} {v}")
P = {"1": X["1 self 300 minus 0, other"][1] > 0 and X["1 self 300 minus restart 300, other"][1] > 0, "2": X["2 self 300 same minus other"][1] > 0, "3": X["3 self 300 minus fixed 300, other"][1] <= 0, "4": X["4 transplant self 300 minus self 0"][2] < 0}; P = {k: bool(v) for k, v in P.items()}; print("predictions passed:", P)
if len(sys.argv) > 2: json.dump(dict(lines=n, table=T, gaps=X, passed=P), open(sys.argv[2], "w"), indent=1)
