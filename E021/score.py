#!/usr/bin/env python3
"""python3 -I score.py OUT_DIR [summary.json]      Scores are the machine's true value at the submitted settings."""
import collections, glob, json, random, re, sys
S = collections.defaultdict(list)
for f in glob.glob(sys.argv[1] + "/*/test_*.json"):
    r = json.load(open(f)); m = re.search(r"_l(\d+)/test_g(\d+)_([a-z]+)", r["name"]); S[r["arm"], int(m[2]), m[3], int(m[1])].append(r["score"])
S = {k: sum(v) / len(v) for k, v in S.items()}; full = [l for l in sorted({k[3] for k in S}) if len([k for k in S if k[3] == l]) == 36]
mean = lambda x: sum(x) / len(x)


def gap(a, b, rng=random.Random(21)):
    """Difference between two cells, compared within a line, with a 95% range from resampling whole lines."""
    d = [S[(*a, l)] - S[(*b, l)] for l in full]; x = sorted(mean(rng.choices(d, k=len(d))) for _ in range(10000)); return [round(mean(d), 1), round(x[250], 1), round(x[9749], 1)]


print(f"{len(full)} complete lines"); T = {}
for a, g in sorted({k[:2] for k in S}): T[f"{a} {g}"] = {k: round(mean([S[a, g, k, l] for l in full]), 1) for k in ("same", "changed", "other")}; print(f"{a:8s} gen {g}", T[f"{a} {g}"])
G = {"1 claims 6 minus none, same": gap(("claims", 6, "same"), ("none", 0, "same")), "2 claims 6 minus none, changed": gap(("claims", 6, "changed"), ("none", 0, "changed")), "3 records minus claims at 6, changed": gap(("records", 6, "changed"), ("claims", 6, "changed")),
     "3 records minus claims at 6, same": gap(("records", 6, "same"), ("claims", 6, "same")), "4 records minus check at 6, changed": gap(("records", 6, "changed"), ("check", 6, "changed"))}
for a in ("claims", "records", "check"): G[f"5 {a} 6 minus 1, other"] = gap((a, 6, "other"), (a, 1, "other")); G[f"5 {a} 6 minus 3, other"] = gap((a, 6, "other"), (a, 3, "other")); G[f"5 {a} 6 minus expert, other"] = gap((a, 6, "other"), ("expert", 0, "other"))
for k, v in G.items(): print(f"  {k:38s} {v}")
if len(sys.argv) > 2: json.dump(dict(table=T, gaps=G, lines=len(full)), open(sys.argv[2], "w"), indent=1)
