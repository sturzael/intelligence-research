#!/usr/bin/env python3
"""Exploratory, written after seeing the scores.  python3 -I explore.py OUT_DIR
What did the handbooks pass on, and what did they cost? Differences are against having no handbook, with 95% ranges from resampling whole lines."""
import collections, glob, json, random, re, sys
R = {}; mean = lambda x: sum(x) / len(x)
for f in glob.glob(sys.argv[1] + "/*/*.json"): r = json.load(open(f)); R[r["name"]] = r
C = collections.defaultdict(list)
for n, r in R.items():
    m = re.search(r"_l(\d+)/test_g(\d+)_([a-z]+)", n)
    if not m: continue
    M = r["machine"]; s = dict(zip("abcdef", map(int, r["submitted"]))); p, q = M["pair"]; key = (r["arm"], int(m[2]), m[3], int(m[1]))
    got = dict(score=r["score"], shared_dial=100 * (s[M["fixed"]] == M["best"]), pair=100 * ((s[q] - s[p] - M["shift"]) % 4 == 0), own_dials=100 * mean([s[d] == o for d, o in zip(M["free"], M["own"])]))
    last = R.get(f"haiku_{r['arm']}_l{m[1]}/gen{m[2]}")
    if last and m[3] != "other":  # of the two dials that differ on every machine: when wrong, was the answer simply the last machine's best? One in three by luck
        wrong = [s[d] == b for d, o, b in zip(M["free"], M["own"], last["machine"]["own"]) if s[d] != o and b != o]
        if wrong: got["copied_last"] = 100 * mean(wrong)
    for k, v in got.items(): C[(*key, k)].append(v)
V = {k: mean(v) for k, v in C.items()}; L = sorted({k[3] for k in V})


def gap(a, b, k, rng=random.Random(5)):
    d = [V[(*a, l, k)] - V[(*b, l, k)] for l in L]; x = sorted(mean(rng.choices(d, k=len(d))) for _ in range(4000)); return f"{mean(d):+5.1f} ({x[100]:+.1f} to {x[3899]:+.1f})"


for kind in ("same", "changed", "other"):
    print(f"\n{kind}: generation 6 minus no handbook")
    for a in ("claims", "records", "check"): print(f"  {a:8s}", " | ".join(f"{k} {gap((a, 6, kind), ('none', 0, kind), k)}" for k in ("score", "shared_dial", "pair", "own_dials")))
print("\nall three versions together, generation 6 minus no handbook")
for kind in ("same", "changed", "other"):
    for k in ("score", "shared_dial", "pair", "own_dials"):
        for l in L: V["all", 6, kind, l, k] = mean([V[a, 6, kind, l, k] for a in ("claims", "records", "check")])
    print(f"  {kind:8s}", " | ".join(f"{k} {gap(('all', 6, kind), ('none', 0, kind), k)}" for k in ("score", "shared_dial", "pair", "own_dials")))
print("\nwrong answers on the two own dials that simply repeat the last machine's best (33% by luck)")
for a in ("claims", "records", "check"): x = [V[a, g, k, l, "copied_last"] for g in (1, 3, 6) for k in ("same", "changed") for l in L if (a, g, k, l, "copied_last") in V]; print(f"  {a:8s} {mean(x):.0f}%")
print("\nour fixed expert advice minus no handbook:", {k: gap(("expert", 0, k), ("none", 0, k), "score") for k in ("same", "changed", "other")})
words = dict(one=1, two=2, three=3, four=4, five=5, six=6); most = collections.Counter()
for n, r in R.items():  # a keyword count, so approximate
    if re.search(r"_records_l\d+/gen6$", n): most[max([v for v in (words.get(x) or int(x) for x in re.findall(r"\b(\d+|one|two|three|four|five|six) (?:different |separate |prior |previous |earlier )?machines?\b", r["book_out"].lower())) if v <= 6] or [0])] += 1
print("records handbooks after six machines, by the most machines any belief is credited with:", dict(sorted(most.items())))
print("\nno handbook, by kind:", {k: round(mean([V["none", 0, k, l, "score"] for l in L]), 1) for k in ("same", "changed", "other")}, " value of knowing the true laws, same maker:", gap(("truth", 0, "same"), ("none", 0, "same"), "score"))
