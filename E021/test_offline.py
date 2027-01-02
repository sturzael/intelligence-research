#!/usr/bin/env python3
"""Checks the world and the whole pipeline with a fake worker in place of the model. No cost.  python3 -I test_offline.py"""
import json, os, subprocess, sys, tempfile
from itertools import product
from pathlib import Path
H = Path(__file__).resolve().parent; sys.path.insert(0, str(H)); from machine import *
ALL = ["".join(s) for s in product("0123", repeat=6)]
for l in range(12):
    for k in ("same", "changed", "other"):
        M = machine(l, k, "test0"); v = [value(M, s) for s in ALL]; assert max(v) == 100 and min(v) >= 0
    A, B = family(l), family(l, "changed"); assert A["pair"] == B["pair"] and A["shift"] != B["shift"] and A["best"] != B["best"] and A["free"] == B["free"]
    assert len(truth(A).split()) <= WORDS
FAKE = r'''#!%s -I
import json, subprocess, sys
a = sys.argv; c = json.loads(a[a.index("--mcp-config") + 1])["mcpServers"]["lab"]; w = json.loads(c["env"]["LAB_JOB"])["write"]
q = [("test", dict(settings=f"0{i%%4}0000")) for i in range(9)] + [("submit", dict(settings="000000")), ("submit", dict(settings="111111")), ("test", dict(settings="000000"))] + ([("write_handbook", dict(text="x " * 121)), ("write_handbook", dict(text="seen " + str(a[2].count("seen") + 1)))] if w else [])
m = [dict(id=0, method="initialize"), dict(id=1, method="tools/list")] + [dict(id=i + 2, method="tools/call", params=dict(name=n, arguments=x)) for i, (n, x) in enumerate(q)]
o = subprocess.run([c["command"], *c["args"]], env=c["env"], input="\n".join(map(json.dumps, m)), capture_output=True, text=True).stdout.splitlines(); assert len(o) == len(m)
assert len(json.loads(o[1])["result"]["tools"]) == (3 if w else 2); print(json.dumps(dict(is_error=False, total_cost_usd=0, modelUsage=dict(fake=1))))
''' % sys.executable
with tempfile.TemporaryDirectory() as d:
    b = Path(d) / "bin"; b.mkdir(); (b / "claude").write_text(FAKE); (b / "claude").chmod(0o755); e = dict(os.environ, PATH=f"{b}:{os.environ['PATH']}")
    o = subprocess.run([sys.executable, "-I", str(H / "run.py"), d + "/out", "--lineages", "2", "--workers", "8"], env=e, capture_output=True, text=True); assert "done" in o.stdout, o
    R = [json.loads(f.read_text()) for f in Path(d, "out").glob("*/*.json")]; assert len(R) == 2 * (3 * 6 + 3 * 18 + 3 * 6), len(R)
    assert all(r["tests"] == TESTS and r["submitted"] == "000000" for r in R)
    g = [r for r in R if r["name"].endswith("/gen6")]; assert all(r["book_in"] == "seen 1" or r["book_in"].startswith("seen") for r in g) and all(r["book_out"] for r in g)
    s = subprocess.run([sys.executable, "-I", str(H / "score.py"), d + "/out"], capture_output=True, text=True); assert "2 complete lines" in s.stdout, s
print("all offline checks passed; agents per line:", len(R) // 2)
