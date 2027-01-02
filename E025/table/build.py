#!/usr/bin/env python3
"""python3 build.py BATCH.tsv OUT.tsv [workers]   Runs Lean over the theorems in small chunks. Restartable: finished theorems are kept."""
import concurrent.futures as cf, os, subprocess, sys, tempfile, threading
from pathlib import Path
here = Path(__file__).resolve().parent; batch, out = Path(sys.argv[1]), Path(sys.argv[2]); n = int(sys.argv[3]) if len(sys.argv) > 3 else 4; lock = threading.Lock()
done = {l.split("\t")[0] for l in open(out)} if out.exists() else set(); todo = [l for l in open(batch) if l.split("\t")[2] not in done]; print(len(done), "done,", len(todo), "to go", flush=True)


def chunk(rows):
    while rows:
        with tempfile.TemporaryDirectory() as d:
            a, b = Path(d, "in.tsv"), Path(d, "out.tsv"); a.write_text("".join(rows)); b.touch()
            try: r = subprocess.run(["lean", "slice.lean"], cwd=here, env=dict(os.environ, PICKED=str(a), OUT=str(b), LEAN_PATH=".", LEAN_BACKTRACE="0"), capture_output=True, text=True, timeout=900); ok = r.returncode == 0
            except subprocess.TimeoutExpired: ok = False
            got = [l for l in b.read_text().splitlines(True) if l.endswith("\n")]
        if not ok and len(got) == len(rows): raise RuntimeError("Lean finished but complained, so these rows can't be trusted:\n" + "\n".join(l for l in (r.stdout + r.stderr).splitlines() if "error" in l)[:1000])
        names = {l.split("\t")[0] for l in got}; rows = [r for r in rows if r.split("\t")[2] not in names]
        if rows: got.append(f"{rows[0].split(chr(9))[2]}\t0\terror crash\n"); rows = rows[1:]  # Lean itself died on this one: record that and carry on
        with lock, open(out, "a") as f: f.writelines(got)


with cf.ThreadPoolExecutor(n) as ex: list(ex.map(chunk, [todo[i:i + 24] for i in range(0, len(todo), 24)]))
print("finished", flush=True)
