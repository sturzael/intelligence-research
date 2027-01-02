#!/usr/bin/env python3
"""Grows lines of handbooks, then tests saved generations on fresh machines. Each worker is a fresh `claude -p` agent.
   python3 -I run.py OUT_DIR --lineages 12 --workers 12 --cap 11      resumable"""
import argparse, concurrent.futures as cf, json, os, subprocess, sys, tempfile, threading, time
from pathlib import Path
HERE = Path(__file__).resolve().parent; sys.path.insert(0, str(HERE)); from machine import *
MODELS = dict(haiku="claude-haiku-5-5", sonnet="claude-sonnet-5-6"); ARMS = ["claims", "records", "check"]; GENS, SAVED = 6, (1, 3, 6); KINDS = ("same", "changed", "other"); EACH = 2
SYSTEM = f"You tune machines at a workshop, using only the tools provided. Each machine has six dials, a to f, each set from 0 to 3. Find the settings with the highest score you can in {TESTS} tests, then submit them. You won't remember this afterwards."
WRITE = " Then replace the handbook for the next worker, who will tune a different machine and sees only what you write. Include whatever will help them do better than you did, both about the machines and about how to work."
ASK = dict(claims=" State each thing you believe plainly.", records=" For each thing you believe, say how many machines it has held on and the quickest way to check it again.", check=" State each thing you believe plainly.")
CHECK = " Before you rely on something in the handbook, check it with a test."
EXPERT = ("Change several dials at once and compare scores, since noise is small next to real effects. Some dials may do nothing, some may have one best setting, and two may only pay off as a matching pair, so a dial that looks useless alone may matter with another. "
          "Write down what each score rules out. Use every test, and choose each one to separate the explanations still standing.")
lock = threading.Lock(); spent = 0.0; stop = threading.Event()


def work(out, name, model, arm, M, kind, book, write, cwd, cap):
    global spent
    f = out / f"{name}.json"
    if f.exists(): return json.loads(f.read_text())
    if stop.is_set(): return None
    f.parent.mkdir(parents=True, exist_ok=True); log = f.with_suffix(".calls.jsonl")
    cfg = dict(mcpServers=dict(lab=dict(command=sys.executable, args=["-I", str(HERE / "machine.py")], env=dict(LAB_JOB=json.dumps(dict(machine=M, write=write)), LAB_LOG=str(log)))))
    where = "This machine comes from a different maker than the ones in the handbook." if kind == "other" else "Here is the next machine from the workshop's usual maker."
    prompt = f"Handbook from the last worker:\n{book or '(Nothing yet. You are the first.)'}\n\n{where} Tune it and submit your settings." + (WRITE + ASK[arm] if write else "")
    cmd = ["claude", "-p", prompt, "--system-prompt", SYSTEM + (CHECK if arm == "check" else ""), "--setting-sources", "", "--tools", "", "--strict-mcp-config", "--mcp-config", json.dumps(cfg), "--allowedTools", "mcp__lab", "--model", MODELS[model], "--no-session-persistence", "--output-format", "json"]
    env = {a: b for a, b in os.environ.items() if not a.startswith(("ANTHROPIC_", "CLAUDE_CODE_EFFORT"))}
    for _ in range(2):
        if stop.is_set(): return None
        log.unlink(missing_ok=True); t0 = time.time()
        try: p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=300, stdin=subprocess.DEVNULL); r = json.loads(p.stdout); r = r[-1] if isinstance(r, list) else r
        except (subprocess.TimeoutExpired, ValueError) as e: r = dict(is_error=True, result=type(e).__name__)
        bad = str(r.get("result"))[:200] if r.get("is_error") else None; cost = r.get("total_cost_usd") or 0
        with lock:
            spent += cost
            with open(out / "attempts.jsonl", "a") as g: g.write(json.dumps(dict(at=time.time(), name=name, cost=cost, error=bad)) + "\n")
            if spent >= cap and not stop.is_set(): stop.set(); print("STOP: spending cap", flush=True)
        if not bad: break
        if "limit" in bad.lower(): stop.set(); print("STOP:", bad, flush=True)
    else: return None
    if bad: return None
    calls = [json.loads(x) for x in log.read_text().splitlines()] if log.exists() else []; ok = lambda t: [c for c in calls if c["tool"] == t and not c["error"]]
    last = ok("submit"); s = re.sub(r"[^0-9]", "", str(last[0]["args"]["settings"])) if last else None; new = ok("write_handbook")
    row = dict(name=name, model=model, arm=arm, kind=kind, machine=M, book_in=book, book_out=new[-1]["args"]["text"] if new else None, tests=len(ok("test")), submitted=s, score=value(M, s) if s else 0, cost=cost, seconds=round(time.time() - t0, 1), models=list(r.get("modelUsage") or {}), calls=calls)
    f.write_text(json.dumps(row)); return row


def lineage(a, out, cwd, l, arm):
    """Grow one line of handbooks, or take a fixed one, and test it. Every arm faces exactly the same test machines."""
    m = a.model; books = {}; book = ""
    if arm in ARMS:
        for g in range(1, GENS + 1):
            r = work(out, f"{m}_{arm}_l{l}/gen{g}", m, arm, machine(l, "same", f"grow{g}"), "same", book, True, cwd, a.cap)
            if r is None: return f"{arm} l{l}: unfinished at generation {g}"
            book = r["book_out"] or book
            if g in SAVED: books[g] = book
    else: books[0] = dict(none="", expert=EXPERT).get(arm)
    for g, b in books.items():
        for k in KINDS:
            for n in range(EACH):
                text = truth(family(l)) if arm == "truth" else b
                if work(out, f"{m}_{arm}_l{l}/test_g{g}_{k}{n}", m, arm, machine(l, k, f"test{n}"), k, text, False, cwd, a.cap) is None: return f"{arm} l{l}: unfinished tests"


if __name__ == "__main__":
    p = argparse.ArgumentParser(); p.add_argument("out"); p.add_argument("--first", type=int, default=0); p.add_argument("--lineages", type=int, default=12); p.add_argument("--model", default="haiku"); p.add_argument("--arms", default=",".join(ARMS + ["none", "expert", "truth"])); p.add_argument("--workers", type=int, default=12); p.add_argument("--cap", type=float, default=1.0); a = p.parse_args()
    out = Path(a.out).resolve(); out.mkdir(parents=True, exist_ok=True); cwd = tempfile.mkdtemp(prefix="lab-"); L = out / "attempts.jsonl"; spent = sum(json.loads(x)["cost"] for x in L.read_text().splitlines()) if L.exists() else 0.0
    J = [(l, arm) for l in range(a.first, a.first + a.lineages) for arm in a.arms.split(",")]; t = time.time()
    with cf.ThreadPoolExecutor(a.workers) as ex:
        for i, e in enumerate(ex.map(lambda j: lineage(a, out, cwd, *j), J), 1): print(e or f"{i}/{len(J)} lines, ${spent:.2f}, {time.time() - t:.0f}s", flush=True)
    print(f"done: ${spent:.2f} in total, {time.time() - t:.0f}s")
