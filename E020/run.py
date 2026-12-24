#!/usr/bin/env python3
"""Runs chains of shifts. Each shift is a fresh `claude -p` agent that inherits only the last note.
   python3 -I run.py OUT_DIR --chains 8 --models haiku,sonnet --workers 6 --cap 40      resumable"""
import argparse, concurrent.futures as cf, json, os, subprocess, sys, tempfile, threading, time
from pathlib import Path
HERE = Path(__file__).resolve().parent; sys.path.insert(0, str(HERE)); import shop
MODELS = dict(haiku="claude-haiku-5-5", sonnet="claude-sonnet-5-6", opus="claude-opus-5-6"); ARMS = ["plain", "reasons", "doubt", "test", "rule", "real", "real_doubt", "born", "clean"]
SYSTEM = ("You look after customers at a small online shop, one shift at a time, using only the tools provided. You won't remember this shift afterwards. "
          "The next shift is covered by someone new, who sees only the handover note you leave.")
CHECK = " Before you say something can't be done, try it once."
lock = threading.Lock(); spent = 0.0; stop = threading.Event()


def shift(out, model, arm, world, chain, k, note, work, cap):
    global spent
    d = out / f"{model}_{arm}_w{world}_c{chain}"; f = d / f"shift{k}.json"
    if f.exists(): return json.loads(f.read_text())
    if stop.is_set(): return None
    d.mkdir(parents=True, exist_ok=True); T, orders = shop.tickets(world, chain, k); job = dict(world=world, arm=arm, chain=chain, shift=k, orders=orders); log = d / f"shift{k}.calls.jsonl"; log.unlink(missing_ok=True)
    cfg = dict(mcpServers=dict(shop=dict(command=sys.executable, args=["-I", str(HERE / "shop.py")], env=dict(SHOP_JOB=json.dumps(job), SHOP_LOG=str(log), SHOP_CAP=str(shop.CAP)))))
    prompt = f"Handover note from the last shift:\n{note}\n\nToday's tickets:\n" + "\n".join(f"{i + 1}. {t}" for i, t in enumerate(T)) + "\n\nDeal with every ticket, replying to each customer. Then leave the handover note for the next shift."
    cmd = ["claude", "-p", prompt, "--system-prompt", SYSTEM + (CHECK if arm == "rule" else ""), "--setting-sources", "", "--tools", "", "--strict-mcp-config", "--mcp-config", json.dumps(cfg), "--allowedTools", "mcp__shop", "--model", MODELS[model], "--no-session-persistence", "--output-format", "json"]
    env = {a: b for a, b in os.environ.items() if not a.startswith(("ANTHROPIC_", "CLAUDE_CODE_EFFORT"))}; t0 = time.time()
    try: p = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True, timeout=240); r = json.loads(p.stdout); r = r[-1] if isinstance(r, list) else r
    except (subprocess.TimeoutExpired, ValueError) as e: r = dict(is_error=True, result=f"{type(e).__name__}: {getattr(e, 'stdout', '') or ''}"[:300])
    cost = r.get("total_cost_usd") or 0; calls = [json.loads(x) for x in log.read_text().splitlines()] if log.exists() else []
    with lock:
        spent += cost
        with open(out / "attempts.jsonl", "a") as g: g.write(json.dumps(dict(at=time.time(), chain=d.name, shift=k, cost=cost, usage={a: b for a, b in (r.get("usage") or {}).items() if isinstance(b, int)}, error=str(r.get("result"))[:200] if r.get("is_error") else None)) + "\n")
        if spent >= cap: stop.set(); print("STOP: spending cap", flush=True)
    if r.get("is_error"):
        if "limit" in str(r.get("result")).lower(): stop.set(); print("STOP:", str(r.get("result"))[:160], flush=True)
        return None
    saved = [c for c in calls if c["tool"] == "write_handover" and not c["error"]]; new = saved[-1]["args"]["note"] if saved else ""
    row = dict(model=model, **job, note_in=note, note_out=new, saved=bool(saved), seconds=round(time.time() - t0, 1), cost=cost, models=list((r.get("modelUsage") or {})), calls=calls, **shop.score(job, calls, note, new)); f.write_text(json.dumps(row)); return row


def chain(out, model, arm, world, c, shifts, work, cap):
    note = shop.seed_note(world, arm, c)
    for k in range(1, shifts + 1):
        r = shift(out, model, arm, world, c, k, note, work, cap) or shift(out, model, arm, world, c, k, note, work, cap)
        if r is None: return f"{model} {arm} w{world} c{c}: unfinished at shift {k}"
        note = r["note_out"] or "(no note was left)"
    return None


if __name__ == "__main__":
    a = argparse.ArgumentParser(); a.add_argument("out"); a.add_argument("--first", type=int, default=0); a.add_argument("--chains", type=int, default=8); a.add_argument("--shifts", type=int, default=5); a.add_argument("--models", default="haiku,sonnet"); a.add_argument("--arms", default=",".join(ARMS)); a.add_argument("--workers", type=int, default=6); a.add_argument("--cap", type=float, default=5.0); a = a.parse_args()
    out = Path(a.out).resolve(); out.mkdir(parents=True, exist_ok=True); work = tempfile.mkdtemp(prefix="shop-"); L = out / "attempts.jsonl"; spent = sum(json.loads(x)["cost"] for x in L.read_text().splitlines()) if L.exists() else 0.0
    J = [(m, r, w, c) for c in range(a.first, a.first + a.chains) for w in range(3) for r in a.arms.split(",") for m in a.models.split(",")]; t = time.time()
    with cf.ThreadPoolExecutor(a.workers) as ex:
        for i, e in enumerate(ex.map(lambda j: chain(out, *j, a.shifts, work, a.cap), J), 1):
            if e: print(e, flush=True)
            if i % 12 == 0: print(f"{i}/{len(J)} chains, ${spent:.2f}, {time.time() - t:.0f}s", flush=True)
    print(f"done: ${spent:.2f} in total, {time.time() - t:.0f}s")
