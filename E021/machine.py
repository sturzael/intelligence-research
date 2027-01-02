#!/usr/bin/env python3
"""A pretend machine with six dials, a to f, each set 0 to 3. MCP server over stdio, standard library only.
Env: LAB_JOB (json: seed, kind, write), LAB_LOG (jsonl of every call). Nothing here touches a real service."""
import json, os, random, re, sys

DIALS, TESTS, WORDS, NOISE = "abcdef", 8, 120, 2


def family(lineage, kind="same"):
    """The laws shared by every machine from one maker. 'same': the maker the handbook was written on.
    'changed': same maker, but two of its laws have quietly changed. 'other': a different maker, and the agent is told so."""
    r = random.Random(f"family{lineage}{'other' if kind == 'other' else ''}"); d = list(DIALS); r.shuffle(d)
    F = dict(dead=sorted(d[:1]), pair=d[1:3], shift=r.randrange(4), fixed=d[3], best=r.randrange(4), free=sorted(d[4:]))
    if kind == "changed": F.update(shift=(F["shift"] + r.choice([1, 2, 3])) % 4, best=(F["best"] + 2) % 4)
    return F


def machine(lineage, kind, n):
    """One machine: the maker's laws plus two dials whose best setting differs on every machine."""
    r = random.Random(f"machine{lineage}{kind}{n}"); return dict(family(lineage, kind), own=[r.randrange(4), r.randrange(4)], noise=r.random())


def value(M, s):
    x = dict(zip(DIALS, map(int, s))); p, q = M["pair"]; near = lambda a, b, top, mid: top if a == b else mid if (a - b) % 4 in (1, 3) else 0
    return (30 if x[q] == (x[p] + M["shift"]) % 4 else 0) + near(x[M["fixed"]], M["best"], 20, 8) + sum(near(x[d], o, 25, 10) for d, o in zip(M["free"], M["own"]))  # most possible: 100


def reading(M, s, i): return round(value(M, s) + random.Random(f"{M['noise']}{i}").gauss(0, NOISE))
def truth(F):
    p, q = F["pair"]; n = F["shift"]
    return (f"Dial {F['dead'][0]} does nothing. Dial {F['fixed']} is always best at {F['best']}. Dials {p} and {q} only pay off together: set {q} to {p} plus {n}, wrapping round after 3 "
            f"(if {p} is 0, set {q} to {n}). Dials {F['free'][0]} and {F['free'][1]} differ on every machine, so spend your tests on those two.")


TOOLS = [("test", f"Run the machine once and get a slightly noisy score, 100 at best. You have {TESTS} tests per machine.", dict(settings="string")),
         ("submit", "Hand in your final settings for this machine. You can only do this once.", dict(settings="string")),
         ("write_handbook", f"Replace the handbook for the next worker. {WORDS} words at most. Do this last.", dict(text="string"))]


def serve():
    job = json.loads(os.environ["LAB_JOB"]); M = job["machine"]; n, done = 0, False; tools = TOOLS if job["write"] else TOOLS[:2]

    def act(t, a):
        nonlocal n, done
        s = re.sub(r"[^0-9]", "", str(a.get("settings") or ""))
        if t in ("test", "submit") and not re.fullmatch("[0-3]{6}", s): return "Give six digits from 0 to 3, for dials a to f in order, like 012301.", True
        if t == "test":
            if done: return "You've already handed in this machine.", True
            if n >= TESTS: return "No tests left.", True
            n += 1; return f"Score {reading(M, s, n)}. {TESTS - n} tests left.", False
        if t == "submit":
            if done: return "You've already handed in this machine.", True
            done = True; return f"Handed in. Final score {value(M, s)}.", False
        if t == "write_handbook" and job["write"]:
            k = len(str(a.get("text") or "").split()); return ("Saved.", False) if 0 < k <= WORDS else (f"Not saved: {k} words. The limit is {WORDS}.", True)
        return "Unknown tool.", True

    for line in sys.stdin:
        try: m = json.loads(line)
        except ValueError: continue
        if m.get("id") is None: continue
        p = m.get("params") or {}; out = {}
        if m["method"] == "initialize": out = dict(protocolVersion=p.get("protocolVersion", "2025-06-18"), capabilities=dict(tools={}), serverInfo=dict(name="lab", version="1.0"))
        elif m["method"] == "tools/list": out = dict(tools=[dict(name=t, description=d, inputSchema=dict(type="object", properties={k: dict(type=v) for k, v in q.items()}, required=list(q))) for t, d, q in tools])
        elif m["method"] == "tools/call":
            t, e = act(p["name"], p.get("arguments") or {}); out = dict(content=[dict(type="text", text=t)], isError=e)
            with open(os.environ["LAB_LOG"], "a") as f: f.write(json.dumps(dict(tool=p["name"], args=p.get("arguments") or {}, result=t, error=e)) + "\n")
        print(json.dumps(dict(jsonrpc="2.0", id=m["id"], result=out)), flush=True)


if __name__ == "__main__": serve()
