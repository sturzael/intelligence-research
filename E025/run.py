"""Run one arm.   python3 run.py ARM OUT.json [--pilot] [--lines 16] [--seed 25] [--step ONE EACH]
look-H       improver, judged by its descendants H generations on       coin-H      the same, but chosen by luck
own-P-LEN    improver, kept or lost with the solver it just made; P versions alive, lives of LEN generations
search-H     the best of 16 fixed values of boldness, H generations on  count-H     a rule of thumb with a tenth of the work
skill-B      the trained solver itself, with boldness B                 hand-B      boldness B, no practice
mixed-H      look-H's improvers with their 45 settings shuffled"""
import argparse, json, time; from arms import *


def hand_down(arm, lab, practice, step, seed):
    """(improvers, solvers or None)"""
    kind, *n = arm.split("-"); L = len(practice)
    if kind in ("look", "coin", "mixed"):
        h = descendants(lab, practice, int(n[0]), step, seed, kind == "coin")
        if kind == "mixed": h[:, 1:] = np.array([np.random.default_rng([seed, 5, l]).permutation(r) for l, r in enumerate(h[:, 1:])])
        return h, None
    if kind == "own": return own_solving(lab, practice, int(n[0]), int(n[1]), step, seed), None
    if kind == "search": return search(lab, practice, int(n[0]), seed), None
    if kind == "count": return count(lab, practice, int(n[0]), seed), None
    if kind == "skill": return improver(L, float(n[0])), train(lab, practice, float(n[0]), 100, seed)
    if kind == "hand": return improver(L, float(n[0])), None
    raise SystemExit("no such arm: " + arm)


if __name__ == "__main__":
    a = argparse.ArgumentParser(); a.add_argument("arm"); a.add_argument("out"); a.add_argument("--pilot", action="store_true"); a.add_argument("--lines", type=int, default=16); a.add_argument("--seed", type=int, default=25); a.add_argument("--step", type=float, nargs=2); a = a.parse_args()
    t = time.time(); W, _ = load(); names = families(W, a.pilot); lab = Lab(W, names); who, home, practice = places(names, a.lines); learns = a.arm.split("-")[0] in ("look", "coin", "mixed", "own")
    step = a.step or (json.load(open(HERE / "steps.json"))[a.arm.replace("coin", "look").replace("mixed", "look")] if learns else None); h, x = hand_down(a.arm, lab, practice, step, a.seed); rows = transplant(lab, h, home, a.seed + 1, x)
    R = dict(arm=a.arm, step=step, seed=a.seed, pilot=a.pilot, families=names, kin=who, waits=WAITS, improvers=[[float(f"{v:.9g}") for v in r] for r in h], solvers=None if x is None else [[float(f"{v:.6g}") for v in r] for r in x], exam=rows)
    json.dump(R, open(a.out, "w")); m = np.mean([np.nanmean(np.array([r[2:] for r in rows if r[1] == f], float), 0) for f in names], 0); at_limit = float((np.abs(h[:, 1:]) > 3.99).any(1).mean())
    print(f"{a.arm:12s} step {step}  {100 * m[:5].mean():5.2f}  " + " ".join(f"{100 * v:5.1f}" for v in m[:5]) + f"  | boldness, middle {np.exp(np.median(h[:, 0])):.2f}, timid starters {np.exp(np.median(h[::2, 0])):.2f}, bold {np.exp(np.median(h[1::2, 0])):.2f}, at a limit {at_limit:.2f} | {time.time() - t:.0f}s", flush=True)
