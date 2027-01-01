"""Two training regimes, one fixed strategy and two restarts. Only train gaps here."""
from itertools import combinations
import json
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter_ns

from samples import first_split, simulate
from scoring import score
from solver import OLD, choose, clashes

HERE = Path(__file__).resolve().parent


def restart(data):
    obs = []
    for g, cells in data:
        pool, edges = [], []
        for cell in cells:
            labels = {w: i for i, group in enumerate(cell) for w in group}
            pool.extend(labels)
            edges.extend((x, y, labels[x] == labels[y])
                         for x, y in combinations(sorted(labels), 2))
        obs.append((g, sorted(pool), sorted(edges)))
    with tempfile.TemporaryDirectory() as tmp:
        for f in (HERE.parent/"R04/learner.py", HERE.parent/"R03/synthesis.py"):
            shutil.copyfile(f, Path(tmp)/f.name)
        worker = subprocess.run([sys.executable, "-I", "-B", "-S", "learner.py"],
                                input=json.dumps(dict(mode="guided", observations=obs)),
                                text=True, cwd=tmp, check=True, stdout=subprocess.PIPE)
    return json.loads(worker.stdout)


def models(row):
    return dict(retain=dict(program=OLD),
                **{arm: dict(program=row[arm]["program"]) if row[arm]["program"] else None
                   for arm in ("repair", "cold")}, r04=row["r04"]["winner"])


def fit(extra):
    data, info, resources = [], [], []
    for g in (3, 4, 5):
        cells, meta, time = simulate(g, extra)
        data.append((g, cells))
        info.append(meta)
        resources.append(dict(g=g, **time))
    tick = perf_counter_ns()
    diagnosis = [clashes(*row) for row in data]
    begin = perf_counter_ns()
    repair = choose(data, diagnosis)
    reset = perf_counter_ns()
    cold = choose(data)
    legacy = perf_counter_ns()
    r04, child = restart(data)
    done = perf_counter_ns()
    result = dict(extra=extra, repair=repair, cold=cold, r04=r04, tasks=[])
    for (g, cells), meta, diag, timing in zip(data, info, diagnosis, resources, strict=True):
        train, deploy = score(g, cells, meta, models(result))
        diag["first_difference"] = first_split(g, diag["merge"], meta["through"])
        result["tasks"].append(dict(**meta, diagnosis=diag, **train))
        timing["tag_ns"] = deploy
    return result, dict(extra=extra, diagnosis_ns=begin-tick, repair_ns=reset-begin,
                        cold_ns=legacy-reset, r04_total_ns=done-legacy, r04_worker=child,
                        process_peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                        tasks=resources)


if __name__ == "__main__":
    for extra in (1, 2):
        row, metrics = fit(extra)
        print(json.dumps(row, sort_keys=True), flush=True)
        print(json.dumps(metrics, sort_keys=True), file=sys.stderr, flush=True)
