"""Record paired outcomes by naming. Labels are charged once and reused."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter_ns

from samples import NAMES, rename, sample, volume

HERE = Path(__file__).resolve().parent


def fixed(name):
    # Only the privileged reference arm receives the two earlier registers.
    return [[coefficients[name.index(c)] for c in "012"] for coefficients in (
        [(1, 1), (1, -1), (1, 0)], [(1, -1), (1, 1), (-1, 0)])]


def launch(directory, payload):
    result = subprocess.run([sys.executable, "-I", "-B", "-S", "learner.py"],
                            input=json.dumps(payload), text=True, stdout=subprocess.PIPE,
                            cwd=directory, check=True)
    return json.loads(result.stdout)


def run():
    start = perf_counter_ns()
    sample2, *training = map(sample, range(2, 6))
    data = [{**volume(g), "pairs": len(pairs), "stable": sum(s for _, _, s in pairs)}
            for g, _, pairs in (sample2, *training)]
    yield {"volumes": data}, {"label_wall_ns": perf_counter_ns()-start}
    with tempfile.TemporaryDirectory() as d:
        for path in (HERE/"learner.py", HERE.parent/"R03/synthesis.py"):
            shutil.copyfile(path, Path(d)/path.name)
        for i, name in enumerate(NAMES):
            observations = [rename(name, row) for row in training]
            _, _, pairs = rename(name, sample2)
            edges = [(x, y) for x, y, same in pairs if not same]
            exception, timing = launch(d, dict(mode="exception", edges=edges))
            yield dict(name=name, mode="exception", **exception), dict(name=name, mode="exception", **timing)
            for mode in ("guided", "random", "additive", "fixed"):
                payload = dict(mode=mode, observations=observations)
                if mode == "fixed":
                    payload.update(given=fixed(name))
                if mode == "random":
                    payload.update(seed=20270102+i)
                answer, timing = launch(d, payload)
                if mode == "random":
                    answer["seed"] = payload["seed"]
                yield dict(name=name, **answer), dict(name=name, mode=mode, **timing)
        # This count follows selection, never participating in it.
        result, timing = launch(d, dict(mode="diagnostic", observations=[
            rename(NAMES[0], row) for row in training]))
        yield dict(name=NAMES[0], **result), dict(name=NAMES[0], mode="diagnostic", **timing)


if __name__ == "__main__":
    for row, timing in run():
        print(json.dumps(row, sort_keys=True), flush=True)
        print(json.dumps(timing, sort_keys=True), file=sys.stderr, flush=True)
