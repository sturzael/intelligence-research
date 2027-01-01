"""No fitting. The loader reads frozen winners and tests both regimes."""
import json
import resource
import sys

from fit import HERE, models
from samples import simulate, first_split
from scoring import score
from solver import clashes


def heldout(row, g):
    selected = models(row)
    cells, info, timing = simulate(g, row["extra"])
    result, deploy = score(g, cells, info, selected)
    diag = clashes(g, cells)
    diag["first_difference"] = first_split(g, diag["merge"], info["through"])
    return (dict(**info, extra=row["extra"], diagnosis=diag, **result),
            dict(**timing, g=g, extra=row["extra"], tag_ns=deploy,
                 process_peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))


if __name__ == "__main__":
    for frozen in map(json.loads, (HERE/"fit.jsonl").read_text().splitlines()):
        for gap in (6, 7, 8):
            raw, clock = heldout(frozen, gap)
            print(json.dumps(raw, sort_keys=True), flush=True)
            print(json.dumps(clock, sort_keys=True), file=sys.stderr, flush=True)
