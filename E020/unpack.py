#!/usr/bin/env python3
"""Turns shifts.jsonl.gz back into the folders score.py reads.  python3 -I unpack.py NEW_DIR"""
import gzip, json, sys
from pathlib import Path
out = Path(sys.argv[1]); out.mkdir(parents=True)
for line in gzip.open(Path(__file__).resolve().parent / "shifts.jsonl.gz", "rt"):
    r = json.loads(line); d = out / f"{r['model']}_{r['arm']}_w{r['world']}_c{r['chain']}"; d.mkdir(exist_ok=True); (d / f"shift{r['shift']}.json").write_text(line)
