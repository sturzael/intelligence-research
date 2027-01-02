#!/usr/bin/env python3
"""Turns workers.jsonl.gz back into the folders score.py and explore.py read.  python3 -I unpack.py NEW_DIR"""
import gzip, json, sys
from pathlib import Path
out = Path(sys.argv[1]); out.mkdir(parents=True)
for line in gzip.open(Path(__file__).resolve().parent / "workers.jsonl.gz", "rt"):
    f = out / f"{json.loads(line)['name']}.json"; f.parent.mkdir(exist_ok=True); f.write_text(line)
