"""Run from any directory. Existing evidence is read only."""
from pathlib import Path
import json
import runpy
import subprocess
import sys

root = Path(__file__).resolve().parent
for proof in sorted(root.glob('*.lean')):
    subprocess.run(['lean', str(proof)], check=True)
for script in sorted(root.glob('D??/run.py')):
    raw = script.with_name('raw.jsonl')
    rows = list(runpy.run_path(str(script))['run']())
    data = ''.join(json.dumps(x, sort_keys=True)+'\n' for x in rows)
    if sys.argv[1:] == ['--record']:
        with raw.open('x') as out:
            out.write(data)
    elif raw.read_text() != data:
        raise SystemExit(f'{raw} differs')
    print(script.parent.name, len(rows))
