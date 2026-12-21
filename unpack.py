"""Restore all research records to a fresh directory. No experiment is executed."""
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parent
dest=Path(sys.argv[1] if len(sys.argv)>1 else 'restored').resolve()
dest.mkdir(exist_ok=False,parents=True)
for pack in sorted((root/'evidence').glob('*.json')):
    for name,src in json.loads(pack.read_text()).items():
        path=(dest/name).resolve()
        if dest not in path.parents: raise ValueError(name)
        path.parent.mkdir(exist_ok=True,parents=True)
        with path.open('xb') as f: f.write(src.encode())
    print('Restored',pack.stem)
