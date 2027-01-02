"""One-phase lemmas for every maximal chain. usage: lemmas.py d nlist modes [threads] [timeout s]"""
import subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from drive import chains
d = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2].split(',')]; modes = sys.argv[3].split(','); W = int(sys.argv[4]) if len(sys.argv) > 4 else 1; T = float(sys.argv[5]) if len(sys.argv) > 5 else 600
def run(a):
    try: r = subprocess.run(['./search'] + [str(x) for x in a] + ['lemma', 'quiet'], capture_output=True, text=True, timeout=T); return a, r.returncode, r.stdout + r.stderr
    except subprocess.TimeoutExpired: return a, 9, 'TIMEOUT ' + ' '.join(map(str, a)) + '\n'
jobs = [(d, d + 1, n, 'all', c, *m.split('+')) for m in modes for n in ns for c in chains(d, m)]; bad = 0
with ThreadPoolExecutor(W) as ex:
    for a, rc, o in ex.map(run, jobs): bad += rc != 0; print(o.rstrip(), flush=True)
print(f'd={d} n={ns} modes={modes}: {len(jobs)} runs, {bad} not fine', flush=True)
