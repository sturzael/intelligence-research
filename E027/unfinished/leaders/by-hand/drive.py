"""Runs search for every maximal chain of guards. usage: drive.py d N nlist modes queries  -> one line per run, plus any counterexample."""
import subprocess, sys
from concurrent.futures import ThreadPoolExecutor
def chains(d, mode):
    """Maximal totally ordered sets of guards with shares over d (rules R2, R4, R8; smor needs an even numerator)."""
    if d == 1: return ['any0']
    out = []
    for p, step in ([('mts', 1)] if 'ts' in mode else [('min', 1), ('mst', 2)]):
        seen = set()
        for i in range(1, d):
            for j in range(i, d):
                mid = [k for k in range(i, j + 1) if k % step == 0 and k > 0]
                if not mid: continue
                lo, hi = mid[0], mid[-1]
                if (lo, hi) in seen: continue
                seen.add((lo, hi)); out.append(','.join([f'any{k}' for k in range(lo + 1)] + [f'{p}{k}' for k in mid] + [f'all{k}' for k in range(hi, d)]))
    return out
def run(a):
    r = subprocess.run(['./search'] + [str(x) for x in a] + ['quiet'], capture_output=True, text=True); return a, r.returncode, r.stdout + r.stderr
if __name__ == '__main__':
    d, N = int(sys.argv[1]), int(sys.argv[2]); ns = [int(x) for x in sys.argv[3].split(',')]; modes = sys.argv[4].split(','); qs = sys.argv[5].split(','); extra = sys.argv[6:]
    jobs = [(d, N, n, q, c) + tuple(x for x in m.split('+') if x != 'core') + tuple(extra) for m in modes for n in ns for q in qs for c in chains(d, m)]
    bad = 0; inc = 0
    with ThreadPoolExecutor(1) as ex:
        for a, rc, o in ex.map(run, jobs):
            if rc == 1: bad += 1; print(o.rstrip(), flush=True)
            elif rc: print('ERROR', a, rc, o)
            if 'INCOMPLETE' in o: inc += 1; print(o)
    print(f'd={d} N={N} n={ns} modes={modes} queries={qs} extra={extra}: {len(jobs)} runs, {bad} counterexamples, {inc} incomplete', flush=True)
