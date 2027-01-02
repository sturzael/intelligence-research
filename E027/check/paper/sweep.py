"""Run ./closure over all maximal chains. Usage: sweep.py mode limit d lo hi [d lo hi ...]; appends to sweep.log"""
import subprocess, sys, time
from chains import chains
mode, limit = sys.argv[1], int(sys.argv[2])
trip = list(map(int, sys.argv[3:]))
for d, lo, hi in zip(trip[::3], trip[1::3], trip[2::3]):
    for ch in chains(d):
        t = time.time()
        try:
            r = subprocess.run(['./closure', str(d), str(lo), str(hi), mode] + ch, capture_output=True, text=True, timeout=limit)
            v = ['POSSIBLE' in l for l in r.stdout.splitlines()]
            assert len(v) == 3, r.stdout + r.stderr
            size = r.stderr.split('different phases:')[1].strip()
            line = f'd={d} {lo} vs {hi} {mode}: disagree {"FOUND" if v[0] else "no"}, wait {"FOUND" if v[1] else "no"}, wait alone {"FOUND" if v[2] else "no"} | phases {size} | {" ".join(ch)} | {time.time()-t:.1f}s'
        except subprocess.TimeoutExpired:
            line = f'd={d} {lo} vs {hi} {mode}: TIMEOUT {limit}s | {" ".join(ch)}'
        print(line, flush=True)
        open('sweep.log', 'a').write(line + '\n')
