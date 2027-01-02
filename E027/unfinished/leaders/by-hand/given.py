"""One-phase lemmas for random phases, for d where "all phases" is too slow, or for n < d.
usage: given.py d nlist modes phases_per_chain seed [soft]     soft: leave out phases in which a conv round is directly followed by a positive share"""
import random, re, subprocess, sys, time
from drive import chains
from crosscheck import rphase

def share(t): return max(int(g[3]) for g in t.rstrip('!').split(':')[1].split(','))
def hard(line):
    """is a conv round directly followed by a round with a positive share?"""
    a, b, c = line.index('I['), line.index('] D['), line.rindex(']'); h = line[:a].split(); I = [t for t in line[a+2:b].split() if ':' in t]; D = [t for t in line[b+4:c].split() if ':' in t]
    joint = h[-1] != 'P'; stem = [t for t in h if ':' in t]; paths = [I, D]; seqs = [stem + p for p in paths]
    return any(s[i][0] == 'C' and share(s[i+1]) > 0 for s in seqs for i in range(len(s) - 1))

if __name__ == '__main__':
    d = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2].split(',')]; modes = sys.argv[3].split(','); K = int(sys.argv[4]); rng = random.Random(int(sys.argv[5])); soft = 'soft' in sys.argv; runs = bad = tot = 0; t0 = time.time()
    for m in modes:
        for n in ns:
            kept = S = out = A = 0
            for ch in chains(d, m):
                ph = {rphase(rng, d, ch.split(','), 'lead' in m, 'ts' in m, 'rand' in m, 2) for _ in range(K)}
                if soft: ph = {p for p in ph if not hard(p)}
                a = ['./search', str(d), str(d + 1), str(n), 'all', ch, 'lemma', 'given', 'quiet'] + m.split('+')
                if 'rand' in m and rng.random() < .6: a.append('lt=' + ''.join(rng.choice('01') for _ in range((d + 1) ** 2)))
                r = subprocess.run(a, input='\n'.join(ph) + '\n', capture_output=True, text=True); runs += 1; tot += len(ph)
                x = re.search(r'lemmas hold .*: (\d+) phases, .* S: (\d+) large outcomes \((\d+) by contradiction\), A: (\d+) ', r.stdout)
                if r.returncode or not x or 'INCOMPLETE' in r.stdout: bad += 1; print('NOT FINE', a, r.stdout[:1500], r.stderr[:300], flush=True)
                else: kept += int(x[1]); S += int(x[2]); out += int(x[3]); A += int(x[4])
            print(f'd={d} n={n} {m}{" soft" if soft else ""}: {kept} different phases, {S} STAY cases ({out} by OUT), {A} DEC cases; so far {runs} runs, {bad} not fine, {time.time() - t0:.0f}s', flush=True)
