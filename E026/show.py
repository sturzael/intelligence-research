import json,collections,sys
T=json.load(open(sys.argv[1]))
for f in sys.argv[2:]:
    R=[json.loads(l) for l in open(f)]; print(f,len({r['theorem'] for r in R}),'theorems')
    for i,t in enumerate(T):
        v=[r for r in R if r['tool']==i]; c=collections.Counter(r['verdict'][:58] if not r['verdict'].startswith('failed') else 'failed' for r in v); print(f"  {t[:60]!r:64s} {sum(r['ms'] for r in v)/max(1,len(v)):6.0f} ms", dict(c.most_common(4)))
