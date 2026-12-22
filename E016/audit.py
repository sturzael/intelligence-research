import csv,collections
from run import simulate,methods
data=list(csv.DictReader(open('benchmark.csv')))
for r in data:
 r['seed']=int(r['seed'])
 for k in ['validation','test','fit_cpu','test_cpu']:r[k]=float(r[k])
assert len(data)==800
rows=list(csv.DictReader(open('trajectories.csv')))
assert len(rows)==7500
for scenario in ['main','reverse','no_stop']:
 s=[r for r in rows if r['scenario']==scenario and r['policy']=='prune']
 print(scenario,'pruned cases',sum(bool(r['removed']) for r in s),'shift losses',sum(int(r['miss']) for r in s if int(r['round'])>1))
 for d in sorted(set(r['dataset'] for r in s)):
  sub=[r for r in s if r['dataset']==d]
  print(d,sum(int(r['success']) for r in sub),sum(int(r['eliminated']) for r in sub))
# Test scores are flipped. Query traces and choices must remain invariant.
for r in data:r['test']=1-r['test']
import tempfile,os
with tempfile.TemporaryDirectory() as tmp:
 os.chdir(tmp)
 new=simulate(data)
 assert all(all(a[k]==str(b[k]) for k in ['scenario','seed','rotation','policy','round','tried','removed','choice']) for a,b in zip(rows,new,strict=True))
print('Score flip passed')
