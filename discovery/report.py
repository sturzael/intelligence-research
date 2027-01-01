"""Print the language pilot totals from saved records."""
import json
from pathlib import Path
from statistics import median


def rows(name):
    return [json.loads(line) for line in (Path(__file__).parent/name/'raw.jsonl').read_text().splitlines()]


for n in (5, 6, 7):
    data = [r for r in rows('D10') if r['n'] == n]
    print('size', n, 'sweep costs', data[0]['sweep_cost'], sum(r['sweep_cost'] for r in data[1:]))
    for key in ('effort', 'compiled', 'words'):
        print(key, [(r['selected'], r['vocabulary'],round(r[key]/r['targets'], 3))
                    for r in data if r['selected']], 'median', median(r[key]/r['targets'] for r in data[1:]))
for group in ('hard', 'broad'):
    data = [r['trials'] for r in rows('D11') if r['group'] == group]
    for k in data[0]:
        print(group, k, sum(d[k][0] is not None for d in data), sum(d[k][1] for d in data)/len(data))
for row in rows('D12'):
    if 'group' in row:
        trials = row['trials']
        print(row['method'], row['group'], sum(t[1] is not None for t in trials), '/', len(trials))
    else:
        print(row['n'], row['method'], 'missing', row['missing'], 'longer', row['wrong'],
              'sweep + calibration', row['used'] + row['calibration'])

for d in range(3, 9):
    data = [r for r in rows('D13') if r['d'] == d]
    print('D13', d, 'first zero breaks:',
          {k: min(r['n'] for r in data if r[k]['broken'] == 0) for k in ('plain', 'counter')})
for r in rows('D14'):
    if 'chosen' in r:
        print('D14', r['alphabet'], r['chosen'])
    else:
        print('D14', r['alphabet'], r['d'], r['pairs'], r['errors']['learned'])
tested = [r for r in rows('D15') if r['n'] > r['d']]
print('D15 false merges above d', {k: sum(r[k]['errors'] for r in tested)
                                    for k in ('plain', 'parity', 'sign')})
for method in sorted({r['method'] for r in rows('D16')}):
    data = [r for r in rows('D16') if r['method'] == method]
    print('D16', method, {k: sum(r[k] for r in data) for k in
          ('attempted', 'dictionary_moves', 'fit_moves', 'missing', 'longer', 'lookups', 'compilation')})
