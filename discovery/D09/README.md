# D09 · Observation: the one strict win disappeared

Queries per 192 scored labels. All answers were exact. Lower is better.

| Family | Recent costs | Cache first | Update | Cache | Bits |
|---|---:|---:|---:|---:|---:|
| Linear switch | 232 | 384 | 232 | 384 | 576 |
| Square switch | 392 | 384 | 568 | 384 | 576 |
| Changing blocks | 420 | 768 | 412 | 768 | 576 |
| Drift | 608 | 744 | 672 | 744 | 576 |

All 128 consecutive scored returns in drift changed label. Memory rose
from 360 to 744 queries. The selector beat memory but lost to three bits
by 32 queries. In square its eight-query lead became an eight-query loss.
Changing order alone altered the ranking. The selector had zero strict
wins and one tie for best. This does not imply it always loses.

Training adds 96 queries to each selector total. It evaluated 808, 6968,
3328 and 3888 affine candidates including training. Run
`python -B discovery/D09/run.py` for all totals using the [D08 format](../D08/).
The D08 runner now accepts optional shifts. Its original raw output
replays unchanged. This follow-up still uses periodic, synthetic sequences.
