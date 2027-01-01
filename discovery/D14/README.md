# Observation · Learning which count to carry forward

The learner receives pairs of programs that end in the same order at
size d. Its training label says whether the pair still matches on size
2d+2. It chooses integer weights from −2 through 2, assigning one to
each operation. It keeps a match when the two weighted totals agree.

For lengths 3–5 the three-operation search tried 125 counters against
3,764 pairs. All four perfect fits were scaled or sign-reversed versions
of the same rule. The chosen weights for L, R, S were **−1, +1, 0**.
Adding T, which performs two left rotations, and refitting on 7,551
pairs gave **−1, +1, 0, −2**. Two of 625 counters fit perfectly.
T costs two primitive moves in the bound. No models or external services
were called in scoring.

## Evaluation on larger rings

Errors count both keeping an unsafe match and discarding a stable one.
The label is the second-ring comparison. [D13](../D13/) establishes why
signed displacement exactly identifies persistent matches in this setting.

| Method | LRS errors / 1,083,347 | LRST errors / 3,690,015 |
|---|---:|---:|
| No counter | 47,489 | 375,470 |
| Token length | 296,992 | 2,071,160 |
| Count swaps | 650,214 | 2,090,401 |
| Count L tokens | 655,305 | 2,542,538 |
| Selected counter | 0 | 0 |

The program bounds d=6–8 were withheld. Shorter training programs used
reference rings of 8, 10 and 12 tiles. [Review and derivation](../representation/review.md).
Short programs recur
across sizes, and T aliases LL. These are exhaustive pair comparisons,
**not** millions of independent trials. Search over this family was
chosen because we had a candidate proof. We supplied the form of the
language and the task. The solver found coefficients inside it.
This does not demonstrate invention of a language from scratch.

[Protocol](protocol.md) · [Code](run.py) · [Records](raw.jsonl).
The fit record includes the histogram [training errors, number of
counters]. Test rows record false merges and false splits. The program
groups pairs by count differences to avoid redundant arithmetic.
