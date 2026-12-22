# E016-A · Can past failures safely remove experiments?

21 December 2026 · Exploratory offline feasibility study

**Retire this pruning rule.** A fixed order was cheaper and more successful on the primary panel. This tests selecting classifiers, not research acceleration. No evidence for a 20% saving.

| Method | Attempts | Charged | Within 2 points of best | Missed exact best after first round | CPU seconds |
|---|---:|---:|---:|---:|---:|
| Fixed | 1715 | 2630 | 260/500 | 300/400 | 10.64 |
| Random | 1769 | 2715 | 247/500 | 292/400 | 15.02 |
| Previous winners | 1713 | 2649 | 257/500 | 299/400 | 11.53 |
| Mean score | 1725 | 2675 | 253/500 | 300/400 | 11.36 |
| Mean score with exclusions | 1724 | 2674 | 253/500 | 300/400 | 11.37 |

Five datasets × 20 seeds × five starting positions per strategy. These 500 decisions reuse only 100 splits and five datasets. No population inference. Every task after the first switched datasets. Each simulated policy paid for the trials it tried plus final evaluation and decision overhead. CPU figures project reuse of measured times, not separately timed complete training runs. The reference table cost 8.81 CPU seconds. No time cap violations. Failures charge eight trials. Early stopping often hid the effect of exclusions. Pruning fired in 15 decisions and saved only one attempt over mean ranking.

Reversing the order gave 255/500 successes for pruning and 260/500 for fixed. Disabling early stopping reduced attempts from 4,000 to 3,540 with pruning (11.5%), or 6.28% saved after the failure charge. Success rose from 250 to 255. Pruning removed all exact winners in 15 cases, 10 on one dataset. Only eight cases had a following round and four then succeeded on another dataset. This does not measure recovery on the original problem. Under this setting final exact misses fell from 268 to 264 after round one. Excluding winners and selecting wrong among available candidates are different errors.

The selector saw only queried validation scores. Reversing hidden test scores left all 7,500 selection traces unchanged. Nearest centroid emitted 20 zero within-class variance warnings, retained in warnings.log. First candidate and stopping order matter. Raw scores across datasets of different difficulty are not directly comparable. The data do not isolate a causal effect of keeping failure records in general.

## Reproduction

Python 3.12, NumPy 2.3.5 and scikit-learn 1.8.0. Run in a fresh copy. Run python run.py to regenerate the two CSVs and print the report, then python audit.py to check counts and score isolation. Protocol recorded before scoring. Audit is post-hoc. Method indices follow the list in run.py. The independent dataset count is too low for confirmation. No paid model calls.

## E017 proposal

At equal fit budgets, does repeating validation of a promising candidate beat spending every trial on another candidate? Compare more candidates, repeated splits and a simple fixed shortlist. Freeze order, use untouched outer test data, and separate selection error from failure to try a good candidate. Repeat on unseen dataset families before any general claim. Motivation is the descriptive 260 versus 250 successes for fixed early stop versus exhaustive validation selection. This does not establish why they differed.

Prior art: https://jmlr.org/beta/papers/v23/21-0992.html
