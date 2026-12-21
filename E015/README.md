# E015-A · After the message disappears

**Close this implementation.** The comparison lesson failed the prespecified screen on digits. An untrained pixel representation and ridge readout used fewer labelled examples. It is possible that over-specialisation to source digits, lost information or this teaching method explains the result. There is no basis for a general claim against machine communication.

| Learner | Mean labels per class to reach 85% | Accuracy at 2 per class | Accuracy at 32 per class |
|---|---:|---:|---:|
| Pixel ridge, selected on validation | 2.19 | 93.89% | 98.83% |
| Existing network without lesson | 2.74 | 90.33% | 97.97% |
| Conventional distillation | 2.97 | 90.06% | 98.10% |
| Teacher comparisons | 3.10 | 89.26% | 98.03% |
| Fixed comparisons | 3.10 | 89.28% | 97.98% |
| Shuffled comparisons | 3.01 | 89.98% | 97.98% |

One teacher, a separately initialised receiver, 24 paired seeds, six held-out digit pairs, nine arms and three test conditions. Reversed labels are a symmetry check. Permuted pixels are a limited shift control. The 144 paired cases share the same four target classes. The comparison route used 0.90 more labels per class than the validation winner (paired seed bootstrap interval 0.58 to 1.26). Its difference versus no lesson was less clear (0.36 more, interval −0.08 to 0.82). No arm missed 85% by the last budget. At the old task the comparison learner scored 99.28%, versus 99.80% with no lesson.

109 of 144 comparison trials already passed at the first positive budget. Exploratory 95% and 97% checks also favoured pixels. At 95%, capped mean labels were 12.03 versus 6.04 with 14 versus zero misses. Those checks reuse the same data. No independent replication or new domain was used.

## Audit

The target readout sees only frozen features. The original teacher and its message are not inputs to that readout. Frozen discard equalled no lesson. All 4,536 validation and test rows matched on all non-timing fields on a second execution. This checks repeatability with identical seeds.

The reported CPU clock covered about 5.39 seconds on the first run, excluding interpreter setup and data loading. Per-arm preparation time includes reused stages. Do not sum repeated row costs. Target labels are the primary screen. Full historical labelling costs, human time and cross-domain break-even were not measured. As a result this is a partial test of the parent plan. There is no positive result to advance to a full cost trial.

Use Python 3.12, NumPy 2.3.5, SciPy 1.17 and scikit-learn 1.8. In a disposable copy, run `python run.py` then `python checks.py`. The first script overwrites the CSV and JSON. [Protocol](protocol.md) · [All results](rows.csv) · [Summary](summary.json) · [Experiment](run.py) · [Threshold checks](checks.py)
