# Review and rerun · 22 December 2026

E001-H, E015-A and E016 were rerun in a clean Python 3.12 environment with the stated package versions. E001-H matched byte for byte. All 4,536 E015 rows matched on every non-timing field. E016's fixed, mean-score and exclusion results matched; the random and previous-winner policies shifted by a few attempts, and random by one success.

Two exploratory checks were added after seeing the published results ([code](probe.py), [output](probe.txt)). Neither was preregistered.

**E001-H: weight size is enough to produce the headline saving.** Fresh networks take a median 41 steps and pretrained ones 24. A fresh network whose random weights are rescaled to the pretrained network's size, with no experience at all, takes 23. Mean paired saving is 19.3 steps against 17.2. This does not prove the pretrained networks work the same way, but the saving cannot be credited to learned experience until a weight-size control is beaten. Pretraining on an irrelevant input also saves 7 steps.

**E016: the comparison is too noisy to rank the strategies.** The 500 decisions for the fixed order contain 100 distinct ones, because its choice does not depend on the starting position. Resampling the 20 seeds, fixed minus pruning is +7 successes with an interval of −4 to +20. The two-point success threshold is also smaller than one test error on iris (3.3 points) and wine (2.8), so there it only accepts an exact tie. "No evidence that pruning helps" stands. "Fixed is better" does not.
