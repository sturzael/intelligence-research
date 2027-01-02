# E024 and E025 verification · 2 January 2027

Reviewed the [locked revision](https://github.com/sturzael/intelligence-research/tree/a187081b6c7e48a223079ae42fddbdc181165045)
in a separate checkout. US$0, no scored runs, no changes to the source branch.

**Observation.** The second E025 prediction compares two slightly different
amounts of practice. [The protocol](https://github.com/sturzael/intelligence-research/blob/a187081b6c7e48a223079ae42fddbdc181165045/E025/protocol.md)
sets 1,075,200 solver tests per line for these methods. The implementation
rounds to whole batches. Search 1000 receives 1.29% less practice than
Search 10. The direction or magnitude of any effect on results is unknown.

| Method | Tests per line | Difference |
|---|---:|---:|
| Solver 0.05, Look 1, Look 10, Own 16/10, Search 10 | 1,075,200 | 0 |
| Search 1000 | 1,061,280 | −13,920 |
| Look 300 | 1,093,120 | +17,920 |

[The counter](audit.py) runs the scheduling functions in E025/arms.py with
a substitute for solver calls. Each generation in E025/loop.c compares
parent and child. A final test costs one evaluation per draw.
Search 1000 fits 33 batches of 16 × 2,010. Look 300 rounds to 14 rounds
of 128 × 610. Look 300 is a secondary comparison. Predictions one and
three have matched counts. These are training counts, excluding tuning
and evaluation. Preserve the locked run and disclose the actual budgets.
Any matched-budget rerun needs its own protocol.

**Checks.** [Recorded output](verification.txt) covers all three E024
Lean files, its five small enumerations and the E025 pilot checks.
The exact score routine differed from the slow count by at most 1.8e−7.
Splitting 100 generations at 37 and 90 gave the same in-memory result.
This does not test recovery after a process exits. E025/run.py writes
its result after a whole arm completes. The plan marks E025 running.
This revision contains no final scores or evidence of a live process.

[The name check](counts.txt) found 571 practice and 579 exam names
with zero overlap across the 13 scored families. No line trained on
its own kin group in the assignment. Different names can still have
identical sets of successful proofs. We used the saved theorem table
without regenerating its Lean proofs.

## Reproduce

From the research log branch with the pinned revision fetched, use
Python 3.12, NumPy, GCC with OpenMP and Lean 4.24.0. Run in Bash.

```bash
set -eo pipefail
work=$(mktemp -d)
git archive a187081b6c7e48a223079ae42fddbdc181165045 E024 E025 | tar -x -C "$work"
for proof in Watch Luck Gate; do lean "$work/E024/$proof.lean"; done
python3 -B "$work/E024/check.py"
python3 -B "$work/E025/check.py"
python3 -B reviews/2027-01-02/audit.py "$work/E025" | diff -u reviews/2027-01-02/counts.txt -
```

Throughput varies by machine. No experiment is launched by this audit.
