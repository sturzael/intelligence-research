# The old counters knew enough

The previous learner threw away the magnitudes of its two counters. On five larger tasks that decision cost it **62,778,967 valid matches**. We kept its counters, supplied the swap distance and asked a small program to choose two yes/no questions about the numbers.

The first formula it selected kept every valid match and caught every bad one. [Lean verifies the selected formula](../../proofs/Readout.lean) for this whole family of puzzles, including sizes we never tested.

[Protocol frozen before scoring](https://github.com/sturzael/intelligence-research/commit/71ac376db8be8984aa065c6ed0b8a1fcdea24313) · [Fits frozen before transfer](https://github.com/sturzael/intelligence-research/commit/191e5f5709a83cff3107e48a0d354658dd7d1920) · [Raw comparisons](raw.jsonl) · [Proof guide](../../proofs/)

## What the program chose

Start with 2g distinct tiles, g ≥ 3. Each program has at most g+1 moves. L and R rotate one step. X swaps positions 0 and g. On every larger ring the swap distance **stays g**. Use a single test of the final ordering and compare a two-bit tag computed separately for each program.

Start a and b at zero. L adds one to a and subtracts one from b. R does the reverse. X leaves a alone and negates b. These are the [R02 counters](../R02/). Here is the selected readout in full.

```python
def tag(a, b, g):
    return a < 0, (a == b or (a < g and b < g))
```

The search saw pairs marked “keep together” or “separate”. It never saw target bit values, exchange sites or a reference implementation of the tag. The researchers knew an earlier proof. We chose the puzzle, the counters, the size input and the grammar of comparisons. The search selected the formula. A separate AI-assisted proof established why it works.

## Why the size matters

Both rows below present **the same two readings**, (0, 4) and (0, −4), to the final comparison. Each pair agrees on its own starting ring.

| Starting ring | First program | Second program | Required decision |
|---|---|---|---|
| 8 tiles, g=4 | LLXRR | RRXLL | Separate. The same opposite swap on eight tiles becomes two different swaps on nine. |
| 10 tiles, g=5 | XLLXRR | LLXRRX | Keep together. These programs perform the same two disjoint swaps in opposite orders. |

A readout of a and b alone would have to give the same pair of readings two contradictory answers. Even an unlimited output alphabet cannot fix that. [Context.distinct_context](../../proofs/Context.lean) extends this conflict to every even gap of at least four and every larger gap. A finite set of size codes cannot cover the infinite family with these fixed registers. The final **output** still needs just two bits for each known g. This distinction concerns the inputs available to the rule and the size of its answer.

## Evidence

**Mathematical result.** Conditional on matching starting orders, equality of the frozen tags is equivalent to equality at every larger size. The existing [four-tag lower bound](../../proofs/Opposite.lean) establishes optimality under this comparison model. At g=2 the minimum is six values and this formula is outside its proved domain.

**Observation.** Training on gaps 3, 4 and 5 used 22,408 pairs, of which 267 had to separate. The fitting interface compressed repeated inputs to 133 distinct register/size triples with 61 equality and 85 inequality constraints. Removing g created one conflicting constraint. Removing b created 15. Both reduced searches stopped at their contradictions.

The search considered 201,744 single-bit expressions through three comparisons per bit. Deduplication and consistency checks left 3,764 candidate bits. It checked 100,963 bit pairs through four comparisons total. Sixty-two minimum-cost representatives fit. The protocol chose the first before testing. This search counts retained training truth tables, not every syntactic variant or all possible algorithms.

| Held-out gap | Pairs | Must separate | Old three-bit false splits | Selected two-bit errors |
|---:|---:|---:|---:|---:|
| 6 | 134,923 | 121 | 7,167 | 0 |
| 7 | 968,898 | 137 | 72,413 | 0 |
| 8 | 7,063,942 | 153 | 687,886 | 0 |
| 9 | 52,222,279 | 169 | 6,270,512 | 0 |
| 10 | 390,791,952 | 185 | 55,740,989 | 0 |
| **All** | **451,181,994** | **765** | **62,778,967** | **0** |

An unsafe merge keeps a pair that eventually separates. A false split rejects a valid match. Only 765 pairs were unsafe. A rule accepting everything would have extremely high accuracy and miss all 765. We require zero mistakes in each direction.

| Method | Unsafe merges | False splits |
|---|---:|---:|
| Sign of a | 45 | 0 |
| Entire a | 45 | 0 |
| Both integers compared for equality | 0 | 76,737,947 |
| R02 signs | 0 | 62,778,967 |
| R03 first two-bit formula | 0 | 0 |

58 of 62 representatives passed all five tasks. Candidates at zero-based indices 28 and 46 each made 5,342,883 false splits. Indices 29 and 50 each made 5,376,812. All four failed already at g=6. We proved the primary formula only. Perfect training alone cannot certify transfer.

Of the total pairs, 451,086,766 included a program longer than any in training. Those contained 762 of the 765 unsafe cases. Gaps 6 and 7 were familiar to the investigators from R02. Gaps 8–10 extended its grid. The pairs are exhaustive within each task, highly dependent and counted by multiplicity.

## Cost and reproduction

Training data generation used 1,578 word instances, 12,018 simulations and 62,163 primitive applications. Transfer used 396,938 word instances, 4,969,930 simulations and 50,058,831 primitive applications. These counts omit the fitting search, grouping, counter arithmetic and verification. No timing claim, statistical independence claim or historical priority claim follows. The grids used local CPU, no model calls, no randomness and US$0 incremental spend.

Run from the repository root with Python 3.12 and Lean 4.24.0.

```sh
python3 -B discovery/representation/verify.py
```

For just the R03 Python checks, use `python3 -B discovery/representation/experiments/R03/check.py`. [Data generation](data.py), [constraint construction](train.py), [formula search](synthesis.py), [frozen formulas](fit.jsonl), [transfer](transfer.py) and [verification](check.py) are separate. The verifier replays both records byte for byte, reads the second counter backwards, executes swaps with a stationary circle and independently checks every candidate against the previous analytic theorem. Lean checks the mathematical formula transcribed from the frozen winner. It does not verify the Python search.

## The next question

Could the learner find both counter updates as well as the final questions? [The plan](../../../../PLAN.md) sets a harder challenge and an explicit failure condition. The g=2 exception stays a negative control.
