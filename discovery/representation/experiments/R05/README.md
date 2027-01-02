# One more move changes what a learner needs to remember

We gave the [R04 learner](../R04/) one more move per program. It found two different problems. On six tiles, even a perfect pair of yes/no questions has too few answers. On eight tiles, the old counters can lose a distinction before the questions are asked.

The learner kept the old rule when the limit stayed the same. When the limit changed it selected a new test. **Lean verified the test for every allowed gap**, including gaps no run saw. A fresh search with the same expanded menu found exactly the same rule. The evidence for the importance of the new features is stronger than the evidence for the search strategy.

[Protocol before scoring](https://github.com/sturzael/intelligence-research/commit/8500029a82ba2c1bbd76fcafec37b4bb12de83af) · [Selections before transfer](https://github.com/sturzael/intelligence-research/commit/769e51051785e3026a444791e7b62ab9c23cc811) · [Training records](fit.jsonl) · [Held-out records](raw.jsonl) · [Lean guide](../../proofs/)

## The problem in two lines

Start with 2g distinct tiles, g ≥ 3. L and R rotate one place. X swaps positions 0 and g. Each program may use at most g+2 moves. The gap stays fixed when the ring grows.

Given that two programs produce the same order on the starting ring, will they still agree on **every** larger ring? Compute a tag for each program separately. Require equal tags in addition to the matching starting order.

| Program | On ABCDEFGH | On ABCDEFGHI | Old counters (a,b) |
|---|---|---|---|
| LLXLLX | AFCHEBGD | IFCHEABGD | (4,0) |
| XLLXLL | AFCHEBGD | AFCHIEBGD | (4,0) |

Any readout of these two readings and g has to accept the pair. Giving that readout more bits cannot help. The [diagnosis](solver.py) finds this collision directly from required separations. At g=6 and 8 the held-out data contain the same pattern with longer runs of L. We observed no reading contradiction at g=3, 5 or 7.

## The program it selected

Set a to the number of left turns minus right turns. Count from zero. When reading an X let i be the signed number of turns up to that point. The third question is whether **an odd number of exchanges occurred with 2i greater than the final a**.

```python
def tag(word):
    a = sum((op == "L") - (op == "R") for op in word)
    i, odd = 0, False
    for op in word:
        if op == "L":
            i += 1
        elif op == "R":
            i -= 1
        elif 2*i > a:
            odd = not odd
    return a >= 2, a >= -1, odd
```

For LLXLLX the exchange addresses are 2 and 4. Only 4 is strictly above half of 4. For XLLXLL they are 0 and 2. Neither qualifies. The new third bit distinguishes the programs. This version makes a preliminary count and then scans the word again. Its three output bits have six possible combinations. Working memory and the starting order are separate costs.

We designed the [menu](protocol.md) of comparisons and parity tests on prefixes. The learner selected all three questions from 662 candidates, including the token to watch, what to compare and where to put the thresholds. The formula never reads g. The **theorem** still assumes a particular relationship between starting size, gap and length.

## What is proved

[Repair.exact_tag](../../proofs/Repair.lean) proves both directions for the chosen formula. After seeing it we derived smaller codes and proved the exact minimum number of possible tag values. The table concerns individually computed tags compared for equality, conditional on the starting match.

| Starting tiles | Gap | Moves per word | Minimum tag values | Fixed-width bits | Proof of both bounds |
|---|---|---|---:|---:|---|
| 6 | 3 | ≤5 | 6 | 3 | [Small](../../proofs/Small.lean) |
| 8 | 4 | ≤6 | 5 | 3 | [Small](../../proofs/Small.lean) |
| Every even size ≥10 | g ≥5 | ≤g+2 | 4 | 2 | [Large](../../proofs/Large.lean) |

On six tiles LLX, LXRXR, RRRRX, RXLLL, RXRRR and XRRXL agree. On seven tiles all six differ. The analogous five-word certificate at g=4 is in the training record. To use five values there, the proof reassigns the sixth value to one guaranteed unused in the same starting order. For g ≥ 5 the first bit simply asks if a is negative. The second is the learned parity with its answer inverted exactly when a is zero. These compressions are **post hoc mathematics**.

The failure of the old architecture goes beyond the search budget. [AffineLimit.impossible](../../proofs/AffineLimit.lean) exhibits eight pairs on eight tiles. For any two independent integer counters, each updated on a token by x ← m x + c with m in {−1,0,1}, at least one pair is indistinguishable to both counters. This holds even with arbitrary integer starting values, arbitrary integer offsets per token and an unrestricted final function. The eight pairs agree at eight tiles and differ at nine. The proof treats the constants symbolically. It does not cover cross-coupled updates, more general multipliers or extra observations.

## What happened on unseen programs

Training used gaps 3–5, with 161,430 challenge comparisons, 4,873 of which had to separate. Both the diagnosis procedure and the cold search froze the formula above. The original R04 search rejected all 62,128 normalised counter pairs on direct conflicts. That arm supplied no predictions in the challenge. The other arms used identical training labels.

| Held-out gap | Pairs | Must separate | Pairs using the extra move | Of those, must separate | Old unsafe merges | Old false splits | Repair errors |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 971,580 | 2,819 | 836,657 | 2,698 | 128 | 215 | 0 |
| 7 | 7,067,347 | 3,558 | 6,098,449 | 3,421 | 167 | 478 | 0 |
| 8 | 52,226,492 | 4,382 | 45,162,550 | 4,229 | 214 | 1,146 | 0 |
| **Total** | **60,265,419** | **10,759** | **52,097,656** | **10,348** | **509** | **1,839** | **0** |

The repair and cold restart caught all 10,759 unsafe pairs and kept all 60,254,660 valid matches. Every old error involved an extra move. On the unchanged regime, the learner retained the rule. All arms made zero errors over 8,167,763 comparisons. The new formula also preserved these old decisions within the challenge. The comparisons are dependent counts from classes, not independent trials. Gaps 6–8 were familiar in shorter tasks. The new length was held out at those gaps.

## Cost and controls

[Training timings](fit-timing.jsonl) · [Transfer timings](transfer-timing.jsonl). Local Python 3.12.16, deterministic, no seeds or paid services. Generation used the whole [proved horizon](../../proofs/Horizon.lean) per word. We timed generating the starting orders, computing the future partitions, fitting and producing tags separately. These measurements exclude final pair tallying, verification and proof development.

| Challenge phase | Work | Measured seconds |
|---|---|---:|
| Training labels | 4,737 starts and 40,812 future simulations, 280,503 total moves | 0.063 |
| Diagnose then fit | 3,135,894 candidate evaluations, 15,649,200 prefix steps, 1,740 cover visits | 1.368 |
| Cold expanded search | Same candidate work, 1,950 cover visits | 1.374 |
| R04 restart | 1,154,208 prefix updates, 1,715,296 individual mask checks, no fit | 0.682 |
| Shared held-out starts | 127,938 words, 1,166,220 moves | 0.213 |
| Repaired tag | 2,332,440 letter steps | 0.254 |
| Cold tag | Identical code, 2,332,440 letter steps | 0.231 |
| Direct future orders | 1,486,050 simulations, 13,596,057 moves | 2.327 |

The diagnosis skipped two insufficient widths, saving 210 recursive calls. It still evaluated every candidate. Its measured training plus tag generation cost including training labels was about 1.685 s, versus 1.668 s for the expanded restart, before shared starts. Their small timing difference changes direction across phases. The direct reference used the full safe range without early exit. We did not compare with the fastest possible direct test. On the original regime the keep decision cost 0.0012 s, versus 0.421 s for the cold search. Peak parent RSS reached 34,580 KiB during fitting and 40,168 KiB during transfer. The R04 child reported up to 71,264 KiB. The peaks are process-wide. The repeated arms share generated labels.

## After the experiment

**The direct comparison got cheaper.** A [later theorem](../../proofs/LocalGate.md) shows that the last ring in each range is enough by itself. This would reduce the challenge reference from 1,486,050 to 127,938 future simulations, or 1,166,220 instruction visits. The selected two-pass tag used 2,332,440 visits. A simulation and a tag update have different costs. The original timing table cannot establish a speed advantage over this stronger reference. The [direct line method](../../local_gate.py) is another exact baseline with a larger output record. Neither method needs training.

We derived a [one-pass checker](../../online.py) that meets the sharp output bounds. [Lean](../../proofs/Online.lean) verifies its mathematical definition. For every g ≥ 5 the tag alone needs a running displacement, at most two saved exchange addresses and an overflow indication. The starting-order comparison requires its own information. This program was checked against the frozen tasks. Its costs are outside the table above.

[MemoryLimit.lean](../../proofs/MemoryLimit.lean) generalises the counterexample above to every even gap from four. With two **further** moves, at g+4, a different obstruction applies to arbitrarily many independent affine counters at every gap divisible by four. See the [proof guide](../../proofs/) for the exact assumptions.

## Reproduce

From the repository root run `python3 -B discovery/representation/verify.py` with Python 3.12 and Lean 4.24.0. For the R05 Python portion alone, run `python3 -B discovery/representation/experiments/R05/check.py`. The [checker](check.py) replays the saved [fits](fit.py) and [transfer](transfer.py) byte for byte, then independently uses a stationary ring, counts from the opposite end of the word and checks the witnesses. No timing needs to reproduce. The tag transcription and Python implementation are outside the Lean kernel.
