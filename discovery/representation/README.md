# When the smallest puzzle needs more information

On four tiles, six different programs give exactly the same answer. Add one tile and all six answers differ. A learner found a way to distinguish them. It also started rejecting thousands of perfectly good rules when we let the programs grow.

**[R05 · One more move](experiments/R05/)** With at most g+2 moves the old counters lose essential information. The learner chose a repair that works at every gap from three. The minimum numbers of tag values are six, five and four for g=3, g=4 and g ≥ 5 respectively.

**[R04 · Can a learner work out what to count?](experiments/R04/)** We hid the counter updates and renamed the moves. All six guided searches recovered an exact test. One random search failed and another found a different rule that Lean also verifies.

**[R03 · The old counters knew enough](experiments/R03/)**. Keeping the same counters and giving the learner the swap distance let it find an optimal two-bit test for every gap of at least three. Lean also checks why the counters alone cannot do this across sizes.

**[Read the original one-bit review](review.md)** · **[R01 · fit](experiments/R01/)** · **[R02 · transfer](experiments/R02/)** · **[Proof guide](proofs/)**

## A direct test for other local moves

For at most g+2 moves, [one larger ring suffices](proofs/LocalGate.md) even when X performs a fixed sequence of swaps inside positions 0 through g. On 16 starting tiles with a ten-move cap, the old reference tried all twelve sizes from 17 to 28. Testing 28 alone gives the same answer. The proof also gives a [direct method](local_gate.py) from the program. From the repository root try

```python
from discovery.representation.local_gate import line_key

cycle = ((0, 1), (0, 4))
assert line_key(4, "XXX", cycle) == line_key(4, "", cycle)
assert line_key(4, "XX", cycle) != line_key(4, "", cycle)
```

Each key stores a signed displacement and every label that changed position before the final rotation. This can take more space than a small tag. It answers the question about larger sizes even without a starting-order match.

## Try the one-pass checker

The [one-pass construction](proofs/Online.lean) was derived after R05. For g ≥ 5 it remembers at most two exchange addresses. The [command](online.py) also computes the starting orders. Here X swaps positions 0 and g on every ring, so the two examples use positions 0 and 4. From the repository root run

```sh
python3 -B discovery/representation/online.py 4 LLXLLX XLLXLL
python3 -B discovery/representation/online.py 4 LXLX LLXRXL
```

Both pairs match on eight tiles. The first separates at nine. The second agrees on every larger ring. If the initial orders differ, the conditional question returns null. The checker accepts g ≥ 3, at most g+2 moves, and only the letters L, R and X.

## Try it on paper

Start with distinct letters in order. Read each program from left to right. L rotates left by one, R rotates right by one and X swaps the first and third letters. The choice of letters is immaterial.

| Program | Start with ABCD | Start with ABCDE | Fitted bits |
|---|---|---|---|
| XLL | ADCB | ADECB | 110 |
| LLX | ADCB | EDCAB | 010 |
| XRR | ADCB | DECBA | 001 |
| RRX | ADCB | AEDBC | 101 |
| LXR | ADCB | ADCBE | 000 |
| RXL | ADCB | AECDB | 100 |

The first two programs even contain the same number of each letter. No function of those counts can separate them. This breaks a generalisation of [D15](../D15/), which swaps the **first two** letters.

## Exactly how much information is needed?

Test on **2g** tiles. Each program may take up to **g+1** steps. X swaps positions 0 and g. Keep that gap g fixed on all larger rings, even when the two positions are no longer opposite. Accept a pair when both the final order and a separately computed tag match.

| Starting ring | Gap | Move limit per program | Minimum tag values | Fixed-width bits |
|---|---|---|---:|---:|
| 4 | 2 | 3 | 6 | 3 |
| Every even size ≥ 6 | g ≥ 3 | g+1 | 4 | 2 |

[Lean checks both bounds](proofs/). Every safe tag needs at least this many values, and the exhibited tags accept exactly the pairs that agree on all larger rings, conditional on a matching starting output. These are bounds on the stored tag. Internal working space and the cost of learning it can be larger.

The four-tile result uses a formula selected by exhaustive search. The general two-bit construction came **after** studying the failures. It was derived during the AI-assisted analysis. Neither R01 nor R02 found that construction. R03 later found a different formula with the same equality decisions.

## What the learner got wrong

The first two learners fit all 108 four-tile comparisons. On the [15 follow-up cases](experiments/R02/raw.jsonl), the seven-state machine accepted 9,006 unsafe matches. The three-bit formula accepted none, but separated 158,439 pairs that could safely have stayed together. A method that never accepts anything is perfectly safe and useless for pruning. We measure both errors.

These are deterministic, dependent comparisons on a small program language. This study does not establish a general ability to invent representations. Historical priority is open.

## Reproduce

From the repository root with Python 3.12 and Lean 4.24.0 on PATH, run

```sh
python3 -B discovery/representation/verify.py
```

Use `--python` to skip proof compilation. The full check builds Lean objects in a temporary directory, replays the fits and cases byte for byte, checks the witness and independently recomputes the evaluation totals with a moving cursor. Python and Lean use X and S respectively for the same offset exchange. All records are read-only. No network access, third-party Python packages or Mathlib are needed for verification.

The local protocols were fixed before the fits. Both fits were saved before scoring the evaluation cases. Import into this repository took place afterwards. The original D13–D16 records are unchanged. [Plan](../../PLAN.md) · [Evidence](../../EVIDENCE.md).
