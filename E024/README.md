# E024: How long must you watch an improver?

**Proved 2 January 2027.** [Watching](Watch.lean) · [Luck](Luck.lean) · [Gates](Gate.lean) · [Separate brute-force check](check.py) · US$0. AI agents wrote the proofs and Lean 4.24 checked every step.

**A system has looked good for a thousand generations. Can it still fall behind later? For a closed system with a small memory and no luck, there is an exact answer. With unlimited memory, or with luck of unknown size, being ahead so far never settles it. A proof can.**

None of this is new maths. We wanted it exact, in plain words, and checked by a machine.

## How long you must watch

Two loops run by fixed rules, and each has N possible memories. Does A ever fall behind B?

| What you have | Generations you must watch |
|---|---|
| Both scores, written down | **2N − 1** |
| Only who was ahead each time | **N(N − 1) + 1** |
| You also know A never slips back, and B has N memories | **N** |
| Memory without limit | No number is enough |
| Luck, and only who was ahead on average | No number is enough |
| Luck, but you know the top score and how rare a lucky break can be | An exact number again, often a large one |
| A proof that the lead is kept | **0** |

The bold numbers are exact: one generation fewer and some pair fools you. The start counts as the first generation. N counts *possible* memories, not size. Ten yes/no switches make N = 1,024, and the first three rows become 2,047, then 1,047,553, then 1,024.

## What it says about self-improving systems

- **Keep the scores, not the verdicts.** Writing down only the winner can make you wait about N/2 times longer. In [E021](https://github.com/sturzael/intelligence-research/blob/claude/e021-improver-handbooks/E021/README.md) the notes leaked in a related way: each AI worker rewrote them as its own conclusions, and the evidence from earlier machines was gone.
- **Compare with the best so far.** If the leader can't slip back, only the challenger's memory matters.
- **"Ahead so far" means little until you know how rare a lucky break can be.** Say A always scores 1. B scores 0 until a 1-in-100 event, then 2 for ever. A's average leads until generation 68, and B's leads from 69 on. At one in a billion the switch comes at generation 693,147,181. With scores from 0 to 100, two memories each and no slipping back, watching up to generation 7 settles it for a fair coin, and up to generation 459 for a 1-in-100 event.
- **A proof can do what watching can't, if you can find one.** One exists whenever A really never falls behind. But for one pair of simple loops, a proof exists exactly when Goldbach's conjecture, open since 1742, is true.
- **No gate is perfect if programs may run for ever.** No program says yes exactly when a new program scores higher than the old one, even if it may wait for ever instead of saying no. The new program can contain the gate, ask it about itself and do the opposite. With a time limit a perfect gate does exist: run both versions that long and compare. It just can't be quick.
- **Choosing protects only what it looks at.** If you judge copies by their descendants, and a better improver never has worse descendants, the ability to improve never falls. If the choice never looks at it, harmful changes get through and pile up.

## What was already known

| Result | Known since |
|---|---|
| 2N − 1, and that unlimited memory can't be settled by watching | [Moore, 1956](https://doi.org/10.1515/9781400882618-006), theorems 7 and 2 |
| N(N − 1) + 1 | [Pighizzini and Shallit, 2002](https://doi.org/10.1142/s012905410200100x), restated as theorem 3 of [this 2011 paper](https://arxiv.org/abs/1103.1622) |
| N when the leader never slips | Counting memories. We found no source, and it is a two-line argument. |
| The late bloomer that fools you | [Kearns and Singh, 2002](https://www.cis.upenn.edu/~mkearns/papers/KearnsSinghE3.pdf), figure 1 |
| A proof instead of watching | Called an inductive invariant. [In use since at least 1982](https://arxiv.org/abs/2004.03170). |
| No perfect gate | For self-improving systems: [Moser and others, 2026](https://arxiv.org/abs/2610.21646), theorem 1, and [Zhang and others, 2026](https://arxiv.org/abs/2607.04277), theorem A3. With a time limit: theorem 3 of the first and of [Pérez-Acle, 2026](https://arxiv.org/abs/2611.13367). The idea is that of Rice's theorem (1953) and the halting problem. |
| What choosing protects | Chebyshev's sum inequality and Price's equation |

Comparing the exact averages of two loops with luck is an [unsolved problem in general](https://arxiv.org/abs/2305.04881).

## Limits

- **It is about closed loops.** Everything carried forward counts as memory, including rules the loop rewrites, counters and random draws. An AI agent has far too many memories for the bold numbers to help. One kilobyte of notes gives N of about 10^2466.
- **"Exact" means the worst pair.** Most settle sooner. We tried 1,500 random pairs with 4 memories where A never falls behind. With the scores written down, 86% were certain after 4 generations, and only two pairs needed the full 7.
- **The gate result covers fixed programs that make no random choices,** even ones that can read all the code. It doesn't cover tests with a time limit, people, or reviewers that make random choices. It doesn't say that mistakes are common, or that improvement is impossible.
- **The line about descendants** assumes no luck in the test, and that a better improver never has worse descendants.
- **It says nothing about finding a proof,** or about how any real agent behaves. That needs experiments, such as [E025](../E025/README.md).

**Claim label: supported,** for statements about these loops only. To check it all yourself with [Lean 4.24](https://github.com/leanprover/lean4/releases/tag/v4.24.0) and Python:

```sh
lean E024/Watch.lean && lean E024/Luck.lean && lean E024/Gate.lean
python3 E024/check.py   # needs numpy
```
