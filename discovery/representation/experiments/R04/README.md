# Can a learner work out what to count?

Give the learner two blank counters. Show it strings of three anonymous symbols and examples of which pairs must stay together. Can it work out what each symbol should do to each counter, then turn the final readings into two useful bits?

**Yes, within the specified search space.** All six ways of naming the symbols led to a correct rule. We had supplied the updates in [R03](../R03/). Here the search selected them too. [Lean verifies the decoded winners](../../proofs/Anonymity.lean) for the entire family below.

[Protocol before training](https://github.com/sturzael/intelligence-research/commit/a94b4a28be79f469893edfe2c9c2599c78a97909) · [Frozen fits before transfer](https://github.com/sturzael/intelligence-research/commit/00e4e3bee687d7443042e7e52a605cefa4858cd0) · [All searches](fit.jsonl) · [Transfer results](raw.jsonl) · [Proof guide](../../proofs/)

## What the rule does

Start with 2g distinct tiles. A program can use at most g+1 moves. L and R rotate by one in opposite directions. X exchanges positions 0 and g. Compare two programs that produce the same order. They might stop matching on a larger ring, where X **still uses the original gap g**.

For example, XLLL and LLLX both take ABCDEF to AEFDBC. On ABCDEFG they give AEFGDBC and GEFDABC respectively. Any collection of counters that merely adds a fixed amount per symbol gives these two programs identical readings, regardless of the number of counters.

The guided learner found the following rule, up to exchanging L and R. Begin with a=b=0.

| Symbol | Next a | Next b |
|---|---:|---:|
| L | a+1 | b+1 |
| R | a−1 | b−1 |
| X | a | −b |

```python
def tag(a, b, g):
    return a < 0, a == b or (a < g and b < g)
```

On XLLL the readings are (3, 3). On LLLX they are (3, −3). The swap reverses the effect of previous turns on b. The second bit separates the pair. Only the two bits are stored as the tag. The working integers, gap and starting order are additional information.

**Mathematical result.** For every g ≥ 3, conditional on matching starting orders, two tags are equal exactly when the programs agree on every larger ring. This is optimal among separately computed tags used alongside the starting order, by [Opposite.four_necessary](../../proofs/Opposite.lean). The theorem places no lower bound on arbitrary algorithms that read both programs together.

**Why order must matter.** [Anonymity.order_required](../../proofs/Anonymity.lean) goes beyond the additive control. Consider any deterministic state machine that reads a word once, then computes its tag from the final state. For each turn T in {L, R}, there is some j from 0 to g−1 where, after j turns T, reading XT and TX must leave different states. Otherwise the swap could slide past all g turns without changing the answer. This contradicts [the four necessary distinctions](../../proofs/Opposite.lean). This holds for arbitrary state and output sizes. It does not require this particular pair of counters.

## What the learner got to see

We chose the program family, two integer registers initially at zero, the gap input, affine updates with coefficients from −1, 0 and 1, a comparison grammar and a preference for preserving short identities. We knew an exact solution existed. The guided workers received only the gap, sorted anonymous strings and pair labels. Each ran in a separate process with [the learner](learner.py) and [the generic formula search](../R03/synthesis.py). Training used 22,408 pairs at gaps 3–5, including 267 that must separate. The labels came from comparing final orders on every size in the [proved finite range](../../proofs/Horizon.lean).

The three observed two-letter identities strongly suggest which operations undo one another. The search favoured updates that preserve those identities on both zero and one. This is a human-designed preference. Anonymous naming checks sensitivity to token order. All six runs use the same data up to relabelling. In the random arm the seed also identifies the permutation index and is used only for the shuffle.

## What mattered in the search

**Observation.** Of 62,128 normalised pairs, 60,892 gave identical readings to at least one pair that had to separate. Another 1,216 contradicted a required separation after chaining required equalities. That leaves **20** after these checks. None of those 20 triggered the five-clique rejection. They need not all admit a two-bit formula. This separate count followed selection.

The guided search rejected its first 13 pairs immediately. At pair 14 the first full formula search found 62 tied minimum-cost representatives. The predeclared first one was frozen. Only selected formulas were scored. A single guided search built 384,384 prefix updates, checked 93,984 individual register conflicts, tried 201,744 bit expressions and checked 100,963 bit pairs. Early success still costs work.

| L,R,X mapped to | Guided position | Random position or stop | Random formula searches | Random outcome |
|---|---:|---:|---:|---|
| 012 | 14 | 23,174 | 8 | Budget exhausted, no fit |
| 021 | 14 | 16,759 | 8 | Same as guided |
| 102 | 14 | 9,778 | 4 | Same as guided |
| 120 | 14 | 1,998 | 2 | Same as guided |
| 201 | 14 | 3,573 | 3 | Same as guided |
| 210 | 14 | 7,220 | 3 | Different exact rule |

The random seeds were 20270102 through 20270107 in table order. The last random fit uses the reversed orientation, replaces −b by 1−b on X, and replaces a == b by b < 0 in the second bit. Twelve minimum-cost representatives tied there. The other successful random searches had 62 ties each.

[Anonymity.exact_decoded](../../proofs/Anonymity.lean) covers both rules in either orientation. In its arguments, reverse is true for 102, 201 and 210. The alt flag is true only for the random 210 fit. The six privileged fits use [Readout.exact_tag](../../proofs/Readout.lean). The [verifier](check.py) compares the saved coefficients and expressions to these transcriptions. Lean checks the mathematics. The Python search and translation remain outside the proof.

The additive control rejected every one of its 105 pairs in every naming. At g=2, separately, all six runs produced the same obstruction after decoding. LLX, LXR, RRX, RXL, XLL and XRR agree on four tiles and all differ at five. [Six.six_necessary](../../proofs/Six.lean) explains why no two-bit tag works there.

## Transfer

All 17 selected fits reduce to four distinct decoded programs including the privileged control. Each had **zero unsafe merges and zero false splits** in every row, also when restricted to pairs with at least one word longer than six. The failed random search supplied no prediction. Gaps 6–10 are regression checks. Gap 11 was new.

| Gap | Pairs with equal starting order | Must separate | Pairs involving longer words | Of those, must separate |
|---:|---:|---:|---:|---:|
| 6 | 134,923 | 121 | 115,875 | 118 |
| 7 | 968,898 | 137 | 949,853 | 137 |
| 8 | 7,063,942 | 153 | 7,044,897 | 153 |
| 9 | 52,222,279 | 169 | 52,203,234 | 169 |
| 10 | 390,791,952 | 185 | 390,772,907 | 185 |
| 11 | 2,955,848,232 | 201 | 2,955,829,187 | 201 |
| **Total** | **3,407,030,226** | **966** | **3,406,915,953** | **963** |

The [scorer](transfer.py) simulated 1,194,099 word instances and counted unordered pairs by group size and intersection. It did not execute billions of independent trials. Accepting every match would miss all 966 important exceptions. Verification uses a stationary ring with a moving cursor, folds the counter backwards and checks both directions of the correspondence with the older analytic partition as words arrive.

## Cost and limits

One local run, US$0 in external services. The [training and control timings](timing.jsonl) measure worker search time after loading inputs. The peak is the highest process RSS per arm on Linux. It includes interpreter costs. Process startup, serialisation, proof development and verification are outside those timings.

| Arm across six namings | Fits | Counter pairs visited | Full formula searches | Seconds | Peak KiB |
|---|---:|---:|---:|---:|---:|
| Guided | 6 | 84 | 6 | 6.090 | 36,528 |
| Random order | 5 | 62,502 | 28 | 11.227 | 38,012 |
| Additive only | 0 | 630 | 0 | 0.067 | 17,012 |
| Supplied counters | 6 | 6 | 6 | 5.767 | 28,480 |

Generating labels once for training took 12,018 simulations and 62,163 moves, plus 200 simulations and 510 moves for the four-tile control. Combined generation took 0.020 seconds. Finding all six witnesses took under 0.001 seconds. The single full diagnostic took 0.634 seconds and peaked at 25,644 KiB. [Transfer](transfer-timing.jsonl) took 16,130,184 simulations, 178,401,843 moves and 38.600 seconds, peaking at 75,496 KiB. Each decoded model was scored once per gap. See [the protocol](protocol.md) for the budget, comparison with earlier research and exposure limits.

The supplied counters were already exact and slightly cheaper here. The guided ordering reduced work compared with these six random orders. There is no evidence of a general speedup or of a learner inventing its own search language. The question that matters [next](../../../../PLAN.md) is whether a learner can recognise when its current language is too weak.

**Verification correction.** The first transcription check applied the inverse renaming in the wrong direction for the three-cycles. The check now encodes the mathematical updates into anonymous symbol order. A second test executes the original anonymous tables directly on every training pair. The saved learner, selections, score files and scoring program are unchanged.

## Reproduce

Run `python3 -B discovery/representation/verify.py` from the repository root with Lean 4.24.0 and Python 3.12. The R04-only Python check is `python3 -B discovery/representation/experiments/R04/check.py`. Both use read-only records. Training and transfer outputs must reproduce byte for byte. Timings vary.
