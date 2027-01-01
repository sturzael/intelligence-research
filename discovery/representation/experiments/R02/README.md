# R02 · Can the fitted rule survive a change of scale?

**Observation.** The arithmetic rule kept every unsafe pair apart across 15 cases. It rejected 158,439 valid matches. Neither fitted method met the full transfer criterion.

[Protocol](protocol.md) · [Fit](fit.jsonl) · [All cases and witnesses](raw.jsonl) · [Learner](../../lab/learn.py) · [Evaluation](../../evaluate.py)

## What came out of the fit

Training reused only the offset-two R01 observations. Of 729 possible single-bit updates, 143 preserved all positive training pairs. After dropping bits with no coverage and deduplicating by which negative pairs they separate, 10 candidates remained. Zero of 10 singles, zero of 45 pairs and five of 120 triples covered every negative pair. The fixed tie-break picked a triple costing seven changed coefficients.

A compact way to compute the selected bits uses two integers, both initially zero. Let a count L minus R. Update b by subtracting one for L, adding one for R and replacing b with −b on X. Report

```
(b < 0, a > 0, a < 0)
```

The last two answers cannot both be true. This gives six possible tags and reaches [the exact lower bound](../../proofs/Six.lean) on four tiles with at most three moves. The three small affine recurrences and sign tests were supplied as a search family. Their coefficients were selected by code. The two-register simplification is our reading of the fit.

## The cost of keeping too much

We compare words that agree on the starting ring. A false merge admits an unsafe pair. A false split rejects a pair equal on every larger ring. Each cell below gives **false merges / false splits**. Totals count dependent pairs, with repeats across cases.

| What changed | Pairs | Seven-state machine | Three-bit formula | Original sign | Full drift |
|---|---:|---:|---:|---:|---:|
| Size only, 5–9 tiles | 258 | 1 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| Limit 4–8, same gap, size d+1 | 1,136,579 | 8,853 / 12,490 | 0 / 78,176 | 0 / 0 | 0 / 0 |
| Gap 3–7, size 2g, limit g+1 | 1,126,229 | 152 / 14,979 | 0 / 80,263 | 34 / 0 | 30 / 0 |
| **All** | **2,263,066** | **9,006 / 27,469** | **0 / 158,439** | **34 / 0** | **30 / 0** |

Order alone made 13,966 false merges. Full counts made 30 false merges and 1,580,202 false splits. Word identity made zero false merges and 2,249,100 false splits. Of all comparisons, 2,262,292 included a word longer than three moves. All 158,439 arithmetic false splits occurred there. Some ring sizes recur across the design. No confidence intervals or independent-trial interpretation apply.

- **False merge.** On six tiles LLL and RRR are the same half turn. Both leave the fitted machine in state zero. They separate on seven tiles.
- **False split.** At gap two, LXRX and XLXR exchange the pairs (1,3) and (0,2) in opposite orders. These swaps are disjoint on every ring with at least four tiles. The sign of b differs anyway.

The old sign won on the longer-word grid, even though it failed on the four-tile fit. Neither number of fitting errors nor number of bits alone ranks these methods reliably. We did not compare elapsed time or memory costs.

[The finite horizon](../../proofs/Horizon.lean) justifies the future labels. The [subsequent two-bit construction](../../proofs/Opposite.lean) is separate from these frozen results. The next question is whether a learner can identify which order distinctions to forget without being given that construction.
