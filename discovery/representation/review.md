# Review of the original one-bit result

**2 January 2027.** [PR #1](https://github.com/sturzael/intelligence-research/pull/1) at [59d770d](https://github.com/sturzael/intelligence-research/tree/59d770df06d6bb67c8a57877d96ba1970844fe2e/discovery). The original Lean statements held up. All six transfer tests passed. The 66, 8, 56 and 18 rows from D13 through D16 replayed byte for byte with Python 3.12. Lean 4.24.0 accepted the proof with warnings treated as errors. This is AI-assisted verification of the same source, not independent human replication.

## What the claim covers

[Cutoff.lean](../Cutoff.lean) defines position, agreement and safety on distinct labels. L and R rotate by one and S exchanges the first two labels. For d ≥ 3 each word has length at most d, including the empty word. Starting size n ≥ 2 is fixed for the test. A match must persist at all larger sizes.

| Required equality | Smallest safe size | Formal result |
|---|---:|---|
| Order alone | 2d+1 | plain_cutoff |
| Order and signed count L minus R | d | counted_cutoff |
| Order and one optimal Boolean tag | d+1 | sign_cutoff, best_bit |

At n ≤ d the empty word, n left moves and n right moves are indistinguishable by order. Their drifts differ, so they separate at 2d+1. Any deterministic tag giving a Boolean per word must identify at least two of them. The lower bound allows a different tag for each d and n. It assumes equality comparison and acceptance of every matching order/tag pair. It leaves open pair-specific tests, extra observations, working memory, arbitrary rejection and training costs.

For n > d, matching signs and orders force equal drift. In the proof, a positive drift gap k would require at least k(n−k) swaps across both words, but the travel budget permits at most k+2, with k ≤ n−2. These are incompatible for n ≥ 5. The kernel handles the remaining n=4 case. Together with counted_transfer this even covers any target size ≥ d. The formal semantics track indices. Lean does not certify the Python solver.

## What the fit establishes

[D14](../D14/run.py) tried 125 three-letter counters. Three pairs already present at d=3 force every zero-error solution. The empty word versus LR requires wL+wR=0. The empty word versus SS requires 2wS=0. The empty word versus LLL matches at three and separates at eight, requiring 3wL ≠ 0. Only (a,−a,0) with a nonzero remains. The coefficient range gives four choices. Adding T=LL forces wT=2wL, leaving two. The observed fits establish existence.

**Qualification to the original wording.** Bounds d=6,7,8 were withheld. The training labels used outputs on 8, 10 and 12 tiles for shorter words. Eight tiles already occurred during fitting. The 4,773,362 evaluation comparisons concern full counters across two related alphabets. [D15](../D15/) introduced the sign comparison separately. [D16](../D16/run.py) builds a seven-tile dictionary after loading the frozen weights and applying a supplied positive-score threshold.

## The engineering comparison

[D16 records](../D16/raw.jsonl) cover 7! + 8! + 9! = 408,240 shortest distances from one origin per size. The seven-tile table with the bit and the thirteen-tile table without it had identical 908 substitutions and 94-state filters.

| Correct method | Search moves | Setup moves | Total |
|---|---:|---:|---:|
| Unfiltered | 1,224,720 | 0 | 1,224,720 |
| Inverse cancellation | 816,483 | 0 | 816,483 |
| Seven tiles with bit | 758,102 | 5,430 | 763,532 |
| Thirteen tiles, order only | 758,102 | 1,092 | 759,194 |
| Refit per size | 755,460 | 3,276 | 758,736 |

Under this accounting the bit saves 52,951 moves (6.49%) against cancellation. It costs 4,338 more than direct larger training and 4,796 more than refitting. The 4,338 are the charge for D14 observations. Supplying the sign rule directly would tie the larger table in counted moves. Candidate arithmetic, compiler work, memory and copying are outside the move metric. No timing advantage follows. The unguarded seven-tile table missed 1,564 targets and lengthened 168,764 paths.

## Prior work and uncertainty

Targeted review of specific passages only. These are comparisons of assumptions. No historical priority is claimed for either the original result or the follow-up.

- **Masato Mimura**, [Amenability versus non-exactness of dense subgroups of a compact group](https://arxiv.org/pdf/1805.01398#page=16), Lemma 4.9 and selected proof passages. Specialising finite cyclic groups approaching the integers, the marked generators are a unit translation and the transposition of 0 and 1. With inverse translation these are our moves. Convergence implies eventual stabilisation of fixed bounded word equalities. The lemma gives no sharp size under one-bit annotation.
- **Ville Salo**, [Universal gates with wires in a row](https://link.springer.com/article/10.1007/s10801-021-01053-7), §4, Remark 2 and Lemmas 3–5. For local reversible maps on binary strings and shifts, Lemma 5 gives a sufficient common-window condition for composition on a cycle. Our test asks when finite output equality implies transfer, with a word length budget and separate tags.
- **Henry Bradford**, [Controlling LEF growth in some group extensions](https://link.springer.com/article/10.1007/s10801-026-01502-1), Lemma 3.10 and Proposition 3.11. These passages separate bounded permutation support and the underlying group action and retain both components in a local embedding.
- **Uskov et al.**, [The exact diameter of the symmetric group with LRX generators](https://hexagonmath.org/pdf/2611.00333v1#page=7), §3 cursor setup. The same adjacent exchange and shifts are used to study diameter.
- **Van Zuylen et al.**, [An Upper Bound on the Number of Circular Transpositions to Sort a Permutation](https://arxiv.org/pdf/1402.4867#page=3), displacement equations (1)–(3) and Theorem 4 attributed to Jerrum. For a rotation by k, optimal net displacements have sum zero, residue k and spread at most n. They consist of n−k copies of k and k copies of k−n. Half their absolute sum gives the swap lower bound k(n−k). This is our specialisation of their results.
- **Taylor and Korf**, [Pruning Duplicate Nodes in Depth-First Search](https://cdn.aaai.org/AAAI/1993/AAAI93-113.pdf), abstract and earlier D13 review of the automaton construction. Automated pruning of redundant operators has precedent.
- **Heule and Verwer**, [Exact DFA Identification Using SAT Solvers](https://www.cs.cmu.edu/~mheule/publications/DFA_ICGI.pdf), abstract and introduction. Small consistent automata are a longstanding learning problem. R01 uses equality within observed groups and restricted reversible updates. The algorithm searches a supplied family.

[Follow-up](README.md) · [Original protocols and literature scope](../D13/protocol.md)
