# A single bit changes the exact test size

Two programs, up to d moves each. Check that they give the same final
order on one list of n different tiles. Add the answer to one question
about each program: **are there more right rotations than left rotations?**
If both answers and both orders match, when is it safe to reuse the rule
on every larger ring?

For every d ≥ 3 the smallest sufficient n is **d+1**. No deterministic
one-bit tag per program can do better in this comparison. In contrast,
the order alone requires 2d+1. The full signed displacement requires d.
This measures information retained alongside the observed order. Computing
the bit can use more than a bit of working memory.

| Maximum moves | Order only | Order and one bit | Order and signed count |
|---:|---:|---:|---:|
| 6 | 13 | 7 | 6 |
| 8 | 17 | 9 | 8 |
| 100 | 201 | 101 | 100 |

[Formal proof](../Cutoff.lean) · [D13 proof outline](../D13/) ·
[Protocol](protocol.md) · [Records](raw.jsonl)

## What competing tests miss

Eight left turns and one right turn agree on nine tiles, then disagree
on ten. The sign flag tells them apart. An arbitrary bit need not work.
For example, LSLSLSLS and SRSRSRSR agree on nine tiles and have the
same rotation parity. Their signed counts are +4 and −4.

At n ≤ d, the empty program, n left moves and n right moves all give
the starting order. Each pair separates on a sufficiently large ring.
Three different behaviours cannot receive three different one-bit tags.
This proves the lower bound even if the tag is chosen with knowledge of
n and d. It applies to tags computed separately for each program, compared
for equality. Pair-specific tests and other observations are outside it.

## Why the sign suffices

The proof is for this particular move language. The one-bit flag was
proposed after D13 and D14. Its proof is independent of the finite scores.

Suppose two matching outputs have matching signs but unequal signed
displacements. Call the larger minus the smaller k, and let s count all
swaps in both programs. With n > d we have 0 < k ≤ d < n.

1. **What the swaps must do.** Compare each original tile's physical
   motion in the two swap traces before correcting for the final cursor.
   The difference in signed motion must equal k modulo n. Charge n−k
   for a positive step and k for a negative step in the higher-displacement
   trace, reversing the prices in the other trace. The difference in
   steps is either at least k or at most k−n, so each tile costs at least
   k(n−k). Each swap moves two tiles oppositely and costs n. Summing
   over n tiles gives **s ≥ k(n−k)**.
2. **What the programs can afford.** Every tile must be touched in at
   least one trace, otherwise its index would reveal the disagreement.
   Hence two swap addresses differ by at least d−1 on the unwrapped
   line. They cannot belong to the same program, since reaching both
   would need at least d−1 rotations and two swaps. Each word therefore
   has a swap, so matching signs give k ≤ d−1. For a word with t swaps
   and signed displacement a, any swap address i satisfies
   |2i−a| ≤ d−t. Apply this to the two separated addresses to obtain
   2(d−1) ≤ 2d−s+k, or **s ≤ k+2**.
3. For n ≥ 5 and 1 ≤ k ≤ n−2, k(n−k) > k+2. The bounds contradict each
   other. For n = 4 only d = 3 is possible. Lean's kernel checks all
   40 words against each other. Equal displacement now lets us invoke
   [D13](../D13/).

## Check the result

Run `lean discovery/Cutoff.lean` with Lean 4.24.0. Read the definitions
of `position`, `Agree` and `Safe`, then the statements of `index_semantics`,
`sign_cutoff` and `best_bit`. The file prints their axiom dependencies.
There is no external certificate, model call or native decision procedure.

**Observation.** Across d = 3..9, with d < n ≤ 2d+1, the output-only test
made 109,653 false merges and parity made 84,527. The sign made zero.
These are repeated comparisons of related programs. At d = 8 and n = 9,
the counts were 8,670, two and zero. See [the code](run.py).
No claim of priority. The literature scope is in [D13](../D13/protocol.md).

A related construction appears in Ville Salo's
[Universal gates with wires in a row](https://link.springer.com/article/10.1007/s10801-021-01053-7).
I checked the abstract and selected passages around Remark 2 and Lemma 3.
The paper uses shifts, local permutations and restriction to a sufficiently
large cycle. Those ingredients have clear precedent. The precise question
here concerns worst-case test size under an extra per-word bit.
