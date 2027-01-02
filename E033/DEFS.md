# Definitions, and where they come from

Source: A. R. Balasubramanian, I. Walukiewicz, "Characterizing consensus in the Heard-Of model", CONCUR 2020 and arXiv 2004.09621v1. It was read only through WebFetch, which answers questions about the text and paraphrases it. Nobody here compared the PDF line by line. Numbers are from the arXiv version, with the CONCUR version in brackets where it differs.

| Paper | Lean (`lean/`) |
|---|---|
| Section 2, Syntax. Round i: a list of lines "if cond then x := op(H)". Conditions: `uni(H)` (one value), `mult(H)` (several), `\|H\| > thr·\|Π\|` with 0 ≤ thr < 1. Operations `min`, `smor` (smallest of the most frequent). First line that fits counts, otherwise `?` | `Rule`, `Rule.takes`, `Rule.gives`, `Op.is` in Model.lean |
| `?` is ignored by conditions and operations, but counts towards what the network promises | `size` (without blanks) in `Rule.takes`, `count` (with blanks) in `Net.ok` |
| Atomic promises: φ_thr (everybody hears more than thr·n), φ₌ (all receive the same multiset) | `Net.hear`, `Net.same` |
| Promise: G(ψ̄) ∧ F(ψ¹ ∧ F(ψ² ∧ ...)) | `Run.fair`. Whether two special phases may coincide is not said in the text we saw, so `gap` = 0 and 1 are both covered |
| inp := x_ir unless it is `?`. dec is set in the last round and never changed | `Run.next`, `Run.decides` |
| Definition 1: agreement and termination for every n | `Solves gap d n A` for one n |
| Normal form: at most one `uni` line per round, `mult` lines with falling thresholds | `Rule` (any order allowed), `Alg.assumed.sorted` |
| Proviso 1: ψ̄ has no φ₌, round ir+1 has no `mult` line | `Legal.always_free`, `Legal.no_mult` |
| "Each ψⁱ implies ψ̄" | `Legal.implies` |
| Assumption 1: if rounds 1..i-1 are non-preserving under ψ̄, the lines of round i ask for at least thr_i(ψ̄) | `Alg.assumed` (used only in Printed.lean) |
| Definition 6 (5): non-preserving, solo-safe | `Rule.firm`, `Rule.solo` |
| Definitions 9, 10 (7, 8): border threshold, unifier, decider | `Alg.printedUnifier`, `Alg.decider`, and `Alg.unifier` without Assumption 1 |
| Definition 11 (9): syntactically safe | `Alg.printedSafe`, repaired: `Alg.safe` |
| Theorem 12 (10) | `Alg.printed`, repaired: `Alg.good` |

Rounds count from 0 in Lean. A share k/d has level k+1, "none" has level 0.

**Small differences.** φ₌ is modelled as "all hear the same machines". The paper says "the same multiset", which also allows different machines with equal values. What a machine writes depends only on the multiset, and every multiset comes from some set of machines, so the possible results are the same. Inputs are natural numbers; the theorems cover any number of values.

**Zero.** The syntax allows thr = 0 and the Paxos example has `if uni(H)` without a size test, which means the same. The captions of some example algorithms say their constants are in (0,1). The cutoff depends on this, see PROOF.md.

**Earlier programs** (E027/check/language-2020) use the same definitions, but round `smor` shares to even multiples of 1/d, allow one `mult` line per round, and never hit the combination that breaks d + 1.
