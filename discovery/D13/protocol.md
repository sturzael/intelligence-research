# How small a puzzle can certify a rule?

D12 learned false equivalences on a ring of five tiles. Rechecking each
size fixed that problem at a cost. Can a single test certify transfer to
every larger size? Bound both programs by d primitive moves, d ≥ 3.
Compare the ordered list of distinct labels, with and without also
checking the signed count of left minus right shifts, before reducing
it modulo the size. No exclusions on repeated or cancelling moves.

**Conjecture fixed before scoring.** For one test size n ≥ 2, equality of
the two outputs forces equality on all larger sizes exactly when n ≥ 2d+1.
Adding the signed count changes the threshold to n ≥ d. A counterexample
above either bound or a smaller safe size defeats that conjecture.
Prove the general statement for cursor semantics in Lean. A finite sweep
alone cannot establish the claim.

Independently run the original Python list operations on every program of
length 0 through d, d = 3..8. For each n = 2..2d+1, count unordered
collisions per test, and how many of those separate on a second ring
of size 2d+2. Record witnesses. Cross-check the cursor implementation
against lists. Include the empty program. No RNG. Stop after these grids
and proof checks. CPU only. Count one evaluation per program per size.
The auxiliary counter is hand proposed. D14 asks whether it can be learned.

## Related work checked before scoring

- [Taylor and Korf](https://cdn.aaai.org/AAAI/1993/AAAI93-113.pdf),
  abstract, FSM construction passages and conclusion. Learning redundant
  operator sequences and compiling pruning rules are established ideas.
- [CayleyPy RL](https://arxiv.org/abs/2502.18663), selected LRX passages,
  and [the LRX diameter paper](https://hexagonmath.org/pdf/2611.00333v1),
  section 3 cursor setup. Their X is our S. The cursor representation
  and puzzle are prior work. Our question is about bounded program
  equivalence across sizes, distinct from the maximum shortest distance.
- [Ruler](https://arxiv.org/abs/2108.10436), abstract, and
  [Hydra](https://users.cs.utah.edu/~regehr/generalization-oopsla24.pdf),
  passages on bitwidths. Rule inference and checks at multiple widths
  have precedents. We seek an exact one-size implication here.

This is a targeted search. It cannot establish priority. AI-assisted
mathematics and implementation, with no training or testing of an LLM.
