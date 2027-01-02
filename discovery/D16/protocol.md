# Does the one-bit result help the solver?

[D12](../D12/) rechecked learned rules at deployment. [D13](../D13/)
and [D15](../D15/) allow a single source test. We know the proofs, so
this is an engineering check of transfer and costs. We use Taylor and
Korf's established idea of a pruning automaton. See [D13 prior
work](../D13/protocol.md). No additional paper review.

Fix d=6, as in D12. Enumerate words in length then L,R,S order.
Freeze the three weights from D14. Fit one table on seven tiles with
a positive-score flag and do not recalibrate. Compare no filtering,
inverse cancellation, the same seven-tile table ignoring the bit,
a 13-tile reference, and fitting a fresh table on each deployment size.
Map duplicate words to the first representative. Check equality of
the entire annotated table against the 13-tile table. Compile suffix
filters and run forward BFS on every target at sizes 7, 8 and 9, keeping
the first path per state as in D12. Count unreachable and non-shortest
distances against ordinary BFS, including regressions at seven.

Require full coverage, no distance losses, and fewer total attempted
primitive moves than inverse cancellation over all three sweeps,
including dictionary generation and D14 LRS observation costs. Count
one primitive per prefix in each dictionary. Charge D14 direct simulations
by expanded program length. Report table sizes, compilation and lookup
counts separately. Also compare with direct fitting on larger rings.
Do not claim elapsed-time gains from operator counts. A counterexample
at any size fails correctness. All grids deterministic. One local pass
plus verification. No RNG or paid APIs.
