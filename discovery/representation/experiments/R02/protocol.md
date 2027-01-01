# R02 · What transfers when the word limit changes?

## Freeze before evaluation

Use the exact R01 challenge training set (length at most 3, g=2, n=4, future label at 5). Keep the R01 machine frozen. Fit a second learner with unbounded integer registers and small output tags. Do simple affine updates generalise better than a fitted finite state machine? Each register starts at zero. For each of three tokens enumerate x ← a x + b with a,b in {-1,0,1}. Read x < 0 as one bit. We supplied this compositional grammar and the sign comparison. The learner sees only tokens and pair labels.

Enumerate all 729 single bits. Reject a bit that splits any positive training pair. Deduplicate bits by the training negative pairs they distinguish, retaining the minimum number of nonidentity coefficients (a differs from 1 or b differs from 0), then lexical coefficient tuple in L,R,X order. Ignore zero coverage. Search combinations of increasing size up to three bits. Among covers at the first successful size minimise summed coefficient cost then sorted tuples. Record counts of covers over the retained representatives. If there is no cover, report that result and evaluate the remaining methods. No refits. No estimate of generalisation from the fitting labels alone.

## Scoring

Only after freezing both models, score the following (g,d,n) grid. All programs of length at most d, starting on one ordered n-tile ring.

- (2,3,n) for n=5..9. A check of the original words on different sizes.
- (2,d,d+1) for d=4..8. More moves with the same local operation.
- (g,g+1,2g) for g=3..7. The exchanged tiles start opposite each other. This changes the local operation as well as the bound.

Use joint equality at all sizes n+1 through max(n+1,2d+g), inclusive, as the label. Justify this horizon separately or report only finite comparisons. Include the number of pairs with a word longer than three and separate errors on those pairs. Score the R01 challenge machine, affine winner if any, order alone, the old sign, full signed drift, all three counts and full word identity. Track number of distinct future classes per current output, and one witness per error type. Report all rows including negative outcomes. The oracle lower bound is not a fitted predictor.

Success on a regime requires zero incorrect merges AND zero splits of stable pairs on every row. A tag that breaks even once is not a general solution. Compare errors without claiming cost parity between registers and finite states. Repeated programs and correlated pairs preclude independent-sample statistics. No RNG, no paid services, US$0. Stop after these 15 cases and verification. See the R01 protocol and review for motivation and prior work.
