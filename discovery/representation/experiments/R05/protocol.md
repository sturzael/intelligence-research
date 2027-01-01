# R05 · What broke when we allowed one more move?

**2 January 2027 · US$0 · local Python and Lean · registered before scoring**

The [R04 learner](../R04/) got an exact two-bit test on a known family. A longer program could invalidate a particular formula, its input features, the output capacity, several of these or none. Can a fixed procedure tell the difference, keep a good rule, and find a repair that transfers? A reason to change a rule and a replacement that works earn separate scores.

## Tasks and information

Run two separate regimes. At each gap g start with 2g distinct tiles. Read each word from left to right. L and R rotate by a unit. X swaps positions 0 and g on every size. Let d be g+1 in the control and g+2 in the challenge. Include all words through d, including the empty word. Compare unordered distinct pairs with identical starting orders. Label a pair equal if every size from 2g+1 to 2d+g inclusive agrees, as justified by [Offset.finite_iff](../../proofs/Horizon.lean). Simulate the full range. Keep labels separate from analytic arguments.

Train on g=3,4,5 jointly per regime. Reuse the exact guided R04 winner under naming 012 without refitting. Its counters a and b start at zero, both change by +1 on 0 and −1 on 1, and 2 negates b only. Its two questions are a<0 and (a=b or both below g). Supply the learner with these definitions, g, digit strings, groups of equal starting outcomes, and partitions within groups by equality on the future range. Do not supply the simulator, orders, future traces or held-out data to selection. This time the original model and its token mapping are available. No new blinding claim.

Publish fits, strategy and code before scoring gaps 6,7,8. Keep failures. No fitting on held-out data. Report the subset involving at least one length g+2 word and total errors, including collateral errors on old words.

## Diagnosis

For every gap, record the shortest false merge and shortest false split if present. Order by maximum length, sum of lengths, then the two words in shortlex order with 0 < 1 < 2. Give the first distinguishing size for a merge and verify the full range for a split. Find two separate certificates.

1. On (a,b,g), identify equal readings and join all readings required to agree. A separation inside a component rules out every deterministic final map of these inputs, regardless of output size. Return a conflicting negative pair and a path of positive constraints, possibly of length zero.
2. Take one representative per distinct future from a single starting cell of maximum multiplicity. A clique of at least five rules out every two-bit per-word tag with that starting order. For a single finite word set with no restriction on computing tags the maximum is also sufficient, by numbering the futures afresh within each starting cell. This numbering is an oracle with access to labels. It gets no transfer credit.

These are tests of the specified comparison model. Exhausting a search proves no general impossibility. Do not infer that a clash at one g holds for another.

## A fixed repair menu

Keep the inherited rule unchanged when it has no training errors. Otherwise look for a correction using the counters alone unless a contradiction rules that out, then allow information about prefixes. Human designers chose this extension. The learner chooses what to retain, the tests, and the number of output bits. No claim that it invents the operations of its language.

- Candidate bits begin with the inherited bits, followed by comparisons x ≥ w g + c and x = w g + c for x in a,b,a+b,a−b, w in 0,1,−1 and c in 0,1,−1,2,−2.
- For each token kind separately, count modulo two how often the value i of the inherited first counter just before that token satisfies u i + v a ≥ w g + c. Use u in 1,2,−1,−2 and v in 0,1,−1, with w,c as above. This is a two-pass operation, using final a on the second pass. Enumerate token kinds in digit order, then coefficients in listed order. For comparisons, enumerate x,w,c then relation in listed order.
- Drop bits splitting any positive group. For each remaining bit form a mask of the pairs of future classes it separates within starting cells. Keep only the first bit for each nonempty mask. A valid tag covers all required separations. Try widths in increasing order, starting at the maximum clique lower bound in bits and ending at six. Prefer counter-only at each width. For an uncovered class pair with the fewest covering bits, try covering bits in descending number of new separations, breaking ties by generation order. Break constraint ties in input order. Stop at the first exact cover. Cache failed residual problems. Limit each fit to two million recursive visits across widths. Record rejections, visits, candidate evaluations and widths. No partial tag counts as a solution.
- Test a cold restart with this same cover language, no prior keep decision or feature preference, starting at one bit. Also run the original [R04 guided search](../R04/learner.py) from scratch on the same labels, using its original 62,128-pair and eight-formula-search caps. The original search may lack a fit. Score every selected model. If no repair is found, report failure and the exact direct reference separately.

## Controls and cost

Compare retaining R04, diagnosis and repair, both restarts, and direct future simulation per word cached within each task. Report cold work and counts separately from elapsed time. Charge generation of training labels, fitting including failed attempts, and deployment. Count simulations, primitive moves, bit evaluations and/or passes, tag width, measured peak RSS and timing by phase. The starting output is shared. Timings include measurement overhead and are descriptive. A solution must have zero errors in both directions at full coverage before any cost comparison. The alternative explanation is that a simple restart already suffices. An equivalent restart at lower cost counts against a benefit from diagnosis.

One deterministic sweep per regime plus verification, no random seeds, paid services, model calls or scheduled jobs. Stop at g=8. Check raw rows by replay and an independent implementation. Attempt Lean proofs of the obstructions and of any general repair. Separate any post hoc constructions from selected fits. Further scoring needs a new protocol.

## Relevant precedent

[Clarke, Grumberg, Jha, Lu and Veith](https://web.stanford.edu/class/cs357/cegar.pdf) refine abstractions using spurious counterexamples in model checking. I read the abstract and opening introduction. Their verification problem differs from choosing per-word features from required equalities and separations. [R04](../R04/protocol.md) already used equality closure and a six-clique control. Here they bear on a choice of repair after a change in task. We know the original proof. No claim of priority.
