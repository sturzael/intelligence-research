# R01 · When should the learner give up counting?

**Observation.** With the adjacent swap, the learner kept an additive counter. With a swap between positions 0 and 2, it found two words proving all token histograms inadequate and switched to a supplied class of reversible machines.

[Protocol](protocol.md) · [Data](fit.jsonl) · [Observations](../../lab/observations.py) · [Fitting](../../lab/learn.py) · [Entry point](../../fit.py)

## What it saw

Each fit used all 40 words through length three, including the empty word. The interpreter made groups by equality at size four and subdivided them by equality at size five. The learner saw these groups of words. There was no gap parameter or simulator in its input. We supplied the search spaces and decision rule. We already knew a counterexample.

| Four-tile matches | Adjacent swap | Offset-two swap |
|---|---:|---:|
| Distinct word pairs | 68 | 108 |
| Separated on five tiles | 17 | 57 |
| Still equal | 51 | 51 |
| Perfect linear counters out of 125 | 4 | 0 |
| Errors of the best counter | 0 | 3 |
| Smallest possible number of tag values on these examples | 2 | 6 |

For the offset-two swap, LLX and XLL have identical token counts and require distinct tags. An unrestricted lookup table can give each future class a rank within its current group, reusing ranks between groups. This characterises the minimum for examples already labelled. It offers no way to handle an unseen program.

## How the machine was selected

The learner inferred the cancellations LR, RL and XX from the empty word's group and imposed them in every state. It enumerated one permutation for L, used its inverse for R and tried involutions for X. Relabelling states fixes the initial state 0. It puts its L cycle first and the other cycles in length order. Searching every X in those coordinates retains at least one representative of each machine up to relabelling. Some duplicates may remain.

No perfect six-state table among 1,444 candidates. At seven states, 36 of 6,960 tables fit. The lexical tie-break selected these transitions.

| Input | State 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| L | 1 | 2 | 0 | 4 | 3 | 6 | 5 |
| R | 2 | 0 | 1 | 4 | 3 | 6 | 5 |
| X | 0 | 3 | 5 | 1 | 4 | 2 | 6 |

The final state is the tag. The seven-state machine passed the fit and [all-larger-size certificate](../../proofs/Six.lean) at the specified starting size and move limit. It **missed the six-value target**. The six-state exclusion is a computational search result restricted to this reversible model. A [different search](../R02/) reached six tag values by allowing more working memory.
