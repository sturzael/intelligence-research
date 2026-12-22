# E016 · Can experience eliminate experiments safely?

**Original proposal.** [E016-A](../E016/README.md) tested this idea. A fixed order cost less and succeeded more often. We retired this pruning rule.

Can a research process avoid costly trials without excluding the rare method that would win? A record of past failures might help or might systematically hide the next discovery.

## First test

Use an offline benchmark of real prediction tasks. Create a frozen panel of small, conventional methods before observing results. Separate task families and use a fixed training, validation and test split per task. Build an exhaustive reference table once. Hide its results from the selection policies, revealing validation results only for trials they request. Only the scoring routine can use test results. Count the cost of constructing the benchmark separately.

Run the same sequential tasks in paired order under four conditions. Start fresh with a fixed simple ordering. Reuse the most frequent previous winner. Use a searchable history of full past scores. Finally, use the same history with conservative rejection of repeatedly poor approaches. No condition can inspect future results. Give each the same time and trial ceiling. Include a random order sanity check.

Choose a candidate on validation. Measure the fraction within two percentage points of the exhaustive best on hidden test data, total CPU including record lookup, and missed winners. Penalise failures at the full trial budget. Compare five rounds with a fixed random ordering as well as a switch to a held-out family. If too few independent tasks exist, report a feasibility study. Never treat resampled splits as independent domains.

## What would count?

A useful screening result saves at least 20% of trials at equal success versus the strongest baseline without increasing missed winners on the shifted family. Lock policies before confirmation. Require the result on untouched families and a cost advantage including maintenance before pursuing it. If an ordinary leaderboard matches the approach, retain the simpler method. If historical rejection harms a new family, measure recovery before recommending it.

This is a proxy for experimental selection. A reduction in model trials alone cannot establish faster scientific discovery. A later research test needs blind external questions, separately verified answers, novelty checks, full elapsed cost and a comparison of one-off gains against continued gains over rounds.
