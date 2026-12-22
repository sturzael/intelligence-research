# E014-N / E015 · Does a lesson outlive its message?

[Current research plan · Teach me when I’m wrong](PLAN-2026-12-22.md) · Historical withdrawal proposal. The pilot is complete.

**[Read the full report · How does intelligence improve?](../How-Does-Intelligence-Improve.md)**

The [withdrawal test](../E015/README.md) and [experiment selection test](../E016/README.md) are complete. E017 and E018 survive as summaries in section 7 of the report. Section 8 covers proposals, including [model handover](Where-Does-Improvement-Live.md). The review and plans below preserve the earlier decisions.

**Original proposal, partially tested.** A bounded test of Q01. The following thresholds are proposed decision criteria. No previous run has passed them.

1. Split by task family before seeing outcomes. Reserve a second domain for confirmation. Freeze the task list, learner initialisations and label order. Include related, unrelated and reversed relationships.
2. Train a teacher on source tasks. Give a new receiver one lesson on a bridge task using labelled comparisons. Allow a fixed number of receiver updates. Remove the teacher, packet, references, temporary readout and optimiser state. Retain only the receiver's learned representation. Start a fresh readout for a previously unseen target.
3. Pair against a fresh receiver, conventional supervised pretraining, fixed reference comparisons, straightforward distillation and shuffled messages. Give controls the same data access and charge the full preparation cost. Carry an extra frozen receiver with a discarded packet as a leakage check.
4. Score target learning at 0, 2, 4, 8, 16 and 32 labels per class, fixed held-out examples, at least 20 paired initialisations. Measure the first budget reaching 85% balanced accuracy on binary tasks. Mark non-crossings as censored, report all curves and compare failure rates. Track original skill retention with a separate saved evaluation head.
5. Count all preparation, supervision, translation, retries, evaluation and human time separately. Report one-use and repeated-use costs and actual break-even counts. Compare with the strongest conventional method chosen on validation data. Aggregate paired differences by task family and show uncertainty across independent families.
6. Advance only if total cost falls at least 10% at matched quality on a fresh domain, the paired interval excludes no improvement, failure rates do not rise and old and unrelated skills lose at most two percentage points. If underpowered, report uncertainty. If the benefit disappears after withdrawal or ordinary transfer matches it, close the special communication hypothesis for this setting.

**Separate test for research acceleration.** If transfer survives, use five successive rounds of sequestered problems with verifiable answers. Compare access to inherited methods, a searchable notebook and fresh starts at the same budget. Have an independent reviewer count unique verified solutions and reject duplicates. Measure cost per verified solution including failures. Reserve the final two rounds to compare a constant gain, a plateau and continued improvement. A successful skill test alone cannot establish that research accelerates.
