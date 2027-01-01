# Improve a search order

Can a learner revise candidate order without losing solutions? Start in ascending order [-5,5]. After each of three rounds of [4,4,5,3], reorder by cumulative hits, stable ties. Compare mean probes against ascending and centre-first on unseen sequences [5,4,3], [-5,-4,-3] and all keys. Each search has 11 probes. Require strict wins on every split. Reversal tests frequency memorisation.

[Prior work](https://arxiv.org/abs/1905.11481) — AI Feynman used structured search. Here we change only ordering, with a permutation check and explicit training cost.

Prior check limited to abstract or project overview. Deterministic enumeration, no random seed. Stop after the cases above. US$0 local pilot. Human-designed tasks and controls, AI-assisted implementation. No novelty claim.
