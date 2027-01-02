# R01 · Can a learner recognise a limit of counting?

## Design fixed before scoring

Use every word of length 0 through 3 over L,R,X. L and R rotate one place left and right. X exchanges positions 0 and g with zero-based indexing. Test g=1 (control) and g=2 (challenge), one fit each. Execute left to right on distinct labels. Group words by output at four tiles. Supply the learner the words and, within groups, equality labels at five tiles. No larger rings, tile positions, gap parameter or interpreter in the fitting interface. Labels are an observation, not yet a guarantee about larger sizes. No RNG.

We already know that XLL and LLX can collide for g=2, and suspect six distinguishable outcomes within one group. This motivated the experiment. It is not a blind discovery or a new puzzle for the investigator.

## Decision rule and controls

- Record false merges and false splits of order alone, sign of L minus R, signed count, full token histogram and unique word identity. Empty word is included. Count unordered distinct pairs within each observed group.
- Fit all 125 additive integer counters in [-2,2]^3. Minimise total errors, then sum of absolute coefficients, then lexical order in L,R,X. Keep a perfect counter. Otherwise search for two words with identical histograms and opposite required behaviour (a negative equality label). This certifies failure of any function of counts, even outside the search range.
- On failure, switch to an order-sensitive machine. From the empty word and equal length-two identity examples infer which letters undo one another. Impose those cancellations in every state as a modelling assumption. Start in state 0. Search permutations for the paired letters with one the inverse of the other, and involutions including identity for the remaining letter. The tag is the final state. No output decoder, position, length or lookahead.
- Start at the maximum number of distinct label classes inside one group, a lower bound for any exact tag. Stop at first perfect state count through nine. Enumerate the paired generator up to conjugacy fixing the initial state, by its initial cycle length and partitions of remaining cycle lengths. Search all involutions in these coordinates. Count every candidate tested, report the number of perfect representatives and choose the lexicographically first transition table. This does not sample machines uniformly.
- As a check on state versus message cost, count how many tag values would suffice using an arbitrary lookup table. Rank the label classes separately in each observed group. This oracle is given the answers and is excluded from predictive comparisons.

## Criteria, scope and costs

Success requires correct fallback only on the challenge, a constructive histogram impossibility witness, zero mistakes on the supplied pairs and an independently checked certificate of safety at **every** larger size for the challenge. Minimality requires meeting the lower bound. A fit restricted to the training data is a partial result. A tag which remembers the entire word is safe but discards good equivalences. Report both errors. No efficiency claim based solely on state count.

Prior work includes D13–D16, induction of automata from examples and the established idea of identifying redundant move strings. We supply the grammar, the switch, the inverse bias, the comparison sizes and the search procedure. The solver chooses coefficients or transitions. See the review for source scope. US$0, CPU only, one fixed sweep plus deterministic checks. No retries with altered cases.
