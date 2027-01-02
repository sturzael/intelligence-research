# How many machines must be checked in the 2020 language?

Core language, no timestamps or coordinators, all shares multiples of 1/d, both properties together. Everything in the table is proved in Lean.

| Algorithms | Enough | Not enough | Lean |
|---|---|---|---|
| All, d ≥ 3 | every N ≥ 2d + 1 | every N ≤ 2d | `cutoff`, `check_exactly` |
| Lowest `mult` share of round 1 is an even multiple of 1/d (as in the 2017 language) and at least the permanent promise | every N ≥ 2d | d + 1 to 2d - 1 | `cutoff_even`, `late_exactly` |
| No `uni` line with share 0 before the new input | N = d + 1, and N ≥ 2d + 1 | N = d, N = 2d | `cutoff_positive`, `d_not_enough`, `odd_works`, `odd_fails` |
| d = 2 | N = 3 and N ≥ 5: nothing passes | N = 4 | `halves`, `halves_four` |

"Enough" means: correct with N machines implies correct with every number n ≥ 1, small ones included.

## Why d + 1 is not enough: `late`
d = 3. Round 1: one value from more than 1/3, take it; several values from more than 2/3, take the most frequent. Round 2: one value, take it; several from **more than 1/3**, take the most frequent, and this is the new input. Round 3: one value from more than 2/3, decide it.
The network promises one good phase: everybody hears more than 2/3, then **everybody hears the same machines, at least one**, then more than 2/3.

Round 2 must make all agree. The bad case is hearing exactly two machines with different values, which has to be more than 1/3 of all. With 4 or 5 machines two are more than a third, so the round always succeeds. With 6 or more they are not: everybody writes nothing, and the one good phase is wasted. Afterwards all messages may be lost for ever.
In general two machines are more than 1/d of n exactly if n < 2d. So the same algorithm with d works up to 2d - 1 machines and fails from 2d on.

With shares taken from groups, d + 1 machines are always fine, as in E027. This fault comes from somewhere else: "several values" needs two machines, however small the share is.

## Why 2d is not enough: `odd`
"Several values from more than 1/d: take the most frequent", and decide after more than (d-1)/d. With 2d machines a decision leaves at most one machine with another value, and three must be heard, so it loses. With 2d + 1 it leaves two, and 2 against 1 wins. With d + 1 machines a tie of 1 against 1 is enough, and the smaller value wins it.

## The characterisation (`solves_iff_good`)
For every n ≥ 2d + 1: an algorithm solves consensus with n machines exactly if its text is *good*. That condition does not mention n. This is Theorem 12 of the paper with repairs, and gives the cutoff at once.

**Good is sufficient for every n** (Suff.lean).
1. Once more than the deciding share has input v, the first round can only give v (`lock_first`): any group without v is too small for the `uni` line, and in a mixture v is more frequent than all others together.
2. So a decision is the only one for ever (`decision`, `agreement`).
3. A unifier leaves all inputs equal, or one value safe (`unifies`). The next decider makes all decide (`decides_all`).

**Good is necessary** (Need, Reach, Moves, Disagree, Hang). `need l` is the smallest number of machines above share (l-1)/d. Two facts are used: groups of `need a` and `need b` fit together if a + b ≤ d + 1 (true from d + 1 machines on), and a tie can be won after a decision (`Fit.half`, true for d + 1 and from 2d + 1 on, and for 2d if the share is even).
- *Not safe.* Phase 1: machine 0 alone decides 1, and only just enough machines get input 1 (`first_mix`, `first_few`). Phase 2: everybody else gets 0 and decides it (`again`, `finish`).
- *Safe, but no unifier before or with a decider.* Up to the last decider, no special phase is a unifier. The inputs are kept about half and half, or at the exact number that lets a special phase write blanks. Silent phases in between move the number of ones (`move`, `stay`). After the last decider, nearly all may agree, and still nobody decides (`heavy_quiet`).
- The corner "promise above 0, one value from above 0, several from above 1/d" is needed only to produce a blank from a mixture (`can_blank`). That is the only place where d + 1 machines are too few.

## A gap in the printed theorem (`printed_not_necessary`)
d = 6. Round 1: one value from more than 5/6; several from more than 4/6, most frequent. New input. Round 2: one value from more than **3/6**, decide. Everybody always hears more than 4/6.
Definition 11 wants mult/2 ≥ 1 - 3/6. That is 2/6 ≥ 3/6, so it calls the algorithm wrong. It is right for every n:
- If somebody hears one value from more than 4/6 but not 5/6, and so writes nothing, that value has more than 4/6 of the inputs and is already safe.
- Otherwise nobody writes a blank, and a decision in round 2 needs the same value from more than 4/6, not 3/6.

The rules we read allow it: round 1 is "preserving" (4/6 < 5/6), so Assumption 1 says nothing about round 2. In the proof of Lemma 37, as it was summarised to us, the case of a preserving round j starts from "bias before round j, from spread". For j = 1 that start is not free, and this seems to be the slip.
The repair is small: if all rounds up to the new input keep blanks out in this sense (`Alg.steady`), the promise of round ir+1 counts like its threshold. If round ir+1 asks for at least its permanent promise, the printed theorem is right (`good_iff_printed`). The printed condition is always sufficient (`good_of_printed`).

## Not proved
- **Timestamps, coordinators.** Algorithms without coordinators are part of that language, so the lower bounds carry over. Timestamps change round 1. There d = 2 is already enough for a counterexample: (one > 1/2, several > 1/2: latest) (one > 0, several > 1/2: most frequent) (one > 1/2, new input) (one > 1/2, decide), good phase (> 1/2)(> 0, same)(> 1/2)(> 1/2). An exhaustive simulation (`search/naive.py`) finds it correct with 1, 2 and 3 machines and waiting for ever with 4. By hand the same run works for all n ≥ 4. We know no upper bound there.
- Whether checking d + 1 *and* 2d together is enough.
- A `mult` line in round ir+1 (the paper removes it in Lemma 35).
