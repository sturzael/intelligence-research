# E033: The same question for a newer language. There d + 1 is not enough

**Settled 2 January 2027** for the core of the language. [Definitions](DEFS.md) · [Proof in words](PROOF.md) · [Lean files](lean/) · [Searches](search/) · AI agents wrote the proofs. Lean 4.24 checked every step.

**[E029](../E029/) showed that checking d + 1 machines settles every consensus algorithm in a 2017 language. We expected the same for a [2020 language](https://arxiv.org/abs/2004.09621), and 115,000 random tests had agreed. It is false. There the answer is 2d + 1, and no smaller number will do once d is 3 or more.**

Here 1/d is again the finest share in the rules. Correct means that no two decisions differ and every machine decides.

| | |
|---|---|
| Correct with 2d + 1 machines, or any larger number, means correct with every number | `cutoff` |
| For every d ≥ 3, one algorithm is correct with fewer than 2d machines and wrong from 2d on | `late_exactly` |
| For every d ≥ 3, a check with N machines settles all larger numbers exactly when N ≥ 2d + 1 | `check_exactly` |
| d + 1 is enough if no rule of the form "I heard only one value" fires on a single message before the new input is set | `cutoff_positive` |
| Whether an algorithm is correct can be read off its text | `solves_iff_good` |

## Why the two languages differ
The newer one has a rule that fires when a machine hears **several** values. That takes at least two machines. Two machines are more than 1/d of all only while there are fewer than 2d of them. So something that can happen in small systems stops happening at 2d, and an algorithm can depend on it. The 2017 language can't tell "several" from "one or more".

**What it says about testing.** Our 115,000 random algorithms never hit the one combination that matters: a rule with share zero next to a rule about several values. Random tests agreed with a false claim. Trying to prove it found the hole.

## A possible gap in the 2020 paper
Its main theorem says that an algorithm is correct exactly when its text is "syntactically safe". As we read the definitions, the safe ones are correct, but for d = 6 there is a correct algorithm that isn't "safe" (`printed_not_necessary`). `solves_iff_good` is a repaired version. **We may have misread a definition:** the paper was read only through a page summariser, and the authors have not been asked. Compare the text before repeating this.

## Limits
- The core language only, without timestamps and leaders. With timestamps, d + 1 already fails at d = 2: a simulation finds an algorithm that passes with 3 machines and waits for ever with 4.
- Some captions in the paper suggest that shares of zero are not meant to be allowed. Without them d + 1 is enough.
- About 280,000 random algorithms agree with the repaired condition from 2d + 1 on. As above, that alone is weak evidence. The Lean proof is what counts.

**Claim label: supported,** for exactly the language in [Model.lean](lean/Model.lean).

```sh
(cp -r E033/lean /tmp/e033 && cd /tmp/e033 && ./build.sh)   # Lean 4.24.0 on PATH, about a minute
```
