# E029: How many machines must you check, with leaders, timestamps and coin flips?

**Proved 2 January 2027.** [Lean files](lean/) · [Independent checks](check/) · [The same question without leaders](../E027/) · AI agents wrote the proofs. Lean 4.24 checked every step. Not yet read by an outside expert.

**A 2017 paper showed that a consensus algorithm in its language is right for every number of machines if it is right with 2d + 1. We prove that d + 1 is enough, for the paper's whole language: leaders, timestamps and coin flips included. d + 1 is also the best possible. For Paxos that means 3 machines instead of 5.**

Here 1/d is the finest share in the algorithm's rules. Paxos waits for "more than half", so d is 2. [E027](../E027/) proved this for the basic language, without the three extensions.

| | Machines to check | Where |
|---|---|---|
| The whole language | d + 1 is enough, if n ≥ d | `coin_cutoff` in [CCutoff.lean](lean/CCutoff.lean) |
| Leaders and timestamps | the same | `led_cutoff` in [LCutoff.lean](lean/LCutoff.lean) |
| Is d enough? | **No**, for every d ≥ 2. One counterexample is Paxos deciding on a single vote: right with 1 and 2 machines, wrong with every larger number | `hasty_exactly` in [LLimits.lean](lean/LLimits.lean) |
| Which numbers does the check cover? | With leaders, exactly n = 1 and n ≥ d | `covered_exactly`, same file |
| Paxos | 3 machines settle every number | `paxos_all` in [Paxos.lean](lean/Paxos.lean) |
| Ben-Or's coin-flipping algorithm | 3 machines settle every number | `ben_or` in [BenOr.lean](lean/BenOr.lean) |

"Right" means that no two decisions differ, every machine decides, and only inputs are decided. Coin flips can break the third one, so there it must be checked too (`non_triviality_is_not_free`).

## What the paper left open
[Marić, Sprenger and Basin](https://link.springer.com/chapter/10.1007/978-3-319-63390-9_12) proved 2d + 1 and wrote that lowering the factor 2 "might be possible". Our result lowers it to 1, the lowest it can go.

**A gap for very small systems.** As we read it, their theorem says that a check with 2d + 1 machines covers *every* number. With leaders that is not so below d. For every d ≥ 3 we give an algorithm that follows the rules, works with d or more machines, and can disagree with 2 (`small_exactly`). The reason is small: with fewer than d machines a single vote can exceed the share 1/d. Nothing changes for majority voting, where d is 2. This is our reading of the thesis, and the authors have not been asked.

## Why it works
E027 showed that a large group can be shrunk so that two groups always fit into d + 1 machines. Three may not. A leader only helps: after it has spoken, one value is left.

1. **Follow.** The small system copies what the large one does, phase by phase.
2. **Or set a trap.** Where it can't copy, it can decide one value while nearly all inputs turn to the other. The next decision then disagrees, or nobody ever decides again.

So every failure of a large system shows up with d + 1 machines, though not always as the same kind of failure.

## How it was checked
- **Three programs accept the proof.** Lean 4.24 checks all files. [nanoda](https://github.com/ammkrn/nanoda_lib), which shares no code with Lean, and the newer Lean 4.37.1 each accept the 5,503 definitions and theorems behind the leader, timestamp and Paxos results. Both refuse eight planted fakes. [Output](check/out/kernels.txt)
- **A search for counterexamples** played out 62,000 random algorithms with d up to 4 and up to 5 machines. None goes against the theorem. 5,575 of them work with d machines and fail with d + 1, so the search can see failures. [Output](check/out/slow.txt)
- **The definitions** were compared with the thesis page by page by an agent that had not written them. It found no mistake. Coin flips rest on one reading of the thesis and a comparison with a simulator from the same reading.
- **Nothing is empty.** Runs exist for every number of machines, and Paxos reaches a decision in all of them once one phase goes well (`paxos_decides`).

## Limits
- Yes/no inputs. The paper extends its result to more values under one more rule, and we did not formalise that step.
- Rounds in lockstep, one leader per phase, every machine a voter. Machines never lie. Crashes are modelled as lost messages. For a decision, one phase must reach every machine.
- With coin flips we prove "everybody decides once a lucky toss comes", as the paper does. That a lucky toss comes with probability 1 is outside both.
- **Prior work.** We found no earlier proof of d + 1 for a language with leaders or timestamps. That was one search, and its reading of the papers was partial. Closest: [Balasubramanian and Walukiewicz, 2020](https://arxiv.org/abs/2004.09621), who characterise correct algorithms in a different language, and [Goel and Sakallah, 2021](https://arxiv.org/abs/2108.08796), whose tool settles on 3 voters for Paxos safety. An expert should check whether the result follows from known work, and whether [Leaders.lean](lean/Leaders.lean) and [Coins.lean](lean/Coins.lean) say what the paper means.

**Claim label: supported,** for exactly the language in those two files.

```sh
bash E029/lean/build.sh   # Lean 4.24.0 on PATH, about 2 minutes
```
