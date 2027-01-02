# E027: How many machines must you check to trust a voting algorithm?

**Proved 2 January 2027.** [The proof in plain words](PROOF.md) · [Lean files](lean/) · [Independent checks](check/) · US$0. AI agents wrote the proofs and Lean 4.24 checked every step.

**Databases and cloud systems let machines vote, so that they agree even when messages get lost. A bug may show up only with many machines, and nobody can check every number. For one well-known family of voting algorithms, checking d + 1 machines settles it for every number. Checking d does not.**

Here 1/d is the finest share in the rules. If a rule says "more than two thirds", d is 3, and 4 machines are enough.

In 2017 [Marić, Sprenger and Basin](https://link.springer.com/chapter/10.1007/978-3-319-63390-9_12) proved that 2d + 1 machines are enough. They said it might be possible to lower the factor 2, and gave a reason why fewer than d + 1 should not work. In the basic version of their language, d + 1 is the answer.

| What you check | Machines you need | How we know |
|---|---|---|
| **No two decisions differ, and everybody decides** | **exactly d + 1** | Lean, for every d ≥ 2 |
| No two decisions differ | exactly d + 1 | Lean, for every d ≥ 2 |
| Everybody decides, on its own | exactly 2d + 1 | Lean for "no fewer", their paper for "enough" |
| Everybody decides, if no round uses "smallest" and "only value" side by side | d + 1. Above d, the number makes no difference at all | Lean |

## Two published algorithms, now proved for every number of machines
Lean's kernel goes through everything a few machines can do, and the theorem covers all other numbers.

| Algorithm | Machines checked | The 2017 theorem asks for |
|---|---:|---:|
| One-third rule | 4 | 7 |
| Uniform Voting | 3 | 5 |

The promises about the network are the authors' own. Both algorithms were known to be correct. What is new to us is how little has to be checked.

## What we take from it
- **Check both properties together and you need fewer machines.** A large system that waits for ever may show up in a small one as two different decisions. Whoever checks only the waiting misses it.
- **One machine fewer and the check is worthless.** Some algorithms work with up to d machines and fail with every larger number, in both ways. The authors gave the reason in 2017: with d machines, "more than (d − 1)/d of them" means all of them.
- **More machines are not always a better test.** With d = 3, a check of agreement alone with 6 machines misses a fault that 4 machines show. When both properties were checked together, every size from d + 1 to 15 did equally well in our search (d up to 4). We have not proved that part.
- **A proof can turn a finite check into a guarantee without end.** That is what we would want for self-improving systems too. It works here because every rule is known exactly. For a loop with known rules, [E024](../E024/README.md) gives the length of the check. We know of no such number for a real AI agent.

## What it saves
In one round with n machines there are 2^(n × n) patterns of lost messages. For a two-thirds rule that is about 563 trillion with 7 machines and 65,536 with 4. In practice the gain is small for d = 2 or 3: the authors' own tool needed less than two seconds with 2d + 1 machines. It matters more for larger d.

## How it was checked
- **Two other proof checkers** accept all 4,781 definitions and theorems that the files rest on: [nanoda](https://github.com/ammkrn/nanoda_lib), which shares no code with Lean, and the newest Lean, 4.36. Both refused six fake proofs that we planted.
- **A search for counterexamples** covered every algorithm and every number of machines at once, for d = 2 to 7. It found none. The same search does find faults when the small system has only d machines. [Programs and results](check/search/)
- **A slow, simple program** written from the definitions tried 2,000 random algorithms with up to 4 machines. None goes against the theorem. [Code and output](check/)
- **The definitions** were compared with the paper rule by rule. They are the paper's basic language, or slightly wider. A [second version](check/paper/), written from the paper by an agent that had not seen ours, gives the same answers.

[All checks, and how to run them](check/README.md)

## Limits
- **One language.** Everybody sends to everybody, in rounds, and messages can get lost. Machines never lie. The full language also has leaders, timestamps and coin flips, which [Paxos](https://en.wikipedia.org/wiki/Paxos_(computer_science)) and others need. A handwritten argument and a search suggest that d + 1 works there too, if you also check the sizes below d. That is not proved in Lean. **Later the same day:** [E029](../E029/) proves it.
- **Yes/no inputs.** The authors show how to get from there to any inputs, for algorithms that obey one more of their rules. That step rests on their paper.
- **It is not true for every language.** The language of [a 2020 paper](https://arxiv.org/abs/2004.09621) is wider in another direction. There we found two algorithms with d = 2 in which one property first fails with 4 machines, not 3. For both properties together, d + 1 was enough in 115,000 random algorithms. That is not proved. **Corrected the same day: it is false.** [E033](../E033/) finds the exact answer there, 2d + 1.
- **Parts were known, and we may not be the first.** The 2017 authors named d + 1 as a suspicion. [Others](https://arxiv.org/abs/1408.5962) guessed in 2014 that a few voters are enough for Paxos. Tools found 3 servers for part of [Raft](https://doi.org/10.1016/j.scico.2020.102517) and 3 voters for [Paxos](https://arxiv.org/abs/2108.08796), each for one property. For algorithms that also fit the 2020 language, d + 1 follows from its main theorem in about half a page. We did not find d + 1 stated or proved for the whole 2017 language. Two related papers could be read only as abstracts.
- Cutoffs like this are an old idea, and machine-checked ones exist, such as [Leslie](https://github.com/rupakm/leslie) for simpler voting.

**Claim label: supported,** for exactly the language in [Model.lean](lean/Model.lean). To check it yourself with [Lean 4.24](https://github.com/leanprover/lean4/releases/tag/v4.24.0), in under a minute:

```sh
cd E027/lean && ./build.sh
```
