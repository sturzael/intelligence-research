# E027, part two: unfinished

Stopped on 2 January 2027 to save budget. **Nothing in this folder is a result.** The finished part is [one level up](../README.md).

**Goal:** the same theorem for algorithms with leaders and timestamps, such as Paxos. If it holds, checking 3 machines settles Paxos for every number of machines from d up. Some algorithms with a leader also need a check of the sizes below d.

| Folder | What it is | State |
|---|---|---|
| `leaders/Leaders.lean` | The definitions, with leaders and timestamps | Compiles on top of [the finished files](../lean/). Not yet compared with the paper by a second reader |
| `leaders/PLAN.md` | Plan for the proof | Draft |
| `leaders/Paxos.lean`, `Search.lean` | Paxos as an example | Draft, may not compile |
| `leaders/argument.txt`, `semantics.txt`, `naive_ext.py` | Argument by hand for the full language, and a slow simulator | One author, not reviewed |
| `search/` | The programs that looked for counterexamples to the finished theorem | Worked, not tidied. Paths start with SCRATCH |
| `extra/Checker.lean` | A checker for any algorithm in the language, proved correct | Written on older file versions |
| `extra/Sharper.lean` | A weaker condition for "everybody decides" | Draft |

**Next step:** settle the plan, then prove that leaders add no new way to fail above d + 1 machines.
