# E027: unfinished work

Stopped on 2 January 2027 to save budget. **Nothing in this folder is a result.** The finished part is [one level up](../README.md).

## Leaders and timestamps
**Finished the same day in [E029](../../E029/).** What follows is the record of where it stood.

**Goal:** the same theorem for algorithms with leaders and timestamps, such as Paxos. If it holds, checking 3 machines settles Paxos for every number of machines from 2 up. Some algorithms with a leader also need a check of the sizes below d.

| File or folder | What it is | State |
|---|---|---|
| [`leaders/Leaders.lean`](leaders/Leaders.lean) | The definitions, with leaders and timestamps | Compiles on top of [the finished files](../lean/). Not yet compared with the paper by a second reader |
| [`leaders/PLAN.md`](leaders/PLAN.md) | Plan for the proof | Draft |
| [`leaders/review/`](leaders/review/) | Programs that test the steps of the plan on small cases, with their output | Stopped halfway. Compile without `-std=c++20` |
| [`leaders/by-hand/`](leaders/by-hand/) | An argument by hand for the full language (`argument.txt`), a slow simulator and the checks made with them | One author, not reviewed |
| [`leaders/Paxos.lean`](leaders/Paxos.lean), [`Search.lean`](leaders/Search.lean) | Paxos as an example | Draft, may not compile |

**Next step:** settle the plan, then prove that leaders add no new way to fail above d + 1 machines.

## Additions to the finished part
Both compile on top of the finished files. Nobody has reviewed them yet.

| File | What it is |
|---|---|
| [`extra/Checker.lean`](extra/Checker.lean) | A program that settles any algorithm of the basic language that repeats, with a proof that its answer is right for every number of machines |
| [`extra/Sharper.lean`](extra/Sharper.lean) | A weaker condition under which "everybody decides" needs only d + 1 machines |
