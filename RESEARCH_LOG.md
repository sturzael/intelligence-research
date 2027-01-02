# Research log

Read the newest entry first. [Plan](PLAN.md) controls what can run.
[Evidence](EVIDENCE.md) records claims and limits. [Checkpoint procedure](METHODOLOGY.md#save-work-as-it-happens).

## 2 January 2027 · Open research programme, cycle 0

Branch `claude/e028-inherit-both`, started from `752288f`. Elliot asked for
work on this branch with a ceiling of US$420 of Claude Duet credit, then
widened the brief to independent discovery cycles on recursive
self-improvement and on open questions from published research. He did not
choose a design. The choice of questions and tests below is Claude's.

- **Credit.** The account figure was $66 when work began and $68 at the
  first check here. It is shared with other uses of the account, so it
  overstates the cost of this work. Stop at a reading of $486.
- **Branches.** Every other branch head is already an ancestor of
  `discovery/lean-pilots`, so nothing was missing and no merge was needed.
  Checked with `git log discovery/lean-pilots..origin/BRANCH` for all six.
- **Foundations rechecked.** E025: score.txt reproduced byte for byte,
  check.py and again.py passed. E027: all files accepted by Lean 4.24.0
  from a clean copy in 36 seconds.
- **Next.** Two tracks. E028 asks whether skill at improving solvers
  carries over to improving improvers, which is what recursion needs.
  E029 returns to the unfinished half of E027, leaders and timestamps.

## 2 January 2027 · Combined research record

Integrated discovery revision `4fa02d1` with `631f81e` from
`claude/friendly-curie-99hm9o`. Both sets of evidence and the budget
qualification survive. E021 is now included. The earlier snapshot below
predates scoring. No new training or paid work.

- [E025](E025/) is scored. In a clean copy, running
  `python3 -B score.py raw` inside E025 reproduced score.txt exactly.
  This verifies aggregation, without retraining.
- [E027](E027/) passed `bash E027/lean/build.sh` with Lean 4.24.0 in a
  clean copy. The 20 dependency reports contained no proof gaps.
  The result is limited to the formal model. Priority remains open.
- **Resume** at [the next test](PLAN.md#the-next-test). Define what the
  learner can change and how to measure a causal gain before scoring.
  E026 is unfinished and R06 is unscored.

## 2 January 2027 · Earlier branch snapshot

**Verified at a187081.** [E024 and E025 review](reviews/2027-01-02/)
includes the exact commands, checks, budget discrepancy and output.
E024 passed. E025 has a locked protocol, no scored result in this snapshot
and two methods with different actual budgets. No scored run started here.
E021 lives on a [separate branch](https://github.com/sturzael/intelligence-research/tree/884607464dd9747cc544f41f3062e69907205462/E021).
No branches merged. Verification cost US$0.

**Earlier handoff, superseded.** Fetch the latest heads. Check for E025 results before
considering any execution. Compare actual work against the locked predictions.
For the separate discovery track, R06 has its mathematical prerequisite.
Its protocol, control choices and cap remain open in [the plan](PLAN.md).
No R06 learner has been scored.

## 2 January 2027 · Preserving the proof search

**Verified at cf6677e.** All workspace copies of R01–R05 fits, transfer data
and recorded timings matched the tracked records byte for byte. Recovered
[two proof-search scripts](discovery/representation/experiments/R05/derivation/).
Their outputs reproduced from a clean checkout. All eight selected pairs
match the [Lean certificate](discovery/representation/proofs/AffineLimit.lean)
in order. The [original verifier output](discovery/representation/verification/0acd899.txt)
at 0acd899 records 40 dependency reports, nine top-level checks and nested
replays. These are checks of existing work. External cost US$0.

## 1–2 January 2027 · Retrospective discovery index

Reconstructed from the committed records. The hashes below identify the
published stages on this branch. Use `git show HASH` to inspect a stage.
The original dates and status of each protocol remain in its own folder.

| Stage | Why the direction changed | Revision |
|---|---|---|
| [D01–D09](discovery/) | The apparent win from choosing methods disappeared with irregular returns. | 7e7b881 |
| [D10–D12](discovery/D12/) | Short descriptions could cost more to search. Unsafe rewrites made verification necessary. | 18e5613 |
| [D13–D16](discovery/representation/review.md) | One bit sufficed under fixed assumptions. Refitting still cost fewer counted moves. | 59d770d |
| [R01](discovery/representation/experiments/R01/) and [R02](discovery/representation/experiments/R02/) | The new swap defeated additive counts. A safe formula rejected 158,439 good pairs. Local protocols preceded scoring, public import followed it. | 55a0998 |
| [R03](discovery/representation/experiments/R03/) | Supplying the gap made two bits sufficient. Four of 62 tied fits failed transfer. | b8d85c1 |
| [R04](discovery/representation/experiments/R04/) | All six guided renamings succeeded. One random search hit its limit. | 2f701e4 |
| [R05](discovery/representation/experiments/R05/) | One more move broke the counters. The repair tied a cold restart. | 8500029 protocol, 769e510 fit, 99c11bc transfer, 51f19a0 proof, 817eefd bounds |
| [Memory limits](discovery/representation/proofs/) | The one-pass implementation and longer counterexample were derived after scoring. | cdbe027 |
| [Local moves](discovery/representation/proofs/LocalGate.md) | One larger ring suffices under the move cap. This makes the old cost comparison inconclusive. | 0acd899 |

Earlier work, including missing records, is indexed in [Evidence](EVIDENCE.md).
