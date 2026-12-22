# Where does improvement live?

Private brainstorming note · 21 December 2026 · No experiment run

**Can a system learn to notice what its own infrastructure has been hiding, and can the next model inherit that ability?**

A model reads the evidence the surrounding software gives it. That software chooses which events count as new, which memories return, which tools are available, when review happens and which outcomes cause another attempt. Those choices determine the examples from which the next revision learns. A system that improves those choices could learn across model replacements. A system that filters out its mistakes could look increasingly competent while losing the evidence needed to improve.

## A concrete thought experiment

A fictional studio receives two messages. The first requests a report. The second changes the deadline. A duplicate filter drops the second message. Every dispatched job succeeds. The studio still misses the deadline.

Three different capabilities are involved.

1. Correct the deadline once someone supplies both messages.
2. Discover that an important message went missing without being told which one.
3. Change the way missing evidence is discovered so a future model catches a different kind of omission, such as a cancelled order or a changed owner.

The third is the interesting one. A hard-coded exception for deadlines solves the first example and may do nothing for the others.

## Where the improvement might be stored

| Intervention | What a positive result would suggest |
|---|---|
| Keep the model fixed, replace the original harness with its revised version | The surrounding software carries a useful change. |
| Give the revised harness to an independently chosen model | Some of the benefit survives a change of model. |
| Swap harnesses between two independent development histories, testing both original pairings too | If familiar pairings outperform both swaps after accounting for individual model and harness effects, the interaction matters. Check interface compatibility first. |
| Give each model the same missing evidence and compare repair | Separates failure detection from ability to solve the reported problem. |
| Reset task-specific solutions and keep only the procedure for finding omissions | Tests whether a reusable way to investigate survives removal of answers. |
| Give older and newer procedures the same fresh starting system and budget to improve it | Tests whether the procedure itself has become a better improver. |

A fixed model paired with changing software can produce system-level improvement. If only the software changes, there is no evidence that the model weights adapted. If a later system starts stronger, that alone says little about the rate at which it can improve another system.

## The experiment most worth discussing

Create two independent histories in a small synthetic environment. One sees only the jobs its own rules let through. The other can spend a limited part of the same budget inspecting events it discarded. Compare both with a simple random audit and a fixed human-designed check. Keep a complete event record and scoring rules outside every agent's control. The full record is for scoring only.

After the first period, change the type of omission and swap the models. Preserve the infrastructure. Later remove the original incident examples. Measure verified obligations fulfilled across **all incoming events**, time until a new failure class is detected, false alarms, total audit cost and performance after handover. Count false alarms and unnecessary work so flagging everything cannot win.

The strongest negative result would be that random sampling explains the entire benefit. The strongest positive result would be that a different model inherits a way of detecting a new class of omissions faster, then uses the same budget to leave its successor a still better detection procedure. Repeat across fresh histories before claiming compounding. A one-time gain is useful engineering.

## Original SR-S proposal

Retain the small self-rewriting solver as a separate thought experiment. Its inherited state is a bounded search policy and a bounded library of reusable operations. Use small grid transformations with a fixed exact evaluator. Where possible exhaustively check the finite input domain. Use shortest known solution length or generator depth as a difficulty proxy. Neither measures Kolmogorov complexity.

- Separate developmental tasks, unseen ordinary tasks and unseen tasks that measure ability to produce improvements. Keep final assessments out of the selection loop.
- Compare the changing pair against a fixed policy with a growing library, a changing policy with a fixed library, an unchanging pair and random edits under the same budget.
- Compare successive generations from their own starting states and from the same neutral starting state. Record gains per unit cost, programs checked per solution, failures and old-task losses. Charge for edits, rejected candidates, library maintenance, scoring and independent verification.
- Treat three independent histories as an initial screen only. A single early jump, growing storage costs, benchmark specialisation or a tie with fixed-policy reuse should weaken or retire the recursive explanation. Report uncertainty. A null result alone does not establish publishability.

An exact verifier can judge a submitted solution. It cannot establish whether a system systematically avoided the problems it would fail. The external record of every assigned task connects the two ideas.

## Prior work and limits

- [Recursive Harness Self-Improvement](https://arxiv.org/abs/2607.15524) studies iterative revision of the agent loop.
- [Co-Harness](https://arxiv.org/abs/2607.22688) studies joint changes to model parameters and surrounding software.
- [Recursive self-improvement of AI research agents](https://arxiv.org/abs/2609.26457) motivates testing improvement of the improvement process.
- [Blind to What They Can Fix](https://arxiv.org/abs/2611.29807) separates unnoticed failures from failures agents can repair once alerted.
- [Evaluation Must Account For Compute and Behaviour](https://aclanthology.org/2026.eacl-long.163/) motivates charging for the cost of maintaining reusable tools.

The proposed combination of model replacement, missing evidence, removal of examples and the common-start comparison is a candidate research question. Priority is unverified. This note does not authorise execution, production changes or publication.
