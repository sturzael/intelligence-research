# Teach me when I'm wrong

> The ambition is to discover new ways of building intelligence, rather than becoming exceptionally knowledgeable about how everyone else is building it.

**Current plan · 22 December 2026** · B01-A closed. B02 proposed. [Prior experiments](How-Does-Intelligence-Improve.md) · [Literature](LITERATURE-REVIEW.md) · [Backlog](IDEAS.md)

## Roadmap

| Stage | Capability to build | Evidence needed to move on |
|---|---|---|
| Discovery | Find a cheap way to expose a wrong assumption. | Beat the strongest simple alternative on hidden worlds after costs. |
| Learning | Teach a learner to construct a new check. | The gain survives removal of the teacher and notes. |
| Representation | Transfer a concept without making it harder to correct. | A new recipient learns faster and revises the concept when evidence changes. |
| Perception | Construct an informative measurement from available actions. | A replacement can rebuild the measurement for a different problem. |
| Collective intelligence | Preserve useful methods after every founder leaves. | New discoveries cost less than with a notebook or one continuing learner. |
| Compounding | Improve how successive groups teach. | Later groups repeatedly produce better teachers from identical starting conditions. |

Only discovery is under consideration. The other stages are conditional. Use the decision table below to choose one follow-up. If cost or a simpler explanation defeats a proposal, record it and move on.

## First decision

Build a way for a learner to pass on **how to check a discovery**. Give the recipient a new problem, take the teacher away and measure the cost of getting the right answer. This is our first build. The [ideas register](IDEAS.md) holds alternatives.

Imagine a grower who has only ever seen wet fields in the shade. Every successful harvest supports two explanations. A successor could inherit a thousand photos and still plant the wrong crop. One sunny, irrigated plot could settle it. Can the grower teach the successor to find the equivalent of that plot in a place neither has seen?

## What the earlier experiments changed

| What happened | Design decision |
|---|---|
| In E001-H, an experienced network corrected an error in 24 steps. A fresh network with rescaled weights took 23. | Match starting state. Change only what travels between learners. |
| In E014-P, a fixed image code beat the learned code. In E015-A, a simple pixel classifier led after the lesson was removed. | Start with a simple hand-written method. Remove the teacher. Test the learner again after removing the method. |
| E016's pruning rule lost to a fixed order. E017 and E018 have summaries only. | Give fixed strategies the same budget. Save the full record from the first run. |
| Prior studies already demonstrate communication and cultural accumulation. | Ask what happens when a useful inheritance becomes misleading. |

[Experiment report](How-Does-Intelligence-Improve.md) · [Replication and corrections](reviews/2026-12-22/README.md) · [Closest papers](LITERATURE-REVIEW.md)

## Build 1 · A rule that comes with a test

The proposed invention is a short procedure that travels with a rule. It records what varied together in the original observations, which alternative explanations still fit, and how to choose a measurement that could change a decision. It must work without the teacher or access to the simulator's answers.

1. **Build the world.** Start with binary properties such as moisture, shade and soil. Generate paired histories where different hidden rules predict identical harvests. Allow a limited number of paid trials before planting a larger batch. An external scorer sees every outcome. The learner sees only its history and purchased observations.
2. **Build the procedure.** Derive plausible rules from visible examples. Identify where they recommend different planting decisions. Estimate how much each trial could reduce future losses, subtract its price and choose the best affordable trial. Stop when no trial appears worth its cost. Use the same candidate rules and prior information for every planner.
3. **Try to beat it cheaply.** Compare no advice, the rule alone, successful examples, a fixed checklist, random trials and maximum disagreement. Include an ordinary expected-value-of-information planner. Our proposed procedure resembles that planner. If they make identical choices, treat it as a baseline and drop any claim of a new algorithm.
4. **Isolate the inheritance.** Give the same planner either the inherited record, the raw history or a shuffled record of equal size. Compare with a recipient that reconstructs the record locally. Charge for construction, transmission, interpretation and testing. Only information derived from the common history can be sent.
5. **Break the shortcut.** Independently vary whether the rule changed and whether the labels changed. Give all learners the same calibration examples. Include stable worlds where needless checking costs money, worlds where one trial settles the issue and worlds where no available trial can settle it.

**First deliverable.** A small local simulator, a separate scorer, a baseline comparison and a trace showing why each trial was chosen. No paid models needed. Start with tiny worlds where exhaustive search can calculate the best affordable strategy. If a simpler planner already reaches that ceiling, close this version. Do not make its job harder just to give our method a win.

## Work queue for the Intelligence Research Loop

| ID | Work | Decision |
|---|---|---|
| B01-A · Complete | Build the simulator and independent scorer. Enumerate tiny worlds, including identical histories with opposite best actions. Compare no test, fixed tests, random trials, disagreement and an ordinary value-of-information planner against exhaustive planning. | Do the controls work, and is there room to improve? Report the remaining gap. Stop this version if the practical baseline is already optimal. |
| B01-B · Not triggered | Implement the transferable record only if a gap exists. Compare against raw history, reconstruction, successful examples and shuffled records. | Does the record change which trial is selected and reduce total loss? Reject equivalent methods. |
| B01-C · Not triggered | Freeze the protocol and evaluate untouched families. Repeat promising results independently in a second domain. | Advance, narrow, close or report uncertainty under the criteria below. |

B01-A is a development check. For each matched pair, hide which of two equally likely rules is true. In one case an affordable trial distinguishes them, in another it cannot, and in a third the test costs more than its expected benefit. The planner knows the prior and available actions. Only the scorer knows the realised rule. Exhaustive planning must use the same information as the learner. Keep the informed farmer separate as the loss reference.

**Every cycle** starts with the latest verified record. Identify the assumption most likely to be wrong, check the closest competing method, build the smallest useful comparison, try to break it and save a reproducible decision. Continue through dependent checks within budget. No retrospective changes to scoring. Every sixth cycle review unresolved assumptions and close exhausted branches.

## B02 · Which clues belong together?

[The B01-A diagnostic](EVIDENCE.md) left no room for improvement over simple methods. Close that version. Next, mix single clues, complementary pairs and irrelevant observations. Vary the number of distractors. Compare fixed pairs, ordinary two-step planning and local reconstruction from the same history. Measure planning work as well as trial losses. Freeze a new protocol before scoring. Stop if inexpensive controls saturate the task. No B02 results yet.

## How we decide

**Primary outcome.** Count lost harvest against a farmer who knows the rule, plus the harvest spent on trials. Lower is better. Compare paired worlds against the strongest baseline selected on development data. Report training and execution costs separately at matched compute limits. Show how many handovers it takes to recover the cost of building the method.

**Before scoring.** Use a development pilot to check that the task has room for improvement. Freeze the candidate methods, world generator, unseen rule families, test costs, mix of stable and changed worlds, compute cap, minimum worthwhile saving and sample size in a protocol. Set the saving from the cost of deploying the method. Use pilot variability to size the study. Hold out entire world families. Keep their outcomes sealed until choices are fixed.

**Advance** only if the lower bound of a paired 95% interval for savings across independent worlds exceeds the frozen target and total costs fit the cap. Report each world type separately. Show the change frequency at which the method pays for itself. Confirm on a second domain before claiming transfer across domains.

**Stop or narrow** if a simple method ties, shuffled records work equally well, the gain depends on familiar labels or the extra compute consumes the saving. If uncertainty spans the target, report an inconclusive result. If learners can infer a balanced hidden rule in indistinguishable worlds above chance, investigate leakage before interpreting any result.

## What the result unlocks

| Finding | Next build | Ideas it brings together |
|---|---|---|
| The procedure helps, but only while available | Remove it after practice. Test whether a fresh learner can design a new check without help. Compare active practice with replay. | Artificial childhood, model handover, E015 |
| The learner understands the rule but struggles to revise it | Give equally informative lessons in fixed symbols, examples and an invented code. Count contrary observations needed to change a decision. | Native speakers, Two islands |
| Available measurements cannot distinguish the rules | Allow combinations of simple actions. Transfer a reading, a tool or its construction method, then change which measurement matters. | The telescope, E019 |
| Gains survive withdrawal and a second domain | Let independently initialised learners choose what to transmit. Replace every founder. Compare teaching against a shared notebook and one long-lived learner at equal total cost. | The last founder, The retired expert, Inherited suspicion |
| Later groups consistently teach better | Give each group identical fresh learners and equal budgets. Measure whether those learners can teach a further cohort more efficiently on unseen tasks. Compare fixed teaching, random edits and growing libraries. | SR-S, Sight against skill |

Keep source tracking and a sealed record of missed evidence as controls from The confident majority and The blindness ratchet. Leave the [earlier programme](RSI-PROGRAMME.md) parked. No parallel civilisation simulation is required for the first decision.

## Record every decision

For each build, keep the protocol, code, environment, seeds, raw outcomes, failed runs, costs and an independent replay check together. Update [the evidence review](EVIDENCE.md) with what we built, what beat it, what survived and the next decision. Label scripted results, learned behaviour and replication across architectures separately. A single successful handover establishes transfer in that setting.
