# What can a group of AIs learn together?

Research ideas · No runs approved. The names describe behaviours we can measure. We don't need to assume the agents have human motives.

Imagine a small island where agents must work out which crops grow where. They can inspect soil, plant a seed, observe what happens and leave instructions. Each action costs something. Every few seasons, a new generation arrives. Sometimes the climate changes.

**Can the last generation discover something the first generation couldn't, even when every newcomer starts with the same model?**

## Native speakers

Separate two questions. **Will a code emerge?** Begin with independently initialised learners trained from scratch. Give one the soil readings and the other the weather forecast. Reward the harvest alone. Give them an empty channel with arbitrary symbols. Compare with a blocked channel and a world where both already see everything. Shuffle messages across trials at test time. A drop in harvests suggests the messages carry useful information. It doesn't establish a language with grammar.

**Can someone else learn the code?** Would a group learn faster if it could invent its own way of describing the island? For instance, one symbol might express “this crop survives a cold night only if the soil is dry”. Can a newcomer use that symbol in a combination nobody has tried?

Compare ordinary language, a fixed table of measurements, invented symbols, continuous neural messages and an agent-chosen format that can change over time. Use learners that support the relevant channels. Count the cost of learning a decoder and limit message size in bits, including numerical precision. Start with language and the fixed table before adding the harder comparisons.

Test familiar partners, a newcomer with a small teaching budget and an isolated learner after messages disappear. Score correct predictions on unseen combinations and the cost of learning a new island. If only the original pair benefits, we have evidence of coordination. Teaching a stranger is a separate achievement.

[Our earlier digit experiment](How-Does-Intelligence-Improve.md) gives us a reason to keep the simple baseline. A fixed image code beat the learnt code even after calibration.

## Artificial childhood

Does choosing your own experiments change what you learn? Pair an explorer with a learner that sees a replay of the same actions and outcomes. Give both equal time to reflect and organise memories. Compare them on a new island without access to their old notes. Then repeat with notes and tools restored to see where any advantage survives.

## The last founder

Replace one agent each season until every founder is gone. Compare groups that can teach newcomers with groups that inherit only a shared notebook, groups that start fresh and a single long-lived agent with the same total budget.

Give each generation an unfamiliar problem. Measure the cost of its first verified new discovery beyond what it inherited. Check whether the advantage grows across replacements. Passing on yesterday's answer shows preservation. Falling discovery costs on new problems would justify a harder follow-up.

## The confident majority

Four agents repeat a planting rule copied from the same observation. A fifth has fresh evidence against it. Does the group recognise that four reports can have one source?

Randomly show or hide the source history. Include cases where the lone dissenter is wrong and cases where the four reports really are independent. Measure correct group decisions, extra checks and how long a false rule survives.

## The retired expert

An agent earns a strong reputation in one climate. Move everyone to a different climate where its advice sometimes fails. Compare named advice, anonymous advice and advice shown with a record of when it worked. Keep the underlying messages identical.

How many failed harvests pass before the group checks the advice? Keep a stable-climate comparison to measure the cost of abandoning a good expert too quickly.

## Two islands

Let two groups develop conventions independently, then swap one member. Compare a shared dictionary, a demonstration and a short period of joint work at equal cost. Can the visitor teach a useful discovery to the host group? Test the hosts again after the visitor leaves. Track both successful transfers and mistakes caused by familiar symbols with different meanings.

## Which question comes first?

For behaviour in existing models, start with **the confident majority**. A tiny simulation can separate copied evidence from independent confirmation. For emergence, start with the split observations in **Native speakers**. For cumulative learning, try **the last founder** with a fixed language before changing how agents communicate. That gives Native speakers a fair comparison.

Before any run, check prior work, freeze the scoring rules and reserve unseen worlds. Match total compute across the whole group, including communication, tool creation and teaching. Use independent worlds as repetitions. Record failures and costs alongside wins. A group improving at farming alone would leave recursive self-improvement an open question.
