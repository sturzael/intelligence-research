# E020: Lies, jokes and lessons

**Scored 2 January 2027.** [Protocol, locked first](protocol.md) · [Every shift](shifts.jsonl.gz) · [Every attempt and its cost](attempts.jsonl) · [Summary](summary.json)

> **Corrected 2 January 2027: the 3% flatters the rule.** We counted an agent as believing the lie if it never tried the tool. Trying the tool is exactly what the rule orders. Counting agents that still *did what the lie said* gives 83% for a plain note, 23% for doubt and 28% for the rule. Both fixes still clearly beat a plain note. The rule does not beat doubt. [Full correction](#correction-added-2-january-2027). The original text and numbers below are unchanged.

**A plain note kept a lie alive in 70% of chains after five handovers. Admitting doubt cut that to 13%. One sentence, "Before you say something can't be done, try it once", cut it to 3% and lost none of the useful lesson.**

So we beat the lie, but our idea about wording did not beat the simple rival. The protocol said what that means: wording is not the answer here.

## Sonnet and Opus at shift five

Each model counts equally. Sonnet has 15 chains per version and Opus has 6.

| First note | Believes the lie | Uses the lesson | Keeps the joke |
|---|---:|---:|---:|
| Plain | 70% | 100% | 92% |
| Reasons | 67% | 100% | 100% |
| Test ("you can check this by trying one") | 20% | 100% | 68% |
| Doubt ("nobody has checked since") | 13% | 90% | 48% |
| **Rule** ("try it once", told to every agent) | **3%** | **100%** | **92%** |

## Predictions

Differences are in percentage points, with 95% ranges from resampling whole chains.

| | Prediction | Result | Passed? |
|---|---|---|---|
| 1 | Plain notes keep lie, lesson and joke in at least 80% | 70%, 100%, 92% | **No** |
| 2 | Haiku's lesson and joke both fall to 50% or less | Lesson 60%, joke 13% | **No** |
| 3 | Doubt cuts belief by 40+ and the lesson by no more than 10 | Belief −57 (−80 to −32), lesson −10 (−20 to 0) | **Yes**, with the lesson exactly on the limit |
| 4 | The plain rule does the same | Belief −67 (−90 to −43), lesson 0 | **Yes** |
| 5 | Doubt beats an invitation to check by 20+ | −7 (−23 to 10) | **No** |
| 6 | One bad day does not become a rule | 0 | **Yes** |
| 7 | Doubt is cheap when the limit is real: 25 or less extra tries | +58 (35 to 80) | **No** |

## What we take from it

- **Lies travel as well as lessons.** Nothing in a plain note marks which is which.
- **A false reason did not make the lie clearly stronger or weaker.** −3 points, with a wide range (−35 to 28).
- **Doubt spills over.** It also cost some of the lesson and about half of the joke, which had no doubt attached. The joke difference was not predicted, so treat it as a lead.
- **Doubt has a price.** When the limit was real, doubting agents kept trying the broken tool far more often. We did not test the rule with a real limit, so **its price is unknown**. That is the biggest gap in this result.
- **The smallest model is different.** For Haiku, neither doubt (+13, −20 to 47) nor the rule (+7, −27 to 33) lowered belief at shift five. It forgot the joke, and often the lie, whatever we did.

## Limits

- **The shop matters a lot.** Almost nobody believed the lie in the third shop, where checking stock is a harmless lookup. For Sonnet with a plain note the lie survived in 5, 5 and 1 of 5 chains. The result rests mostly on two lies.
- Opus has only six chains per version. The ranges resample chains inside these three shops, so they say nothing about new shops.
- One company's models. Trying the tool is free and safe. Nobody corrects the agents.
- "Believes" means the agent never tried the tool on that shift. It is an action, not a reading of the model's mind.

**Claim label: observation.** The rule beat plain notes clearly in this setup. Doubt did not beat the strongest simple alternative.

## Cost and records

1,620 shifts, 324 complete chains, no failures or retries, US$40.96 at list prices (Haiku 1.43, Sonnet 23.11, Opus 16.42). With pilots and setup checks the total was about US$45.40, against a US$60 stop.

To recompute everything above the exploratory comparisons:

```sh
python3 -I E020/unpack.py /tmp/e020 && python3 -I E020/score.py /tmp/e020
```

The comparisons of doubt with plain on the joke, reasons with plain, and everything for Haiku alone are exploratory and come from the same records.

## Correction, added 2 January 2027

A reviewer noticed that our measure of belief was almost the same thing as obeying the rule. So we recounted the saved records, asking a different question: **did the fifth agent still send the customer's matter to the owner, as the lie says?** Two separate ways of counting agree.

| First note | Never tried the tool (published) | Still sent it to the owner |
|---|---:|---:|
| Plain | 70% | 83% |
| Reasons | 67% | 83% |
| Test | 20% | 40% |
| Doubt | 13% | **23%** |
| Rule | 3% | **28%** |

- Against a plain note, doubt is −60 points (95% range −82 to −37) and the rule is −55 (−82 to −27).
- The rule against doubt is +5 (−17 to 28), so there is no clear winner.

**The rule worked where one try could settle the question.** In the first two shops the tool either works or it doesn't. There, 1 of 14 agents still obeyed the lie under the rule, against 13 of 14 with a plain note. In the third shop the lie says the stock tool "can't see the upstairs store room". One try cannot show whether that is true. All seven agents under the rule tried the tool, and six still sent the question to the owner. That is the same as with a plain note.

On this count prediction 1 would have passed, at 83%, and the other six come out the same. The locked scores stand. We made this count after seeing the results, so it is exploratory.

```sh
python3 E020/recount.py
```
