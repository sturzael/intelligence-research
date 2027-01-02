# E020: Lies, jokes and lessons

**Scored 2 January 2027.** [Protocol, locked first](protocol.md) · [Every shift](shifts.jsonl.gz) · [Every attempt and its cost](attempts.jsonl) · [Summary](summary.json)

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
