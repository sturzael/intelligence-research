# E021: Does the improver improve?

**Scored 2 January 2027.** [Protocol, locked first](protocol.md) · [Every worker](workers.jsonl.gz) · [Every attempt and its cost](attempts.jsonl) · [Summary](summary.json) · US$9.10 with the pilot

**No. Six generations of handbooks made AI workers slightly better at the machines they knew and worse at unfamiliar ones. The likely reason is simple: each worker rewrote the handbook around its own machine, so the evidence never piled up.**

4,320 Claude Haiku 5.5 workers, 48 lines per version, no failures. Scores are out of 100.

| Handbook | Same maker | Changed | Different maker |
|---|---:|---:|---:|
| None | 75.6 | **72.2** | **72.1** |
| Claims, generation 6 | 78.2 | 71.0 | 68.3 |
| Records, generation 6 | 81.6 | 67.7 | 64.5 |
| Check, generation 6 | 80.1 | 66.2 | 67.9 |
| Our fixed expert advice | 70.4 | 68.7 | 72.8 |
| The maker's true laws | 97.2 | 52.3 | 74.0 |

## Predictions: one of five passed

| | Prediction | Result, with 95% range | Passed? |
|---|---|---|---|
| 1 | Claims beat no handbook by 10+ on the same maker | +2.6 (−1.6 to 6.7) | **No** |
| 2 | Claims do worse than none on changed machines | −1.3 (−5.3 to 3.0) | **No** |
| 3 | Records beat claims by 10+ on changed machines | −3.2 (−8.1 to 1.6) | **No** |
| 4 | Records beat an instruction to check by 5+ | +1.6 (−4.9 to 8.3) | **No** |
| 5 | On a different maker, no version gains more than 5 over generations | Claims −3.0, records −5.2, check −0.4 | **Yes** |

**No version met our sign of recursive improvement.** One went the other way: records handbooks got worse for unfamiliar machines as they aged, by 5.2 points (0.9 to 9.5).

## Why it didn't add up
We looked at this after seeing the scores, so these are leads, not tested claims. [Code](explore.py).

- **The evidence was thrown away.** After six machines, 32 of 48 records handbooks credited no belief with more than one machine. None credited any belief with five or six. Each worker replaced the handbook with notes about its own machine. (This is a keyword count, so it's approximate.)
- **What was inherited cost attention.** On the same maker, handbooks helped with the two shared laws (+21 and +16 points in how often they were used correctly). They hurt on the two dials that change every time (−9). When workers got those wrong, they repeated the last machine's answer about 53% of the time. Luck would give 33%.
- **Handbooks hurt where they didn't apply.** Workers were told the different maker's machines were not the ones in the handbook. The three versions together still scored 5.2 points below no handbook (1.8 to 8.5).

## What it means for the next test
A handbook that each worker rewrites is a memory that leaks. If improvement has to build up, **the record should be kept by the system and checked by something other than the worker.** That is a design to test next, not something this experiment showed.

## Limits
- **Our own expert advice didn't help either.** It scored +0.7 (−4.3 to 5.6) on a different maker and −5.2 on the same one. So we can't tell "the handbooks held no good method" from "this model can't use advice on method". Prediction 5 was easier to pass than we intended.
- One small model, one pretend world, six generations and 120 words.
- Nothing picked out the better handbooks. This was inheritance without selection.

**Claim label: observation.**

```sh
python3 -I E021/unpack.py /tmp/e021 && python3 -I E021/score.py /tmp/e021 && python3 -I E021/explore.py /tmp/e021
```
