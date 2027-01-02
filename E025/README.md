# E025: Pass on the improver, or pass on the solver?

**Scored 2 January 2027.** [Protocol, locked first](protocol.md) · [Code](run.py) · [Raw scores](raw/) · [Every comparison](score.txt) · US$0, no AI model

**Hand down what was learned, not how to learn. On real Lean theorems in subjects it had never seen, an inherited solver had proved 78.8% after 10 generations. No inherited improver got past 77.8%, even after 1,000. All three predictions passed, in all five groups of subjects.**

A system that improves itself can hand its successor two things: a trained solver, or a good way of training one. Here both got the same amount of work on practice subjects, and then grew on unfamiliar ones. The table shows the share of exam theorems proved.

| What is handed down | After 10 | After 100 | After 1,000 | Average of five |
|---|---:|---:|---:|---:|
| **A trained solver** | **78.8%** | **79.1%** | **80.4%** | **79.4%** |
| An improver, judged 1 generation ahead | 72.3% | 76.5% | 77.8% | 75.8% |
| An improver, judged 10 ahead | 71.4% | 76.2% | 77.4% | 75.3% |
| An improver, judged 300 ahead | 66.3% | 74.6% | 77.0% | 73.1% |
| An improver, judged by the solver it just made | 63.6% | 73.8% | 76.4% | 71.8% |
| Nothing, boldness set by hand to the value that did best on average | 64.0% | 73.8% | 76.4% | 71.9% |
| An improver picked by luck | 57.9% | 64.7% | 70.5% | 64.3% |

Boldness is how big a step the solver takes when it learns.

## Predictions

| | Predicted | Result, points | Groups |
|---|---|---|---:|
| 1 | The inherited solver beats the improver judged 10 ahead | **passed**, +4.1 (1.9 to 6.3) | 5 of 5 |
| 2 | From 10 to 1,000 generations, a boldness chosen by looking 1,000 ahead gains more than one chosen by looking 10 ahead | **passed**, +5.6 (1.8 to 9.5) | 5 of 5 |
| 3 | An improver judged by its descendants beats one judged by the solver it just made | **passed**, +3.5 (1.9 to 5.1) | 5 of 5 |

## What we take from it
- **The head start lasts.** The solver led by 7.4 points after 10 generations and still by 3.0 after 1,000. On theorems with no near-twin in the practice set it led by 6.0 on average.
- **Look as far ahead as you will use it.** A short look picked steps that were too bold: good early, worse later. In [neural networks](https://arxiv.org/abs/1803.02021) a short look goes wrong the other way and picks steps that are too small.
- **A rule of thumb nearly matched the best improvers.** "Be bolder with the moves that work most often" took a tenth of the work and came within a point of the improver judged 10 ahead (0.9, range −0.5 to 2.3).

## Limits
- **This is not recursive self-improvement.** Nothing here improves its own way of improving without end.
- The solver never looks at the theorem. What it inherits is which moves tend to work in this library, and most of these theorems are easy.
- We did not test handing down both at once. That may be best.
- One library, 13 families of theorems in five groups.
- The idea is not new. In image recognition, [passing on good features explains most of what "learning to learn" gains](https://arxiv.org/abs/1909.09157), and [a fixed representation with a simple classifier beats special methods](https://arxiv.org/abs/2003.11539). We read only the abstracts.

**How it was checked:** a [second program](again.py) that shares no code with ours recomputed the three results from the raw scores and grew the solvers of four arms again with other random numbers. Everything matched within luck.

**Claim label: supported,** for this small world of real theorems. Needs gcc, Python 3 and numpy:

```sh
cd E025
python3 check.py             # the compiled loop against a slow count
python3 score.py raw         # the tables above
python3 again.py raw table   # the three predictions, by the second program
```
