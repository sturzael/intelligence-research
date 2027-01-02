# E025: Pass on the improver, or pass on the solver?

**Protocol locked 2 January 2027. Not scored yet.** [Protocol](protocol.md) · [Tuning record](tuning.jsonl) · [Code](run.py) · US$0, no AI model

A system that improves itself can hand its successor what it has learned, or how it learns. This experiment compares the two at equal work, on real theorems from Lean's own library, in subjects neither has seen. It also asks how far ahead to look when you choose between improvers.

The scored run follows. The result will replace this page.

To build the compiled part, see the theorems and check the code (needs gcc, Python 3 and numpy):

```sh
cd E025
python3 lab.py      # the theorem families
python3 check.py    # the compiled loop against a slow count
```
