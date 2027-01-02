# Observation · Fewer words, more work

On five tiles, frequent pairs selected LS and SL. Minimising total search
cost among the 15 libraries selected SL and SR (swap then turn left or
right). A primitive sweep took 351 move applications. Evaluating the 15
alternatives cost 11,522 more. Test-time means per target:

| Size | Vocabulary | Words | Move applications | Compiled calls |
|---|---|---:|---:|---:|
| 6 | Primitive | 8.53 | 804 | 804 |
| 6 | Frequent | 5.81 | 1,491 | 1,066 |
| 6 | Cost-trained | 5.42 | 1,416 | 1,012 |
| 7 | Primitive | 12.29 | 5,979 | 5,979 |
| 7 | Frequent | 8.39 | 11,657 | 8,327 |
| 7 | Cost-trained | 7.75 | 11,231 | 8,023 |

Both beat the median library but lost to primitives at both sizes.
Breadth-first search tried more moves per state. Charging each two-step
word as one call didn't reverse the loss. Each row in raw.jsonl sums
first-discovery counts over all targets including the starting state.
A single sweep supplies those counts because forward order is independent
of the target. Verification and dictionary bookkeeping are excluded.
