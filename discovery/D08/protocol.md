# D08 · Can feedback select a cheaper method?

[D07](../D07/) failed on a square law and alternating rules. After seeing
that result we propose choosing between update, cache and bits using the
last eight episodes of query costs, with ties in that order. Because every
method recovers the true label, the other costs can be reconstructed after
the answer without further queries. Track the extra affine evaluations.
Compare each constituent and a simple cache-first policy (update on unseen
contexts). Charge all episodes. Same four-query limit and exactness as D07.

Fresh deterministic grid. For each offset 0..7 visit (5i+offset) mod 8 for
i=0..31. Use (7x+3) mod 8 for eight episodes, then switch to one of:
(3x+2), (x²+x+1), or alternate those two by blocks of eight starting
with the affine rule. Reduce all labels modulo eight. Also test a fourth
case with (x²+x+1+i) mod 8 to break fixed context associations.
24 scored episodes per stream. Stop after 32 streams. No random seeds.

Require fewer pooled scored queries than every control in each family
and no errors to claim robust improvement. Include training totals. A
tie or loss to cache-first defeats the value of a learned selector there.
The offsets are correlated rotations. No significance inference.
This is a follow-up to our own pilot with no new literature search.
