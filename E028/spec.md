# E028: the exact rules

For anyone who wants to write the experiment again without reading the code.

**Table.** From [E025/table](../E025/table/): `picked.tsv.gz` gives each theorem's family (fourth column; the name is the third), `provable.tsv.gz` and `rest.tsv.gz` give name, a number and the results. A result such as `ab1/65` means: after moves `a`, `b`, the last move "moved on" (1). Codes: `0` nothing happened, `1` moved on, `2` proved, and `0/` no use (it closed the goal only by using the theorem itself). A sequence that is not listed did nothing. Letters a to o are the 15 moves. Leave out names that Lean writes itself (`MACHINE_MADE` in [world.py](world.py)), theorems that no script proves and families with fewer than 24 theorems left. Sort a family by sha256("E025 split " + name); the first half (rounded down) is for practice, the rest for the exam.

**Object.** A table of weights w[condition, action] and a mask of which rules exist. A blank object has no rules. An action is drawn with probability proportional to exp(sum of w[c, action] over the conditions c that hold), among the allowed actions.

**Solver.** 52 conditions, 16 actions: the 15 moves and "start over". An attempt has 6 calls. State: start (depth 0), after one move (1), after two (2).
- Conditions: 0 always; 1 to 3 depth 0, 1, 2; 4 the last call was a move that did not move on; 5 the last call moved on; 6 to 20 the last call was move a to o (4 to 20 are off at the beginning and right after "start over"); 21 to 35 move a to o has failed at the start; 36 to 50 move a to o has moved on at the start; 51 at least 3 calls are used.
- "Proved" ends the attempt with success. "Moved on" at depth 0 or 1 goes one deeper, where all moves and "start over" are allowed afresh. "Moved on" at depth 2 leads nowhere: stay there, and that move is not allowed again at this visit. "Nothing" or "no use": stay, and that move is not allowed again in this state (at the start: for the whole attempt; deeper: for this visit).
- "Start over" is not allowed at depth 0. It costs a call and goes back to the start.

**Edits.** For a table with C conditions and A actions: 0 blind: set a random entry to 2 × normal. 1 success: add 1.5 to the entry of the success hint. 2 failure: subtract 1.5 from the entry of the failure hint. 3 one: add 0.5 × normal to a random existing rule. 4 all: add 0.3 × normal to every existing rule. 5 forget: delete a random rule. 6 recondition: copy a random rule's weight to a random condition, same action. 7 reaction: copy it to a random action, same condition. 8 opposite: flip the sign of a random rule. Setting an entry makes it a rule. If there are no rules, every edit but 1 and 2 becomes 0. If a hint is missing, 1 and 2 become 0.

**Hints,** taken from the parent's own trial. Solver: of all successful attempts pick one at random, one of its calls at random and one of the conditions that held then at random; the hint is that condition and the action taken. Same for failures. Method: of the edits in one growth that were kept pick one at random, and a random condition that held; likewise for the dropped ones. Over several growths, pick one of their hints at random.

**Method.** 20 conditions, 9 actions, the edits. 0 always; 1 the last edit was kept; 2 it was dropped; 3 to 11 the last edit's label; 12 and 13 nothing kept for at least 5, 15 edits; 14 the object has fewer than 6 rules; 15 more than 20; 16 first quarter of the growth; 17 last quarter; 18 the parent's share of successes in this trial is below 0.3334; 19 above 0.6667.

**Growth.** For each edit: draw new problems, try the parent, let the method choose a label given its conditions, make the copy, try it on the same problems with the same luck, keep it if it did strictly better.

**Levels.** Solver growth: trials of 20 attempts on practice theorems of one family. Method growth: 30 edits a round; a trial is 8 growths of blank solvers, each on a family drawn from the line's practice families, 60 edits with trials of 20, then 50 attempts on new practice draws; the score is the sum. In the shuffled world label i means edit p(i) when a method is edited, with p a random derangement fixed for the line.

**Worth of a method.** For each family of the line's own kin group, blank solvers get 60 edits with it, then 300 attempts on exam theorems.
