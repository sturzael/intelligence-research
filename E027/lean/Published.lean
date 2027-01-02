import Table
/-!
Two published algorithms, proved correct for every number of machines by checking only `d + 1`:
* the one-third rule (Figure 2 of the paper), by checking 4 machines. The paper's theorem asks for 7.
* Uniform Voting (variant, section 6.2 of the thesis), by checking 3 machines. The paper's theorem asks for 5.

They are the two algorithms in the paper's Table 2 that need no leader, time stamps or coins.
Both proofs have the same two steps. Lean's kernel goes through everything that `d + 1` machines can do (`decide +kernel` adds no axiom), and `cutoff` gives every other number of machines.
Why the algorithms work is not put in by hand. Inputs are yes or no. That there are runs at all is `run_exists` in Extra.lean.
Lean 4.24.0, no Mathlib.
-/
namespace Machines

/-- The promises that everybody hears more than `c/d` of all machines. -/
def sure (c : Nat) : List Net := [⟨some c, false⟩, ⟨some c, true⟩]
/-- All promises, if `c/d` is the only share that can be promised. -/
def nets (c : Nat) : List Net := [⟨none, false⟩, ⟨none, true⟩] ++ sure c
theorem mem_sure {c : Nat} {w : Net} (h : w.hear = some c) : w ∈ sure c := by
  obtain ⟨_, _ | _⟩ := w <;> cases h <;> simp [sure]
theorem mem_nets {c : Nat} {w : Net} (h : ∀ k, w.hear = some k → k = c) : w ∈ nets c := by
  obtain ⟨_ | k, _ | _⟩ := w <;> simp [nets, sure] <;> exact h k rfl

/-! ### The one-third rule -/

/-- Whoever hears more than 2/3 of all machines takes the most frequent input it heard as its new one, the smaller one if there is a tie. If it heard only one value, it decides it. -/
def oneThird (w : Net) : Phase := .fork w ⟨1, .most⟩ ⟨2, .all⟩ none none

/-- The kernel goes through all 1,566 rows of the table for 4 machines. -/
theorem one_third_check : Checked 3 4 ((nets 2).map oneThird) [oneThird ⟨some 2, true⟩] ((sure 2).map oneThird) := by decide +kernel

/-- **The one-third rule solves consensus with any number of machines**, under the paper's own promise: at some time all hear the same machines, more than 2/3 of them,
at some later time all hear more than 2/3, and in all other rounds any message can get lost. (`share`: no other share is ever promised. The paper asks for this too.) -/
theorem one_third_rule (w : Nat → Net) (share : ∀ t c, (w t).hear = some c → c = 2)
    (good : ∃ t s, t < s ∧ (w t).hear = some 2 ∧ (w t).same = true ∧ (w s).hear = some 2) (n : Nat) (hn : 0 < n) : Solves 3 n fun t => oneThird (w t) := by
  have all (t) : oneThird (w t) ∈ (nets 2).map oneThird := List.mem_map_of_mem (mem_nets (share t))
  obtain ⟨t, s, l, h1, h2, h3⟩ := good
  refine cutoff (by decide) (.of_list ?_ ?_ all) (one_third_check.solves (by decide) all ⟨t, s, l, ?_, List.mem_map_of_mem (mem_sure h3)⟩) n hn
  · simp [nets, sure, oneThird, Phase.fits, Guard.fits, Guard.need]
  · simp [nets, sure, oneThird, Phase.guards, Guard.le, Guard.need]
  · simp [show w t = ⟨some 2, true⟩ by rw [← h1, ← h2]]

/-- The promise can be kept, for example by a network that never loses anything. Here with 1,000 machines. -/
example : Solves 3 1000 fun _ => oneThird ⟨some 2, true⟩ := one_third_rule (fun _ => ⟨some 2, true⟩) (by simp) ⟨0, 1, by decide, rfl, rfl, rfl⟩ 1000 (by decide)

/-! ### Uniform Voting -/

/-- First phase, one round: whoever hears more than half of all machines takes the smallest input it heard as its new one. -/
def smallest (w : Net) : Phase := .apart (some (.last w ⟨1, .min⟩)) none
/-- Second phase, two rounds: whoever hears one and the same input from more than half of all machines votes for it.
Then whoever hears a vote takes it as its new input, and whoever hears one and the same vote from more than half decides it. -/
def voting (w w' : Net) : Phase := .stem w ⟨1, .all⟩ (.fork w' ⟨0, .any⟩ ⟨1, .all⟩ none none)
/-- The two phases in turn, for ever. `w r` is what the network promises in round `r = 0, 1, 2, ...` -/
def uniformVoting (w : Nat → Net) (t : Nat) : Phase := if t % 2 = 0 then smallest (w (3 * (t / 2))) else voting (w (3 * (t / 2) + 1)) (w (3 * (t / 2) + 2))

/-- All versions of the second phase, if the last round keeps its promise and the first round can promise anything in `l`. -/
def votings (l : List Net) : List Phase := l.flatMap fun w => (sure 1).map (voting w)
/-- The kernel goes through all 1,428 rows of the table for 3 machines. -/
theorem uniform_voting_check : Checked 2 3 ((nets 1).map smallest ++ votings (nets 1)) [smallest ⟨some 1, true⟩] (votings (sure 1)) := by decide +kernel

/-- **Uniform Voting solves consensus with any number of machines**, under the thesis's own promise. Every third round, all hear more than half of all machines (`safe`).
And once, all hear the same machines, more than half, in the first round, and more than half in the second (`good`). In all other rounds any message can get lost. -/
theorem uniform_voting (w : Nat → Net) (share : ∀ r c, (w r).hear = some c → c = 1) (safe : ∀ k, (w (3 * k + 2)).hear = some 1)
    (good : ∃ k, (w (3 * k)).hear = some 1 ∧ (w (3 * k)).same = true ∧ (w (3 * k + 1)).hear = some 1) (n : Nat) (hn : 0 < n) : Solves 2 n (uniformVoting w) := by
  have mem {l k} (h : w (3 * k + 1) ∈ l) : voting (w (3 * k + 1)) (w (3 * k + 2)) ∈ votings l := List.mem_flatMap.2 ⟨_, h, List.mem_map_of_mem (mem_sure (safe k))⟩
  have all (t) : uniformVoting w t ∈ (nets 1).map smallest ++ votings (nets 1) := by
    unfold uniformVoting; split
    · exact List.mem_append_left _ (List.mem_map_of_mem (mem_nets (share _)))
    · exact List.mem_append_right _ (mem (mem_nets (share _)))
  obtain ⟨k, h1, h2, h3⟩ := good
  refine cutoff (by decide) (.of_list ?_ ?_ all) (uniform_voting_check.solves (by decide) all ⟨2 * k, 2 * k + 1, by omega, ?_, ?_⟩) n hn
  · simp [nets, sure, smallest, votings, voting, Phase.fits, Path.fits, Guard.fits, Guard.need]
  · simp [nets, sure, smallest, votings, voting, Phase.guards, Path.guards, Guard.le, Guard.need]
  · simp [uniformVoting, show 2 * k / 2 = k by omega, show w (3 * k) = ⟨some 1, true⟩ by rw [← h1, ← h2]]
  · rw [uniformVoting, if_neg (by omega), show (2 * k + 1) / 2 = k by omega]; exact mem (mem_sure h3)

/-- Here too the promise can be kept. -/
example : Solves 2 1000 (uniformVoting fun _ => ⟨some 1, true⟩) := uniform_voting _ (by simp) (fun _ => rfl) ⟨0, rfl, rfl, rfl⟩ 1000 (by decide)
end Machines
