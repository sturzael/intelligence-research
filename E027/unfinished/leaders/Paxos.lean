import Search
/-!
Paxos, the voting algorithm of Leslie Lamport, in the language of Leaders.lean, with yes/no inputs. Lean's kernel goes through everything three machines can do, and that settles three machines.
For every other number the theorem that `d + 1` machines are enough is needed. It is a hypothesis here (`LedCutoff`).

Shares are written over `d = 2`, so `⟨1, .any⟩` means: hear from more than half of all machines, take one value. For the inputs, which carry timestamps, this is the latest value (see `latest`).
Lean 4.24.0, no Mathlib.
-/
namespace Machines
open Search

/-! ### The algorithm -/

/-- What the network promises where a machine waits for more than half of all machines: that so many are heard if the phase is `good`, and nothing otherwise. -/
def half (good : Bool) : Net := ⟨if good then some 1 else none, false⟩

/-- One phase with three rounds, as in the thesis (Figure 6.5). All send their inputs to the leader. If these are more than half, the leader takes the latest as its candidate.
It sends the candidate to all, and whoever gets it takes it as new input and votes for it. All send their votes to all, and whoever gets votes from more than `k/2` of all machines decides. Paxos has `k = 1`. -/
def ballot (k : Nat) (good : Bool) : Stage :=
  .stem ⟨.conv, half good, false⟩ ⟨1, .any⟩ <|
  .fork ⟨.cast, ⟨none, false⟩, good⟩ ⟨0, .any⟩ ⟨0, .any⟩ none <| some <|
  .last ⟨.all, half good, false⟩ ⟨k, .any⟩

/-- One phase with four rounds, as in the CAV paper (Figure 3). The votes go to the leader only. If it gets more than half, it tells all others what is decided. -/
def ballot4 (good : Bool) : Stage :=
  .stem ⟨.conv, half good, false⟩ ⟨1, .any⟩ <|
  .fork ⟨.cast, ⟨none, false⟩, good⟩ ⟨0, .any⟩ ⟨0, .any⟩ none <| some <|
  .more ⟨.conv, half good, false⟩ ⟨1, .any⟩ <|
  .last ⟨.cast, ⟨none, false⟩, good⟩ ⟨0, .any⟩

/-- Paxos with three rounds. Only phase `T` is good. In all others any message may be lost. -/
def paxos (T t : Nat) : Stage := ballot 1 (t == T)
/-- Paxos with four rounds. Only phase `T` is good. -/
def paxos4 (T t : Nat) : Stage := ballot4 (t == T)

/-- The three rounds follow the rules, with and without timestamps, and also if one vote is enough to decide (`k = 0`). -/
theorem ballot_legal {k : Nat} (hk : k < 2) (stamped : Bool) (T : Nat) : LedLegal 2 stamped fun t => ballot k (t == T) := by
  refine ⟨fun t => ?_, fun s t G H hG hH => ?_⟩
  · cases t == T <;> simp [ballot, half, Stage.fits, Line.fits, Link.fits, Guard.fits, Guard.need, Line.first] <;> omega
  · simp only [ballot, Stage.guards, Line.guards, Option.map, Option.getD, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hG hH
    rcases hG with rfl | rfl | rfl | rfl <;> rcases hH with rfl | rfl | rfl | rfl <;> simp [Guard.le, Guard.need] <;> omega
/-- Paxos follows the rules of the language. -/
theorem paxos_legal (T : Nat) : LedLegal 2 true (paxos T) := ballot_legal (by decide) true T
/-- So does the version with four rounds. -/
theorem paxos4_legal (T : Nat) : LedLegal 2 true (paxos4 T) := by
  refine ⟨fun t => ?_, fun s t G H hG hH => ?_⟩
  · unfold paxos4; cases t == T <;> simp [ballot4, half, Stage.fits, Line.fits, Link.fits, Guard.fits, Guard.need, Line.first]
  · simp only [paxos4, ballot4, Stage.guards, Line.guards, Option.map, Option.getD, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hG hH
    rcases hG with rfl | rfl | rfl | rfl | rfl <;> rcases hH with rfl | rfl | rfl | rfl | rfl <;> simp [Guard.le, Guard.need]
/-- Right after a round to the leader, Paxos always uses the share 0. -/
theorem paxos_light (T t : Nat) : (paxos T t).light false := by simp [paxos, ballot, Stage.light, Line.light, Guard.need]
theorem paxos4_light (T t : Nat) : (paxos4 T t).light false := by simp [paxos4, ballot4, Stage.light, Line.light, Guard.need]

/-! ### Three machines: the kernel looks at everything they can do -/

/-- The 26 tables of latest values that three machines can have, and those that are left once `v` has been decided: then `v` is the latest value in every group of two or three machines.
A program found the lists, and below the kernel checks that nothing leads out of them. Binary digit number `4a + 2b + c` of a table, counted from the right and from 0, is the latest value in the group that has
machine 0 if `a = 1`, machine 1 if `b = 1` and machine 2 if `c = 1`. -/
def tables : Vote → List Nat
  | none => [0, 2, 4, 10, 12, 14, 16, 34, 48, 50, 68, 80, 84, 170, 174, 186, 204, 206, 220, 238, 240, 242, 244, 250, 252, 254]
  | some false => [0, 2, 4, 16]
  | some true => [238, 250, 252, 254]

theorem tables_begin : begins 3 tables = true := by decide +kernel
/-- **The check for Paxos.** -/
theorem ballot_checked : (∀ good, closed 2 3 tables (ballot 1 good) = true) ∧ finishes 2 3 tables (ballot 1 true) = true := by decide +kernel
/-- The check for the version with four rounds. -/
theorem ballot4_checked : (∀ good, closed 2 3 tables (ballot4 good) = true) ∧ finishes 2 3 tables (ballot4 true) = true := by decide +kernel

/-- **With three machines, Paxos solves consensus**, whenever the good phase comes. -/
theorem paxos_three (T : Nat) : LedSolves 2 3 true (paxos T) :=
  solves tables_begin (fun _ => ballot_checked.1 _) (T := T) (by simpa [paxos] using ballot_checked.2)
/-- So does the version with four rounds. -/
theorem paxos4_three (T : Nat) : LedSolves 2 3 true (paxos4 T) :=
  solves tables_begin (fun _ => ballot4_checked.1 _) (T := T) (by simpa [paxos4] using ballot4_checked.2)

/-! ### The check can fail -/

/-- To run a phase it is enough to name the leader's candidate `y`, the new inputs `i` and the decisions `c`, if every machine can write its part of each. -/
theorem ballot_run {n k : Nat} {good : Bool} {l : Fin n} {x : Sent n} (y i c : Fin n → Vote) (h : ∀ p, can 2 n l ⟨.conv, half good, false⟩ ⟨1, .any⟩ ⟨1, .any⟩ x p (y p) (y p) = true ∧
    can 2 n l ⟨.cast, ⟨none, false⟩, good⟩ ⟨0, .any⟩ ⟨0, .any⟩ (heard y) p (i p) (i p) = true ∧
    can 2 n l ⟨.all, half good, false⟩ ⟨k, .any⟩ ⟨k, .any⟩ (heard i) p (c p) (c p) = true) : (ballot k good).run 2 n l x i c :=
  ⟨y, round_of_can rfl fun p => (h p).1, i, i, round2_of_can rfl fun p => (h p).2.1, rfl, round_of_can rfl fun p => (h p).2.2⟩

/-- Two ways to break Paxos, in one run with the inputs 0, 1, 1. Either one vote is enough to decide (`b` is true), or timestamps are ignored (`b` is false).
Phase 0: machine 0 leads and takes the 0 from machines 0 and 1. Only it hears itself, or it and machine 1 do. Machine 0 decides 0.
Phase 1, the good one: machine 2 leads and takes the 1 from machines 1 and 2. Everybody decides 1. Then nobody hears anything any more. -/
theorem broken (b : Bool) : LedDisagrees 2 3 b fun t => ballot (if b then 0 else 1) (t == 1) := by
  let k := if b then 0 else 1
  refine ⟨{ input := fun | 0 => fun p => p != 0 | 1 => fun p => decide (k < p.val) | _ => fun _ => true
            time := fun | 0 => fun _ => 0 | 1 => fun p => if p.val ≤ k then 1 else 0 | _ => fun _ => 2
            leader := fun | 0 => 0 | _ => 2
            decide := fun | 0 => fun p => if p = 0 then some false else none | 1 => fun _ => some true | _ => fun _ => none
            start := fun _ => rfl
            step := fun | 0 => ?_ | 1 => ?_ | t + 2 => ?_ }, 0, 0, 1, 0, rfl, rfl⟩
  · exact ⟨fun p => if p.val ≤ k then some false else none, ballot_run (fun p => if p = 0 then some false else none) _ _ (by revert b; decide +kernel), by revert b; decide +kernel⟩
  · exact ⟨fun _ => some true, ballot_run (fun p => if p = 2 then some true else none) _ _ (by revert b; decide +kernel), by revert b; decide +kernel⟩
  · exact ⟨fun _ => none, ballot_run (good := false) (l := 2) (x := inputs b (fun _ => true) fun _ => 2) (fun _ => none) _ (fun _ => none) (by revert b; decide +kernel), fun _ => ⟨rfl, rfl⟩⟩
/-- If one vote is enough to decide, three machines can disagree. -/
theorem one_vote_breaks : ∃ T, LedLegal 2 true (fun t => ballot 0 (t == T)) ∧ LedDisagrees 2 3 true fun t => ballot 0 (t == T) := ⟨1, ballot_legal (by decide) _ _, broken true⟩
/-- If timestamps are ignored, three machines can disagree. -/
theorem no_times_break : ∃ T, LedLegal 2 false (paxos T) ∧ LedDisagrees 2 3 false (paxos T) := ⟨1, ballot_legal (by decide) _ _, broken false⟩

/-! ### Any number of machines -/

/-- The theorem that `d + 1` machines are enough, for the full language. Here it is only a statement, and the next two theorems take it as a hypothesis. -/
def LedCutoff : Prop := ∀ {d : Nat} {stamped : Bool} {A : Nat → Stage}, 0 < d → LedLegal d stamped A → LedSolves d (d + 1) stamped A → ∀ n, 0 < n →
  (d ≤ n ∨ ∀ t, (A t).light false) → LedSolves d n stamped A
/-- **If `d + 1` machines are enough, Paxos solves consensus with any number of machines.** -/
theorem paxos_everywhere (led_cutoff : LedCutoff) (T n : Nat) (hn : 0 < n) : LedSolves 2 n true (paxos T) :=
  led_cutoff (by decide) (paxos_legal T) (paxos_three T) n hn (.inr (paxos_light T))
/-- The same for the version with four rounds. -/
theorem paxos4_everywhere (led_cutoff : LedCutoff) (T n : Nat) (hn : 0 < n) : LedSolves 2 n true (paxos4 T) :=
  led_cutoff (by decide) (paxos4_legal T) (paxos4_three T) n hn (.inr (paxos4_light T))

end Machines
