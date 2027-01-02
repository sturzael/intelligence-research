import Search
import Count
import LCutoff
/-!
**Paxos, the voting algorithm of Leslie Lamport, works with every number of machines.** It is written in the language of Leaders.lean, for one decision with yes/no inputs.
Lean's kernel goes through everything that three machines can do. That settles three machines, and `led_cutoff` every other number. Why Paxos works is not put in by hand.

Shares are written over `d = 2`, so `⟨1, .any⟩` means: hear from more than half of all machines, take one value. For the inputs, which carry timestamps, this is the latest value (see `latest`).

What is left out compared with the Paxos that runs in practice:
* Time runs in rounds and phases that are the same for all. A message arrives in its round or never. So nobody can take part in an old phase after a new one has begun, and the promise
  "I ignore older ballots" needs no message of its own. Nor does the leader's call for answers (message 1a). This is Paxos as the paper and the thesis write it.
* Each phase has one leader, the same for all machines, but it can be any machine. Nobody claims the same ballot number twice.
* Every machine is leader, voter and learner at once. Before the first vote a voter already holds an input with timestamp 0. So a leader that hears of no vote takes the smallest input it heard, not one of its own choice.
* A machine that has crashed is one whose messages are lost. It keeps its state. Messages are never forged or changed.
* That the machines never decide differently is proved for all lost messages (`paxos_agrees`). That all decide needs one good phase, in which the leader hears more than half, all hear the leader,
  and all hear more than half. So a machine that is dead for ever is not counted among those that must decide.
Lean 4.24.0, no Mathlib.
-/
namespace Machines
open Search

/-! ### The algorithm -/

/-- What the network promises where a machine waits for more than `q/d` of all machines: that so many are heard if the phase is `good`, and nothing otherwise. -/
def quorum (q : Nat) (good : Bool) : Net := ⟨if good then some q else none, false⟩

/-- One phase with three rounds, as in the thesis (Figure 6.5). All send their inputs to the leader. If these are more than `q/d` of all, the leader takes the latest as its candidate.
It sends the candidate to all, and whoever gets it takes it as new input and votes for it. All send their votes to all, and whoever gets votes from more than `k/d` of all machines decides.
Paxos has `q = k = 1` and `d = 2`. -/
def ballot (q k : Nat) (good : Bool) : Stage :=
  .stem ⟨.conv, quorum q good, false⟩ ⟨q, .any⟩ <|
  .fork ⟨.cast, ⟨none, false⟩, good⟩ ⟨0, .any⟩ ⟨0, .any⟩ none <| some <|
  .last ⟨.all, quorum q good, false⟩ ⟨k, .any⟩

/-- One phase with four rounds, as in the CAV paper (Figure 3). The votes go to the leader only. If it gets more than half, it tells all others what is decided. -/
def ballot4 (good : Bool) : Stage :=
  .stem ⟨.conv, quorum 1 good, false⟩ ⟨1, .any⟩ <|
  .fork ⟨.cast, ⟨none, false⟩, good⟩ ⟨0, .any⟩ ⟨0, .any⟩ none <| some <|
  .more ⟨.conv, quorum 1 good, false⟩ ⟨1, .any⟩ <|
  .last ⟨.cast, ⟨none, false⟩, good⟩ ⟨0, .any⟩

/-- Paxos with three rounds. In the phases `t` with `g t` the network keeps the promises. In all others any message may be lost. -/
def paxosOn (g : Nat → Bool) (t : Nat) : Stage := ballot 1 1 (g t)
/-- Paxos with four rounds. -/
def paxos4On (g : Nat → Bool) (t : Nat) : Stage := ballot4 (g t)
/-- Paxos with three rounds. Only phase `T` is good. -/
abbrev paxos (T : Nat) : Nat → Stage := paxosOn (· == T)
/-- Paxos with four rounds. Only phase `T` is good. -/
abbrev paxos4 (T : Nat) : Nat → Stage := paxos4On (· == T)

/-- The three rounds follow the rules, with and without timestamps, if `k` is `q` or 0. So they do if one vote is enough to decide. -/
theorem ballot_legal {d q k : Nat} (hq : q < d) (hk : k = 0 ∨ k = q) (stamped : Bool) (g : Nat → Bool) : LedLegal d stamped fun t => ballot q k (g t) := by
  refine ⟨fun t => ?_, fun s t G H hG hH => ?_⟩
  · cases g t <;> simp [ballot, quorum, Stage.fits, Line.fits, Link.fits, Guard.fits, Guard.need, Line.first] <;> omega
  · simp only [ballot, Stage.guards, Line.guards, Option.map, Option.getD, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hG hH
    rcases hG with rfl | rfl | rfl | rfl <;> rcases hH with rfl | rfl | rfl | rfl <;> simp [Guard.le, Guard.need] <;> omega
/-- Paxos follows the rules of the language. -/
theorem paxos_legal (g : Nat → Bool) : LedLegal 2 true (paxosOn g) := ballot_legal (by decide) (.inr rfl) true g
/-- So does the version with four rounds. -/
theorem paxos4_legal (g : Nat → Bool) : LedLegal 2 true (paxos4On g) := by
  refine ⟨fun t => ?_, fun s t G H hG hH => ?_⟩
  · unfold paxos4On; cases g t <;> simp [ballot4, quorum, Stage.fits, Line.fits, Link.fits, Guard.fits, Guard.need, Line.first]
  · simp only [paxos4On, ballot4, Stage.guards, Line.guards, Option.map, Option.getD, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hG hH
    rcases hG with rfl | rfl | rfl | rfl | rfl <;> rcases hH with rfl | rfl | rfl | rfl | rfl <;> simp [Guard.le, Guard.need]
/-- Right after a round to the leader, Paxos always uses the share 0. So `led_cutoff` holds for it with any number of machines, also with one. -/
theorem paxos_light (g : Nat → Bool) (t : Nat) : (paxosOn g t).light false := by simp [paxosOn, ballot, Stage.light, Line.light, Guard.need]
theorem paxos4_light (g : Nat → Bool) (t : Nat) : (paxos4On g t).light false := by simp [paxos4On, ballot4, Stage.light, Line.light, Guard.need]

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
theorem ballot_checked : (∀ good, closed 2 3 tables (ballot 1 1 good) = true) ∧ finishes 2 3 tables (ballot 1 1 true) = true := by decide +kernel
/-- The check for the version with four rounds. -/
theorem ballot4_checked : (∀ good, closed 2 3 tables (ballot4 good) = true) ∧ finishes 2 3 tables (ballot4 true) = true := by decide +kernel

/-- With three machines, Paxos solves consensus if there is a good phase. -/
theorem paxos_three (g : Nat → Bool) {T : Nat} (good : g T = true) : LedSolves 2 3 true (paxosOn g) :=
  solves tables_begin (fun _ => ballot_checked.1 _) (T := T) (by simpa [paxosOn, good] using ballot_checked.2)
/-- So does the version with four rounds. -/
theorem paxos4_three (g : Nat → Bool) {T : Nat} (good : g T = true) : LedSolves 2 3 true (paxos4On g) :=
  solves tables_begin (fun _ => ballot4_checked.1 _) (T := T) (by simpa [paxos4On, good] using ballot4_checked.2)

/-! ### Any number of machines -/

/-- **Paxos solves consensus with any number of machines**, whenever the good phase `T` comes and whoever leads. -/
theorem paxos_all (T n : Nat) (hn : 0 < n) : LedSolves 2 n true (paxos T) :=
  led_cutoff (by decide) (paxos_legal _) (paxos_three _ (T := T) (by simp)) n hn (.inr (paxos_light _))
/-- **So does the version with four rounds.** -/
theorem paxos4_all (T n : Nat) (hn : 0 < n) : LedSolves 2 n true (paxos4 T) :=
  led_cutoff (by decide) (paxos4_legal _) (paxos4_three _ (T := T) (by simp)) n hn (.inr (paxos4_light _))
/-- Two machines never decide differently, also if no phase is ever good. -/
theorem paxos_agrees (g : Nat → Bool) (n : Nat) (hn : 0 < n) : ¬ LedDisagrees 2 n true (paxosOn g) := fun h => by
  obtain ⟨r, t, p, s, q, h0, h1⟩ := led_agreement_cutoff (by decide) (paxos_legal g) hn (.inr (paxos_light g)) h
  have closed := fun t => ballot_checked.1 (g t)
  exact (Nat.le_total t s).elim (no_clash tables_begin closed r · h0 h1) (no_clash tables_begin closed r · h1 h0)
theorem paxos4_agrees (g : Nat → Bool) (n : Nat) (hn : 0 < n) : ¬ LedDisagrees 2 n true (paxos4On g) := fun h => by
  obtain ⟨r, t, p, s, q, h0, h1⟩ := led_agreement_cutoff (by decide) (paxos4_legal g) hn (.inr (paxos4_light g)) h
  have closed := fun t => ballot4_checked.1 (g t)
  exact (Nat.le_total t s).elim (no_clash tables_begin closed r · h0 h1) (no_clash tables_begin closed r · h1 h0)

/-! ### There is something to check

A claim about all runs would say nothing if there were no runs, or if nobody could ever decide. -/

/-- Like `Goes.run`, and the run starts where it should. -/
theorem Goes.run_from {d n : Nat} {stamped : Bool} {A : Nat → Stage} {a : Fin n → Bool} {D : Nat → Fin n → Vote} (h : Goes d n stamped A 0 a (fun _ => 0) D) :
    ∃ r : LedRun d n stamped A, r.input 0 = a ∧ r.decide = D := by
  obtain ⟨input, time, e, h0, h⟩ := h
  have h := fun t => h t (Nat.zero_le t)
  obtain ⟨lead, h⟩ := Classical.skolem.1 h
  exact ⟨⟨input, time, lead, D, fun p => by rw [h0], fun t => by
    obtain ⟨i, r, e1, e2⟩ := h t; exact ⟨i, r, fun p => ⟨by rw [e1]; rfl, by rw [e2]; rfl⟩⟩⟩, e, rfl⟩

/-- Whoever writes `v` has heard something that counts for `v`. -/
theorem Link.round_heard {d n : Nat} {l : Fin n} {k : Link} {G : Guard} {X : Sent n} {y : Fin n → Vote} (r : k.round d n l G X y) {p : Fin n} {v : Bool} (h : y p = some v) : ∃ S, 0 < X S v := by
  obtain ⟨S, _, g⟩ := r
  have g := g p; rw [h] at g; split at g
  · cases g
  · exact ⟨_, Guard.allows.pos g⟩
/-- What counts for `v` among the inputs, with or without timestamps, is somebody's input `v`. -/
theorem inputs_pos {n : Nat} {stamped : Bool} {a : Fin n → Bool} {τ : Fin n → Nat} {S : Fin n → Bool} {v : Bool} (h : 0 < inputs stamped a τ S v) : ∃ q, a q = v := by
  cases stamped with
  | false => obtain ⟨q, hq⟩ := count_pos.1 h; exact ⟨q, by simp at hq; exact hq.2⟩
  | true =>
    simp only [inputs, if_true, latest] at h; split at h
    · next l => obtain ⟨q, _, e, _⟩ := l; exact ⟨q, e⟩
    · cases h
/-- Whatever a phase writes or decides was somebody's input before. -/
theorem ends_values {d n : Nat} {stamped : Bool} {l : Fin n} {a : Option Line} {x : Fin n → Bool} {τ : Fin n → Nat} {o : Fin n → Vote} (r : ends d n l a (inputs stamped x τ) o) {p : Fin n} {v : Bool} (h : o p = some v) :
    ∃ q, x q = v := by
  match a, r with
  | none, r => rw [show o = _ from r] at h; cases h
  | some (.last ..), r => obtain ⟨_, h⟩ := Link.round_heard r h; exact inputs_pos h
  | some (.more _ _ P), ⟨z, r, r'⟩ => obtain ⟨q, hq⟩ := P.values r' h; obtain ⟨_, h⟩ := Link.round_heard r hq; exact inputs_pos h
/-- **Whatever is decided was somebody's input.** This holds for every algorithm in the language and needs no rule. -/
theorem led_decision_was_input {d n : Nat} {stamped : Bool} {A : Nat → Stage} (r : LedRun d n stamped A) {t : Nat} {p : Fin n} {v : Bool} (h : r.decide t p = some v) : ∃ q, r.input 0 q = v := by
  have back (t : Nat) (p : Fin n) : ∃ q, r.input 0 q = r.input t p := by
    induction t generalizing p with
    | zero => exact ⟨p, rfl⟩
    | succ t ih =>
      obtain ⟨i, c, e⟩ := r.step t
      cases w : i p with
      | none => simpa [(e p).1, w] using ih p
      | some u => obtain ⟨q, hq⟩ := ends_values ((A t).sides c).1 w; obtain ⟨s, hs⟩ := ih q; exact ⟨s, by simpa [(e p).1, w, hs] using hq⟩
  obtain ⟨i, c, -⟩ := r.step t
  obtain ⟨q, hq⟩ := ends_values ((A t).sides c).2 h
  obtain ⟨s, hs⟩ := back t q
  exact ⟨s, by simpa [hs] using hq⟩

/-- Every legal algorithm has a run, from any inputs and with any number of machines. -/
theorem led_run_exists {d n : Nat} {stamped : Bool} {A : Nat → Stage} (legal : LedLegal d stamped A) (hn : 0 < n) (start : Fin n → Bool) : ∃ r : LedRun d n stamped A, r.input 0 = start := by
  obtain ⟨D, g⟩ := goes_total legal hn 0 start fun _ => 0
  obtain ⟨r, e, -⟩ := g.run_from; exact ⟨r, e⟩

/-- Whoever hears nothing writes nothing. -/
theorem quiet_gives {d n : Nat} {G : Guard} {h : Bool → Nat} (e : ∀ v, h v = 0) : G.gives d n h none := fun v => by simp [Guard.allows, e]

/-- **One phase of `ballot` in which the leader `l` hears the group `S` and takes `v`**, which then reaches the group `W`. The machines in `D` hear everybody and decide, the others hear nobody in the last round. -/
theorem ballot_goes {d n q k : Nat} {good : Bool} {l : Fin n} {X : Sent n} {S W D : Fin n → Bool} {v : Bool} (hq : q < d) (hS : q * n < d * count S) (hv : (Guard.mk q .any).gives d n (X S) (some v))
    (votes : k * n < d * count W) (all : good = true → ∀ p, W p = true ∧ D p = true) :
    (ballot q k good).run d n l X (fun p => if W p then some v else none) fun p => if D p then some v else none := by
  have hd : 0 < d := by omega
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
  have sole : ∀ v', heard (fun p => if W p then some v else none) (fun _ => true) v' = if v' = v then count W else 0 := fun v' => by
    split
    · next e => subst e; simp only [heard]; exact count_congr fun p => by cases W p <;> simp
    · next e => exact count_zero.2 fun p => by cases W p <;> simp [Ne.symm e]
  have fit : (Link.mk .cast ⟨none, false⟩ good).fits d false false ⟨0, .any⟩ := by simp [Link.fits, Guard.fits, Guard.need, hd]
  refine ⟨only l (some v), ?_, fun p => if W p then some v else none, fun p => if W p then some v else none,
    (Link.round2_cast hd fit fit rfl (says_heard _ l)).2 ⟨W, by simp, fun e p => (all e p).1, fun p => by simp [only]⟩, rfl, ?_⟩
  · refine ⟨fun _ => S, ⟨?_, by simp [quorum], by simp⟩, fun p => ?_⟩
    · intro c hc p _; cases good <;> simp [quorum] at hc; subst hc; exact hS
    · rw [Link.counts_all (by simp)]
      by_cases hp : p = l
      · subst hp; simpa [only] using hv
      · simp [only, hp]
  · refine ⟨fun p _ => D p, ⟨?_, by simp [quorum], by simp⟩, fun p => ?_⟩
    · intro c hc p _; cases good <;> simp [quorum] at hc; subst hc
      simpa [(all rfl p).2, count_true] using Nat.mul_lt_mul_of_pos_right hq hn
    · rw [Link.counts_all (by simp)]; simp only [reduceCtorEq, false_and, if_false]
      cases hD : D p with
      | false => exact quiet_gives (says_heard _ l).2
      | true =>
        have pos : 0 < count W := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt votes)
        refine ⟨?_, by rw [sole]; simpa using pos⟩
        rw [sole, sole]; cases v <;> simpa [Guard.need] using votes
/-- Whoever hears more than `q/d` of all inputs with timestamps can take the latest. -/
theorem takes_latest {d n q : Nat} {a S : Fin n → Bool} {τ : Fin n → Nat} {v : Bool} (hS : q * n < d * count S) (h : Latest a τ S v) :
    (Guard.mk q .any).gives d n (latest a τ S) (some v) := by
  have e : latest a τ S v = count S := by simp [latest, h]
  have pos : 0 < count S := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hS)
  refine ⟨Nat.lt_of_lt_of_le hS (Nat.mul_le_mul_left d ?_), by simpa [e] using pos⟩
  cases v <;> omega

/-- **The outcome of Paxos is open.** With three or more machines, if machine 0 has input 0 and all others 1, there is a run in which all decide 0 in the first phase, and one in which all decide 1. -/
theorem paxos_open (g : Nat → Bool) (n : Nat) (hn : 2 < n) (v : Bool) : ∃ r : LedRun 2 n true (paxosOn g), (r.input 0 = fun p => decide (1 ≤ p.val)) ∧ ∀ p, r.decide 0 p = some v := by
  let S : Fin n → Bool := fun p => !v || decide (1 ≤ p.val)
  have hS : 1 * n < 2 * count S := by
    have := count_from n 1
    have := count_mono (P := fun p : Fin n => decide (1 ≤ p.val)) (Q := S) fun p hp => by simp [S] at hp ⊢; exact .inr hp
    omega
  have h : Latest (fun p : Fin n => decide (1 ≤ p.val)) (fun _ => 0) S v := by
    cases v
    · exact ⟨⟨0, by omega⟩, by simp [S], by simp, by simp⟩
    · exact ⟨⟨1, by omega⟩, by simp [S], by simp, fun r hr => by simpa [S] using hr⟩
  have phase := ballot_goes (k := 1) (good := g 0) (l := ⟨0, by omega⟩) (X := inputs true (fun p : Fin n => decide (1 ≤ p.val)) fun _ => 0) (W := fun _ => true) (D := fun _ => true)
    (by decide : 1 < 2) hS (takes_latest hS h) (by rw [count_true]; omega) (by simp)
  obtain ⟨D, rest⟩ := goes_total (paxos_legal g) (by omega : 0 < n) 1 (next (fun p : Fin n => decide (1 ≤ p.val)) fun _ => some v) (stamp 0 (fun _ => 0) fun _ => some v)
  obtain ⟨r, e, e'⟩ := (Goes.cons (k := 0) (by simpa using phase) rest).run_from
  exact ⟨r, e, fun p => by rw [e']; rfl⟩

/-- From any inputs Paxos has a run, and in every run all decide, all the same, and what they decide was somebody's input. -/
theorem paxos_decides (T n : Nat) (hn : 0 < n) (start : Fin n → Bool) : (∃ r : LedRun 2 n true (paxos T), r.input 0 = start) ∧
    ∀ r : LedRun 2 n true (paxos T), r.input 0 = start → ∃ v, (∃ q, start q = v) ∧ ∀ p, (∃ t, r.decide t p = some v) ∧ ∀ t, r.decide t p ≠ some (!v) := by
  refine ⟨led_run_exists (paxos_legal _) hn start, fun r e => ?_⟩
  have h := paxos_all T n hn
  have some_time (p) : ∃ t v, r.decide t p = some v := Classical.byContradiction fun c => h.2 ⟨r, p, fun t => Option.eq_none_iff_forall_ne_some.2 fun v e => c ⟨t, v, e⟩⟩
  have same {t p s q v w} (h1 : r.decide t p = some v) (h2 : r.decide s q = some w) : v = w := by
    cases v <;> cases w <;> first | rfl | exact absurd ⟨r, _, _, _, _, h1, h2⟩ h.1 | exact absurd ⟨r, _, _, _, _, h2, h1⟩ h.1
  obtain ⟨t, v, hv⟩ := some_time ⟨0, hn⟩
  refine ⟨v, by simpa [e] using led_decision_was_input r hv, fun p => ⟨?_, fun s hs => by simpa using same hv hs⟩⟩
  obtain ⟨s, w, hw⟩ := some_time p; exact ⟨s, by rw [same hv hw]; exact hw⟩

/-- Without a good phase Paxos can wait for ever, and with one it cannot. So the promise is needed, and one good phase is enough. -/
theorem paxos_iff (g : Nat → Bool) (n : Nat) (hn : 0 < n) : LedSolves 2 n true (paxosOn g) ↔ ∃ T, g T = true := by
  refine ⟨fun h => Classical.byContradiction fun never => h.2 ?_, fun ⟨T, good⟩ => led_cutoff (by decide) (paxos_legal g) (paxos_three g good) n hn (.inr (paxos_light g))⟩
  have bad (t) : g t = false := Bool.eq_false_iff.2 fun e => never ⟨t, e⟩
  refine ⟨⟨fun _ _ => false, fun _ _ => 0, fun _ => ⟨0, hn⟩, fun _ _ => none, fun _ => rfl, fun t => ⟨fun _ => none, ?_, by simp⟩⟩, ⟨0, hn⟩, fun _ => rfl⟩
  have fit : (Link.mk .cast ⟨none, false⟩ false).fits 2 false false ⟨0, .any⟩ := by simp [Link.fits, Guard.fits, Guard.need]
  simp only [paxosOn, bad]
  refine ⟨fun _ => none, ⟨fun _ _ => false, by simp [Link.ok, quorum], fun p => ?_⟩, fun _ => none, fun _ => none,
    (Link.round2_cast (by decide) fit fit rfl (says_heard _ _)).2 ⟨fun _ => false, by simp⟩, rfl, ⟨fun _ _ => false, by simp [Link.ok, quorum], fun p => ?_⟩⟩
  · rw [Link.counts_all (by simp)]; split
    · rfl
    · exact quiet_gives (says_inputs true _ _ ⟨0, hn⟩).2
  · rw [Link.counts_all (by simp)]; simpa using quiet_gives (says_heard _ ⟨0, hn⟩).2

/-! ### The check can fail -/

/-- To run a phase it is enough to name the leader's candidate `y`, the new inputs `i` and the decisions `c`, if every machine can write its part of each. -/
theorem ballot_run {n k : Nat} {good : Bool} {l : Fin n} {x : Sent n} (y i c : Fin n → Vote) (h : ∀ p, can 2 n l ⟨.conv, quorum 1 good, false⟩ ⟨1, .any⟩ ⟨1, .any⟩ x p (y p) (y p) = true ∧
    can 2 n l ⟨.cast, ⟨none, false⟩, good⟩ ⟨0, .any⟩ ⟨0, .any⟩ (heard y) p (i p) (i p) = true ∧
    can 2 n l ⟨.all, quorum 1 good, false⟩ ⟨k, .any⟩ ⟨k, .any⟩ (heard i) p (c p) (c p) = true) : (ballot 1 k good).run 2 n l x i c :=
  ⟨y, round_twice.2 (round2_of_can rfl fun p => (h p).1), i, i, round2_of_can rfl fun p => (h p).2.1, rfl, round_twice.2 (round2_of_can rfl fun p => (h p).2.2)⟩

/-- Two ways to break Paxos, in one run with the inputs 0, 1, 1. Either one vote is enough to decide (`b` is true), or timestamps are ignored (`b` is false).
Phase 0: machine 0 leads and takes the 0 from machines 0 and 1. Only it hears itself, or it and machine 1 do. Machine 0 decides 0.
Phase 1, the good one: machine 2 leads and takes the 1 from machines 1 and 2. Everybody decides 1. Then nobody hears anything any more. -/
theorem broken (b : Bool) : LedDisagrees 2 3 b fun t => ballot 1 (if b then 0 else 1) (t == 1) := by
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
theorem one_vote_breaks : ∃ T, LedLegal 2 true (fun t => ballot 1 0 (t == T)) ∧ LedDisagrees 2 3 true fun t => ballot 1 0 (t == T) := ⟨1, ballot_legal (by decide) (by simp) _ _, broken true⟩
/-- If timestamps are ignored, three machines can disagree. -/
theorem no_times_break : ∃ T, LedLegal 2 false (paxos T) ∧ LedDisagrees 2 3 false (paxos T) := ⟨1, ballot_legal (by decide) (by simp) _ _, broken false⟩

end Machines
