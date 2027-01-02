/-
# No gate is perfect if programs may run for ever

Lean 4.24.0, no Mathlib. Many self-improving programs use a gate: something that sees the old version and the new one, and accepts the change or not.
Here the gate is a program too, so a new version can contain a copy of the gate, ask it about itself, and then do the opposite.

Already known. RESULT 2, for gates that always answer, is Theorem 1 of Moser and others, "The Self-Improvement Problem" (arXiv 2610.21646, October 2026).
RESULT 1 is the two-sided form of Rice's theorem ("recursively inseparable sets"). Nothing about computers is assumed here: the language is defined below.

What it does NOT say. If every program is cut off after a fixed time, a gate that may run for longer can be perfect: see RESULT 4.
It does not say that mistakes are common, or that improvement is impossible. It says that every gate has at least one change it gets wrong.
-/
namespace Gate

/-- Programs, inputs and outputs are all the same kind of text, so a program can be handed another program. `eval` says what each piece does. -/
inductive Prog
  | yes | no | blank | input | self
  | quote (t : Prog) | first (a : Prog) | second (a : Prog) | tool (a : Prog)
  | pair (a b : Prog) | same (a b : Prog) | run (p a : Prog) | ifyes (c a b : Prog)
  deriving DecidableEq
open Prog

/-- One extra tool, built into the language and left open. It can be any function at all, such as one that takes programs apart.
The gate and the programs it judges share it. So a gate fails not because the language is small, but because the programs can do whatever the gate can. -/
class Tool where use : Prog → Prog
variable [Tool]

/-- Work out `e`, a piece of the program `me` running on the input `d`. The number is fuel: how many levels deep to go. `none` is no answer. -/
def eval : Nat → Prog → Prog → Prog → Option Prog
  | 0, _, _, _ => none
  | n + 1, me, d, e => let go := eval n me d; match e with
    | yes | no | blank => some e
    | input => some d
    | self => some me  -- the program's own text
    | quote t => some t  -- the text t as it stands, not run
    | first a => do match ← go a with | pair x _ => some x | _ => none
    | second a => do match ← go a with | pair _ y => some y | _ => none
    | tool a => do return Tool.use (← go a)
    | pair a b => do return pair (← go a) (← go b)
    | same a b => do return if (← go a) = (← go b) then yes else no
    | run p a => do let q ← go p; eval n q (← go a) q  -- run p, as a program of its own, on the input a
    | ifyes c a b => do if (← go c) = yes then go a else go b

/-- The program `p`, given the input `d`, outputs `v`: some amount of fuel gives `v`. -/
def Gives (p d v : Prog) : Prop := ∃ n, eval n p d p = some v

/-- More fuel never changes an answer. -/
theorem more_fuel (k : Nat) {n : Nat} {me d e v : Prog} (h : eval n me d e = some v) : eval (n + k) me d e = some v := by
  induction n generalizing me d e v with
  | zero => cases h
  | succ n ih => rw [Nat.succ_add]; cases e <;> simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢ <;> grind
/-- So a program has at most one output on each input. -/
theorem one_output {p d v w : Prog} : Gives p d v → Gives p d w → v = w := fun ⟨n, hn⟩ ⟨m, hm⟩ =>
  Option.some.inj ((more_fuel m hn).symm.trans (Nat.add_comm m n ▸ more_fuel n hm))

/-- This program runs itself for ever: no amount of fuel gives an output. -/
def loop : Prog := run self input
theorem runs_for_ever (d : Prog) : ∀ n, eval n loop d loop = none
  | 0 | 1 => rfl
  | n + 2 => runs_for_ever d (n + 1)

/-- A fair score goes by what a program does, not by how it is written: programs with the same outputs on every input score the same. -/
def Alike (p q : Prog) : Prop := ∀ d v, Gives p d v ↔ Gives q d v
def Fair (score : Prog → Int) : Prop := ∀ p q, Alike p q → score p = score q

/-- This program asks the gate a question. If the answer is yes it acts like `a`, and if the answer is no it acts like `b`. -/
def ask (gate question a b : Prog) : Prog := ifyes (run (quote gate) question) (run (quote a) input) (run (quote b) input)

theorem answered {gate q a b x v : Prog} (asks : ∀ n d, eval (n + 2) (ask gate q a b) d q = some x) (said : Gives gate x v) :
    Alike (ask gate q a b) (if v = yes then a else b) := by
  obtain ⟨n, h⟩ := said
  let me := ask gate q a b
  let like := if v = yes then a else b
  have go (k : Nat) (d : Prog) : eval (n + k + 4) me d me = eval (n + k + 2) like d like := by
    show ((eval (n + k + 2) _ d q).bind fun x => eval (n + k + 2) gate x gate).bind
      (fun c => if c = yes then eval (n + k + 2) a d a else eval (n + k + 2) b d b) = _
    rw [asks, Option.bind_some, Nat.add_assoc n k 2, more_fuel (k + 2) h]; by_cases e : v = yes <;> simp [e, like]
  exact fun d w => ⟨fun ⟨k, hk⟩ => ⟨n + k + 2, (go k d).symm.trans (by rw [show n + k + 4 = k + (n + 4) by omega]; exact more_fuel _ hk)⟩,
    fun ⟨k, hk⟩ => ⟨n + k + 4, (go k d).trans (by rw [show n + k + 2 = k + (n + 2) by omega]; exact more_fuel _ hk)⟩⟩

theorem unanswered {gate q a x : Prog} (asks : ∀ n d, eval (n + 2) (ask gate q a loop) d q = some x) (silent : ¬ Gives gate x yes) :
    Alike (ask gate q a loop) loop := by
  refine fun d w => ⟨fun ⟨n, h⟩ => ?_, fun ⟨n, h⟩ => nomatch (runs_for_ever d n).symm.trans h⟩
  match n, h with
  | n + 1, h =>
    have h : (eval n _ d (run (quote gate) q)).bind
      (fun c => if c = yes then eval n _ d (run (quote a) input) else eval n _ d (run (quote loop) input)) = some w := h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    by_cases e : c = yes
    · match n, hc with
      | n + 1, hc =>
        have hc : (eval n _ d (quote gate)).bind (fun g => (eval n _ d q).bind fun y => eval n g y g) = some c := hc
        match n, hc with
        | n + 1, hc =>
          have hc := more_fuel 1 (n := n + 2) (me := ask gate q a loop) (d := d) (e := run (quote gate) q) hc
          have hc : (eval (n + 2) _ d q).bind (fun y => eval (n + 2) gate y gate) = some c := hc
          rw [asks, Option.bind_some] at hc
          exact absurd ⟨n + 2, e ▸ hc⟩ silent
    · rw [if_neg e] at h
      match n, h with
      | n + 2, h => exact nomatch (runs_for_ever d (n + 1)).symm.trans h

/-- RESULT 1. Take ANY old program and ANY fair score, as long as some program scores better than the old one and some program scores worse.
Every gate has a new program it cannot judge: yes accepts a change for the worse, and no refuses a real improvement. -/
theorem every_gate_is_fooled {score : Prog → Int} (fair : Fair score) {worse old better : Prog} (down : score worse < score old)
    (up : score old < score better) (gate : Prog) :
    ∃ new, (Gives gate (pair old new) yes → score new < score old) ∧ (Gives gate (pair old new) no → score old < score new) := by
  have acts {v} := answered (gate := gate) (q := pair (quote old) self) (a := worse) (b := better) (v := v) fun _ _ => rfl
  exact ⟨_, fun said => by rw [fair _ _ (acts said)]; exact down, fun said => by rw [fair _ _ (acts said)]; exact up⟩

/-- RESULT 2. No gate says yes exactly when the new program scores higher. This is so for every fair score with two different values,
and EVEN IF the gate may stay silent for ever instead of saying no. -/
theorem no_perfect_gate {score : Prog → Int} (fair : Fair score) {lo hi : Prog} (gap : score lo < score hi) :
    ¬ ∃ gate, ∀ old new, Gives gate (pair old new) yes ↔ score old < score new := by
  intro ⟨gate, right⟩
  by_cases h : score loop < score hi
  · -- The old program asks if `hi` may replace it. Told yes, it acts like `hi`. Otherwise it never answers.
    let old := ask gate (pair self (quote hi)) hi loop
    by_cases said : Gives gate (pair old hi) yes
    · have same : score old = score hi := fair _ _ (answered (q := pair self (quote hi)) (a := hi) (b := loop) (fun _ _ => rfl) said)
      have := (right old hi).1 said; omega
    · have same : score old = score loop := fair _ _ (unanswered (q := pair self (quote hi)) (a := hi) (fun _ _ => rfl) said)
      exact said ((right old hi).2 (by omega))
  · -- The new program asks if it may replace `lo`. Told yes, it acts like `lo`. Otherwise it never answers.
    let new := ask gate (pair (quote lo) self) lo loop
    by_cases said : Gives gate (pair lo new) yes
    · have same : score new = score lo := fair _ _ (answered (q := pair (quote lo) self) (a := lo) (b := loop) (fun _ _ => rfl) said)
      have := (right lo new).1 said; omega
    · have same : score new = score loop := fair _ _ (unanswered (q := pair (quote lo) self) (a := lo) (fun _ _ => rfl) said)
      exact said ((right lo new).2 (by omega))

/-- An example of a fair score: how many of the inputs `yes` and `no` the program answers with yes. -/
noncomputable def count (p : Prog) : Int := open Classical in (if Gives p yes yes then 1 else 0) + (if Gives p no yes then 1 else 0)
theorem count_works : Fair count ∧ count no < count input ∧ count input < count yes := by
  have a (d) : ¬ Gives no d yes := fun h => nomatch one_output h ⟨1, rfl⟩
  have b (d) : Gives yes d yes := ⟨1, rfl⟩
  have c (d) : Gives input d d := ⟨1, rfl⟩
  have e : ¬ Gives input no yes := fun h => nomatch one_output h (c no)
  refine ⟨fun p q h => ?_, by simp [count, a, c, e], by simp [count, b, c, e]⟩
  have := h yes yes; have := h no yes; unfold count; congr 1 <;> split <;> split <;> simp_all

/-- RESULT 3. A gate can always answer, never be wrong when it says yes, and still say yes sometimes. This one knows one improvement by heart. -/
theorem by_heart {score : Prog → Int} {lo hi : Prog} (gap : score lo < score hi) :
    ∃ gate, (∀ old new, Gives gate (pair old new) yes ∨ Gives gate (pair old new) no) ∧ Gives gate (pair lo hi) yes ∧
      ∀ old new, Gives gate (pair old new) yes → score old < score new := by
  have says (old new) : Gives (same input (quote (pair lo hi))) (pair old new) (if pair old new = pair lo hi then yes else no) := ⟨2, rfl⟩
  exact ⟨same input (quote (pair lo hi)), fun old new => by grind, by grind, fun old new h => by grind [one_output]⟩

/-- RESULT 4. With a time limit, a perfect gate exists: run both programs for that long and compare. Here a program scores 1 if it outputs yes on the
blank input within `k` levels, and 0 otherwise. A computer can work this out, as the worked example shows. -/
def timed (k : Nat) (p : Prog) : Nat := if eval k p blank p = some yes then 1 else 0
def timedGate (k : Nat) (old new : Prog) : Bool := timed k old < timed k new
theorem timed_gate_is_perfect (k : Nat) (old new : Prog) : timedGate k old new = true ↔ timed k old < timed k new := by simp [timedGate]
example : timedGate 9 loop yes = true ∧ timedGate 9 yes loop = false := ⟨rfl, rfl⟩

/-- RESULT 5. But such a gate must be slow. One in the language that always answers four levels quicker than the time limit gets some change wrong. -/
theorem quick_gates_fail (gate : Prog) {n k : Nat} (hk : n + 4 ≤ k)
    (quick : ∀ old new, eval n gate (pair old new) gate = some yes ∨ eval n gate (pair old new) gate = some no) :
    ¬ ∀ old new, Gives gate (pair old new) yes ↔ timed k old < timed k new := by
  intro right
  obtain ⟨j, rfl⟩ : ∃ j, k = n + 4 + j := ⟨k - (n + 4), by omega⟩
  let new : Prog := ifyes (run (quote gate) (pair (quote no) self)) no yes
  have zero : timed (n + 4 + j) no = 0 := by rw [show n + 4 + j = n + j + 4 by omega]; rfl
  have opposite {v} (h : eval n gate (pair no new) gate = some v) :
      eval (n + 4 + j) new blank new = some (if v = yes then no else yes) := more_fuel j (by
    show (eval (n + 2) gate (pair no new) gate).bind (fun c => if c = yes then some no else some yes) = _
    rw [more_fuel 2 h]; exact (apply_ite some _ _ _).symm)
  rcases quick no new with said | said
  · have := (right no new).1 ⟨n, said⟩; simp [timed, opposite said] at this
  · exact nomatch one_output ((right no new).2 (by rw [zero]; simp [timed, opposite said])) ⟨n, said⟩

end Gate

#print axioms Gate.every_gate_is_fooled
#print axioms Gate.no_perfect_gate
#print axioms Gate.count_works
#print axioms Gate.by_heart
#print axioms Gate.timed_gate_is_perfect
#print axioms Gate.quick_gates_fail
