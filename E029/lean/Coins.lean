import LCutoff
/-!
The full language of Marić, Sprenger and Basin, yes/no inputs: leaders, timestamps and now also randomness (CAV 2017, section 3.4; the formal rules are in Marić's thesis, chapter 6).
Built on Leaders.lean. Lean 4.24.0, no Mathlib.

**What a coin is.** In a randomised algorithm a machine whose input update fails does not keep its old input but takes some bit. The paper models randomness "as non-determinism": the bit can be anything.
So agreement here means: no outcome of the coins ever leads to two different decisions.

**What termination means.** The usual promise "everybody decides with probability 1" rests on an event that almost surely happens at some time, the *lucky toss*, where all machines draw the same helpful bit.
The paper adds a label λ for it ("indicating that a lucky toss occurred"), which is part of the communication predicate just like the promises about the network.
Here `lucky t` says that phase `t` has this label. Then termination is an ordinary property: in every run that keeps the promises, every machine decides.
The step from "there is almost surely a lucky phase" to "probability 1" is not part of the paper's theorem and not part of this file.

**Which bit a lucky toss gives.** CAV says only "inspired by the Ben-Or algorithm". In the thesis the bit is `Lt(t₀, t₁)`, where `Lt` belongs to the algorithm and `t_b` is the largest share used in the algorithm
that is passed by the number of machines that did update their input to `b` (negative if there is none). Here `toss` gets, for each `b`, how many of the shares 0/d, 1/d, ..., (d-1)/d are passed (`level`).
This tells at least as much as `t_b`, so every rule `Lt` can be written this way (`top_level`).

**What is asked of the algorithm.** The paper asks for uniform agreement, termination, non-triviality ("any value decided upon was input to some process") and stability. Non-triviality comes for free without coins, but not with them, so it is asked for here.
Stability (a decided machine stays decided) is built in: a decision is an event, and agreement is about all decisions at all times.

**Coins and timestamps** are never combined: the paper assumes that an algorithm does not use both.
-/
namespace Machines

/-- How many of the shares 0/d, 1/d, ..., (d-1)/d are passed by `c` of `n` machines: `c` divided by `n/d`, rounded up (see `level_spec`). -/
def level (d n c : Nat) : Nat := (d * c + n - 1) / n

/-- An algorithm in the full language. `phase t` lists the rounds of phase `t` with the promises of the network. `stamped`: inputs have timestamps. `coins`: the algorithm is randomised.
`lucky t`: phase `t` is promised a lucky toss. `toss`: the bit that a lucky toss gives, from the levels of the numbers of machines that wrote 0 and 1. -/
structure Algorithm where
  phase : Nat → Stage
  stamped : Bool
  coins : Bool
  lucky : Nat → Bool
  toss : Nat → Nat → Bool

/-- The phase has an instruction that updates the inputs. Without one no update can fail, and no coin is tossed. -/
def Stage.updates : Stage → Bool
  | stem _ _ rest => rest.updates
  | fork .. => true
  | apart i _ => i.isSome

/-- The bit of a lucky toss, if the machines write `i` as their new inputs. -/
def Algorithm.bit (A : Algorithm) (d n : Nat) (i : Fin n → Vote) : Bool := A.toss (level d n (count fun p => i p == some false)) (level d n (count fun p => i p == some true))

/-- A run. It differs from `LedRun` only in what happens to a machine whose input update fails (`i p = none`) in a randomised algorithm: it takes the bit `flip t p`, which is arbitrary unless the toss is lucky. -/
structure CoinRun (d n : Nat) (A : Algorithm) where
  input : Nat → Fin n → Bool
  time : Nat → Fin n → Nat
  leader : Nat → Fin n
  flip : Nat → Fin n → Bool
  decide : Nat → Fin n → Vote
  start : ∀ p, time 0 p = 0
  step : ∀ t, ∃ i, (A.phase t).run d n (leader t) (inputs A.stamped (input t) (time t)) i (decide t) ∧
    (∀ p, input (t + 1) p = (i p).getD (if A.coins && (A.phase t).updates then flip t p else input t p) ∧ time (t + 1) p = if i p = none then time t p else t + 1) ∧
    (A.lucky t = true → ∀ p, flip t p = A.bit d n i)

def CoinDisagrees (d n : Nat) (A : Algorithm) : Prop := ∃ r : CoinRun d n A, ∃ t p s q, r.decide t p = some false ∧ r.decide s q = some true
def CoinHangs (d n : Nat) (A : Algorithm) : Prop := ∃ r : CoinRun d n A, ∃ p, ∀ t, r.decide t p = none
/-- Somebody decides a value that was nobody's input. -/
def CoinInvents (d n : Nat) (A : Algorithm) : Prop := ∃ r : CoinRun d n A, ∃ t p v, r.decide t p = some v ∧ ∀ q, r.input 0 q ≠ v
/-- With `n` machines, whoever leads and however the coins fall: no two decisions ever differ, everybody decides at some time, and every decision was somebody's input. -/
def CoinSolves (d n : Nat) (A : Algorithm) : Prop := ¬ CoinDisagrees d n A ∧ ¬ CoinHangs d n A ∧ ¬ CoinInvents d n A

/-- The rules. -/
def CoinLegal (d : Nat) (A : Algorithm) : Prop := LedLegal d A.stamped A.phase ∧ ¬ (A.stamped = true ∧ A.coins = true)

/-! ### The levels -/

theorem level_eq (d n c : Nat) : level d n c = slot d n c := rfl
/-- Share `k/d` is passed if and only if the level is above `k`. -/
theorem level_spec {d n k c : Nat} (hn : 0 < n) : k < level d n c ↔ k * n < d * c := lt_slot hn
/-- The largest member of `K` below `s`, if any. -/
def top (K : List Nat) (s : Nat) : Option Nat := (K.filter (· < s)).max?
/-- The thesis's `t_b`, the largest share used in the algorithm that `c` machines pass, can be read off the level. So every rule `Lt` of the thesis is a rule `toss` here, `fun a b => Lt (top K a) (top K b)`. -/
theorem top_level {d n c : Nat} (hn : 0 < n) (K : List Nat) : top K (level d n c) = (K.filter fun k => k * n < d * c).max? := by
  unfold top; congr 1; exact List.filter_congr fun k _ => by simp [level_spec hn]

/-! ### Without coins nothing is new -/

theorem Stage.updates_side (A : Stage) : A.updates = (A.side true).isSome := by
  induction A with
  | stem k G rest ih => simp [updates, side, ih]
  | fork k G H a c => simp [updates, side]
  | apart a c => simp [updates, side]
/-- A value written in a first round was somebody's input. -/
theorem Link.round_inputs {n d : Nat} {k : Link} {G : Guard} {l : Fin n} {stamped : Bool} {a : Fin n → Bool} {τ : Fin n → Nat} {y : Fin n → Vote}
    (r : k.round d n l G (inputs stamped a τ) y) {p : Fin n} {v : Bool} (h : y p = some v) : ∃ q, a q = v := by
  obtain ⟨S, _, g⟩ := r
  have g := g p; split at g
  · rw [h] at g; cases g
  · rw [h] at g
    have pos := Guard.allows.pos g
    cases stamped with
    | false => obtain ⟨q, hq⟩ := num_pos.1 (Nat.lt_of_lt_of_le pos (heard_le ..)); exact ⟨q, Option.some.inj hq⟩
    | true =>
      simp only [inputs, if_true, latest] at pos; split at pos
      next h => obtain ⟨q, -, e, -⟩ := h; exact ⟨q, e⟩
      next => exact absurd pos (Nat.lt_irrefl 0)
theorem ends_inputs {n d : Nat} {l : Fin n} {stamped : Bool} {a : Fin n → Bool} {τ : Fin n → Nat} {P : Option Line} {o : Fin n → Vote}
    (r : ends d n l P (inputs stamped a τ) o) {p : Fin n} {v : Bool} (h : o p = some v) : ∃ q, a q = v := by
  rcases P with _ | (_ | _)
  · rw [show o = _ from r] at h; cases h
  · exact Link.round_inputs r h
  · obtain ⟨z, r, r'⟩ := r; obtain ⟨q, hq⟩ := Line.values _ r' h; exact Link.round_inputs r hq
/-- **Without coins every decision was somebody's input.** -/
theorem led_decision_was_input {d n : Nat} {stamped : Bool} {A : Nat → Stage} (r : LedRun d n stamped A) {t : Nat} {p : Fin n} {v : Bool} (h : r.decide t p = some v) : ∃ q, r.input 0 q = v := by
  have back : ∀ t q, ∃ q', r.input 0 q' = r.input t q := fun t => by
    induction t with
    | zero => exact fun q => ⟨q, rfl⟩
    | succ t ih =>
      intro q
      obtain ⟨i, s, e⟩ := r.step t
      rw [(e q).1]
      cases h : i q with
      | none => exact ih q
      | some w => obtain ⟨q', hq'⟩ := ends_inputs ((A t).sides s).1 h; obtain ⟨q'', hq''⟩ := ih q'; exact ⟨q'', hq''.trans hq'⟩
  obtain ⟨i, s, -⟩ := r.step t
  obtain ⟨q, hq⟩ := ends_inputs ((A t).sides s).2 h; obtain ⟨q', hq'⟩ := back t q; exact ⟨q', hq'.trans hq⟩

/-- Without coins, the runs are those of Leaders.lean. -/
theorem CoinRun.led {d n : Nat} {A : Algorithm} (e : A.coins = false) (r : CoinRun d n A) : ∃ r' : LedRun d n A.stamped A.phase, r'.decide = r.decide ∧ r'.input = r.input :=
  ⟨⟨r.input, r.time, r.leader, r.decide, r.start, fun t => by obtain ⟨i, h, s, -⟩ := r.step t; exact ⟨i, h, by simpa [e] using s⟩⟩, rfl, rfl⟩
theorem LedRun.coin {d n : Nat} {A : Algorithm} (e : A.coins = false) (r : LedRun d n A.stamped A.phase) : ∃ r' : CoinRun d n A, r'.decide = r.decide ∧ r'.input = r.input := by
  obtain ⟨i, h⟩ := Classical.skolem.1 r.step
  exact ⟨⟨r.input, r.time, r.leader, fun t _ => A.bit d n (i t), r.decide, r.start, fun t => ⟨i t, (h t).1, by simpa [e] using (h t).2, fun _ _ => rfl⟩⟩, rfl, rfl⟩
/-- **Leaders.lean is the special case without coins.** -/
theorem coinSolves_iff {d n : Nat} {A : Algorithm} (e : A.coins = false) : CoinSolves d n A ↔ LedSolves d n A.stamped A.phase := by
  constructor
  · exact fun h => ⟨fun ⟨r, b⟩ => by obtain ⟨r', e, -⟩ := r.coin e; exact h.1 ⟨r', e ▸ b⟩, fun ⟨r, b⟩ => by obtain ⟨r', e, -⟩ := r.coin e; exact h.2.1 ⟨r', e ▸ b⟩⟩
  · refine fun h => ⟨fun ⟨r, b⟩ => by obtain ⟨r', e, -⟩ := r.led e; exact h.1 ⟨r', e ▸ b⟩, fun ⟨r, b⟩ => by obtain ⟨r', e, -⟩ := r.led e; exact h.2 ⟨r', e ▸ b⟩, fun ⟨r, t, p, v, hp, no⟩ => ?_⟩
    obtain ⟨r', e1, e2⟩ := r.led e
    obtain ⟨q, hq⟩ := led_decision_was_input r' (by rw [e1]; exact hp); exact no q (by rw [← e2]; exact hq)
end Machines
