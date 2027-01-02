import Cutoff
import Examples
/-!
More about the two examples and about what the language itself guarantees. Lean 4.24.0, no Mathlib.

* Every legal algorithm has a run, from any inputs and with any number of machines. So no claim holds only because there is nothing to check.
* Whatever is decided was somebody's input.
* `cycle` breaks agreement from 3 machines on. So it says nothing against `d + 1` for consensus as a whole.
-/
namespace Machines
variable {d n : Nat} {A : Nat → Phase}

/-- Every legal algorithm has a run from any inputs. -/
theorem run_exists (legal : Legal d A) (hn : 0 < n) (start : Fin n → Bool) : ∃ r : Run d n A, r.input 0 = start :=
  have ⟨r, h, _⟩ := Run.total legal hn 0 start; ⟨r, h⟩

/-- Whatever is decided was somebody's input. This needs no rule at all. -/
theorem decision_was_input (r : Run d n A) {t : Nat} {p : Fin n} {v : Bool} (h : r.decide t p = some v) : ∃ q, r.input 0 q = v := by
  have back (t : Nat) (p : Fin n) : ∃ q, r.input 0 q = r.input t p := by
    induction t generalizing p with
    | zero => exact ⟨p, rfl⟩
    | succ t ih =>
      obtain ⟨i, c, e⟩ := r.step t
      cases w : i p with
      | none => simpa [e p, w] using ih p
      | some u =>
        obtain ⟨q, hq⟩ := (A t).values c (.inl w)
        obtain ⟨s, hs⟩ := ih q
        exact ⟨s, by simpa [e p, w, hs] using hq⟩
  obtain ⟨i, c, -⟩ := r.step t
  obtain ⟨q, hq⟩ := (A t).values c (.inr h)
  obtain ⟨s, hs⟩ := back t q
  exact ⟨s, by simpa [hs] using hq⟩

/-- If everybody hears everybody, every promise of a share below 1 is kept. -/
theorem ok_full (hn : 0 < n) {w : Net} (hw : ∀ k, w.hear = some k → k < d) : w.ok d n fun _ _ => true :=
  ⟨fun k e _ => by rw [count_true]; exact Nat.mul_lt_mul_of_pos_right (hw k e) hn, fun _ _ _ => rfl⟩

/-- Any first `m` phases that follow the rules can be continued for ever: some run has the same first inputs and the same first `m` decisions. -/
theorem run_from (legal : Legal d A) (hn : 0 < n) (m : Nat) (input : Nat → Fin n → Bool) (dec : Nat → Fin n → Vote)
    (step : ∀ t, t < m → ∃ i, (A t).run d n (fun p => some (input t p)) i (dec t) ∧ ∀ p, input (t + 1) p = (i p).getD (input t p)) :
    ∃ r : Run d n A, r.input 0 = input 0 ∧ ∀ t, t < m → r.decide t = dec t := by
  obtain ⟨I, h⟩ := Classical.skolem.mp fun t => Classical.skolem.mp fun a : Fin n → Bool => (A t).total (legal.1 t) hn fun p => some (a p)
  obtain ⟨C, h⟩ := Classical.skolem.mp fun t => Classical.skolem.mp (h t)
  let state : Nat → Fin n → Bool := fun t => Nat.rec (input 0) (fun t a => if t < m then input (t + 1) else fun p => (I t a p).getD (a p)) t
  have same (t) (ht : t ≤ m) : state t = input t := by cases t with
    | zero => rfl
    | succ t => exact if_pos ht
  refine ⟨⟨state, fun t => if t < m then dec t else C t (state t), fun t => ?_⟩, rfl, fun t ht => if_pos ht⟩
  by_cases ht : t < m
  · simpa [ht, same t (Nat.le_of_lt ht), same (t + 1) ht] using step t ht
  · exact ⟨I t (state t), by simpa [ht] using h t (state t), fun p => by simp [state, ht]⟩

/-- If everybody hears everybody, `any` with share 0 lets all take any one value that was sent. -/
theorem take_round (hn : 0 < n) (hd : 0 < d) {w : Net} (hw : ∀ k, w.hear = some k → k < d) {x : Fin n → Vote} {v : Bool} (q : Fin n) (hq : x q = some v) :
    round d n w ⟨0, .any⟩ x fun _ => some v :=
  ⟨_, ok_full hn hw, fun _ => (any_gives hd).mpr (by simpa using ⟨q, hq⟩)⟩

/-- From 3 machines on, two machines can decide differently in `cycle`: in the first phase all decide 1, and machine 0 alone has new input 1. In the second phase all note a 0 and decide it. -/
theorem cycle_disagrees (hd : 2 ≤ d) (hn : 2 < n) : Disagrees d n (cycle d) := by
  have hd0 : 0 < d := by omega
  have hn0 : 0 < n := by omega
  have lose : 1 * n < d * (n - 1) := Nat.lt_of_lt_of_le (show 1 * n < 2 * (n - 1) by omega) (Nat.mul_le_mul_right _ hd)
  obtain ⟨r, -, h⟩ := run_from (cycle_legal hd) hn0 2 (fun | 0, q => decide (1 ≤ q.val) | 1, q => decide (q.val = 0) | _ + 2, _ => false)
    (fun t _ => some (decide (t = 0))) fun t ht => by
      match t with
      | 0 => exact ⟨_, ⟨_, _, split_round lose fun p => decide (p.val = 0), rfl, take_round hn0 hd0 (by simp; omega) ⟨0, hn0⟩ rfl⟩, by simp⟩
      | 1 =>
        have all : 1 * n < d * count fun _ : Fin n => true := by rw [count_true]; exact Nat.mul_lt_mul_of_pos_right hd hn0
        have note := any_takes (a := fun q => decide (q.val = 0)) all ⟨1, by omega⟩ rfl
        exact ⟨_, ⟨fun _ => some false, fun _ => some false, ⟨_, ok_full hn0 (by simp), fun _ => ⟨note, note⟩⟩,
          take_round hn0 hd0 (by simp) ⟨0, hn0⟩ rfl, take_round hn0 hd0 (by simp; omega) ⟨0, hn0⟩ rfl⟩, by simp⟩
  exact ⟨r, 1, ⟨0, hn0⟩, 0, ⟨0, hn0⟩, by rw [h 1 (by omega)]; rfl, by rw [h 0 (by omega)]; rfl⟩

end Machines
