import Char
/-! What a machine can write in one round. Lean 4.24.0, no Mathlib. -/
namespace Wide
variable {d n : Nat} {R : Rule} {x : Fin n → Vote} {S : Fin n → Bool}

theorem least_num {P : Nat → Prop} : (∃ k, P k) → ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  rintro ⟨k, hk⟩; induction k using Nat.strongRecOn with
  | _ k ih => by_cases h : ∃ j, j < k ∧ P j
              · obtain ⟨j, l, hj⟩ := h; exact ih j l hj
              · exact ⟨k, hk, fun j hj => Nat.le_of_not_lt fun l => h ⟨j, l, hj⟩⟩

theorem times_pos {v : Nat} : 0 < times x S v ↔ hears x S v := by simp [times, count_pos, hears]
theorem times_le_size (v : Nat) : times x S v ≤ size x S := count_mono fun q => by
  cases h : x q with | none => simp | some w => simp; exact fun a _ => a
theorem size_le : size x S ≤ count S := count_mono fun q => by simp; exact fun h _ => h
theorem size_pos : 0 < size x S ↔ ∃ v, hears x S v := by
  simp only [size, count_pos, Bool.and_eq_true, Option.isSome_iff_exists, hears]
  exact ⟨fun ⟨q, a, v, b⟩ => ⟨v, q, a, b⟩, fun ⟨v, q, a, b⟩ => ⟨q, a, v, b⟩⟩
/-- Two different values are heard from two different machines. -/
theorem times_two {v w : Nat} (h : v ≠ w) : times x S v + times x S w ≤ size x S := by
  rw [size, count_split (fun q => S q && (x q).isSome) fun q => x q == some v]
  refine Nat.add_le_add (count_mono fun q => ?_) (count_mono fun q => ?_)
  · cases x q <;> simp
  · cases x q <;> simp; exact fun a e => ⟨a, by omega⟩
theorem size_full (h : ∀ p, x p ≠ none) : size x S = count S := count_congr fun q => by
  cases e : x q with | none => exact absurd e (h q) | some v => simp

theorem op_hears {o : Op} {v : Nat} (h : o.is x S v) : hears x S v := by cases o <;> exact h.1
theorem takes_hears {v : Nat} (h : R.takes d x S v) : hears x S v := by
  rcases h with h | ⟨_, o, _, h⟩; exact h.1; exact op_hears h
theorem gives_hears {v : Nat} (h : R.gives d x S (some v)) : hears x S v := takes_hears h
theorem op_total (o : Op) (h : ∃ v, hears x S v) : ∃ v, o.is x S v := by
  cases o with
  | min => obtain ⟨v, a, b⟩ := least_num h; exact ⟨v, a, b⟩
  | smor =>
    obtain ⟨m, ⟨v, hv, e⟩, hm⟩ := least_num (P := fun m => ∃ v, hears x S v ∧ m = n - times x S v) (by obtain ⟨v, hv⟩ := h; exact ⟨_, v, hv, rfl⟩)
    obtain ⟨w, ⟨hw, ew⟩, mw⟩ := least_num (P := fun w => hears x S w ∧ m = n - times x S w) ⟨v, hv, e⟩
    refine ⟨w, hw, fun u hu => ?_⟩
    have a := hm _ ⟨u, hu, rfl⟩; have b : times x S u ≤ n := count_le _; have c : times x S w ≤ n := count_le _
    rcases Nat.lt_or_ge (times x S u) (times x S w) with l | l
    · exact Or.inl l
    · exact Or.inr ⟨by omega, mw u ⟨hu, by omega⟩⟩
theorem op_unique {o : Op} {v w : Nat} (a : o.is x S v) (b : o.is x S w) : v = w := by
  cases o with
  | min => exact Nat.le_antisymm (a.2 w b.1) (b.2 v a.1)
  | smor => have := a.2 w b.1; have := b.2 v a.1; omega
theorem takes_unique {v w : Nat} (a : R.takes d x S v) (b : R.takes d x S w) : v = w := by
  rcases a with a | ⟨⟨u, u', hu, hu', ne⟩, o, ho, ha⟩
  · rcases b with b | ⟨⟨u, u', hu, hu', ne⟩, _⟩
    · exact b.2.1 v a.1
    · exact absurd ((a.2.1 u hu).trans (a.2.1 u' hu').symm) ne
  · rcases b with b | ⟨_, o', ho', hb⟩
    · exact absurd ((b.2.1 u hu).trans (b.2.1 u' hu').symm) ne
    · rw [ho] at ho'; cases ho'; exact op_unique ha hb
theorem gives_unique {u w : Vote} (a : R.gives d x S u) (b : R.gives d x S w) : u = w := by
  cases u with
  | none => cases w with | none => rfl | some w => exact absurd b (a w)
  | some v => cases w with | none => exact absurd a (b v) | some w => rw [takes_unique a b]
theorem gives_total (d : Nat) (R : Rule) (x : Fin n → Vote) (S : Fin n → Bool) : ∃ u, R.gives d x S u := by
  by_cases h : ∃ v, R.takes d x S v
  · obtain ⟨v, h⟩ := h; exact ⟨some v, h⟩
  · exact ⟨none, fun v hv => h ⟨v, hv⟩⟩

/-- Every value in the field is `v`. -/
def only (v : Nat) (x : Fin n → Vote) : Prop := ∀ p w, x p = some w → w = v
theorem only_gives {v : Nat} (h : only v x) {u : Vote} (g : R.gives d x S u) : ∀ w, u = some w → w = v := by
  rintro w rfl; obtain ⟨q, _, e⟩ := gives_hears g; exact h q w e

/-- Only one value was heard, often enough. -/
theorem takes_one (hn : 0 < n) {v : Nat} (h : hears x S v) (o : ∀ w, hears x S w → w = v) (l : 1 ≤ R.one) (s : R.one ≤ slot d n (size x S)) : R.takes d x S v :=
  Or.inl ⟨h, o, (one_ok hn).2 ⟨l, s⟩⟩
theorem pos_of_slot (hn : 0 < n) {c : Nat} (h : 1 ≤ slot d n c) : 0 < c := by
  rcases Nat.eq_zero_or_pos c with e | e
  · rw [e, slot_zero hn] at h; omega
  · exact e

/-- If all machines hold `v` and the round is solo-safe, `v` is written. -/
theorem gives_all (hn : 0 < n) {v : Nat} (h : ∀ p, x p = some v) {l : Nat} (sol : R.solo l) (s : l ≤ slot d n (count S)) {u : Vote} (g : R.gives d x S u) : u = some v := by
  have f : size x S = count S := size_full fun p => by simp [h p]
  obtain ⟨q, hq⟩ := count_pos.1 (pos_of_slot hn (Nat.le_trans sol.1 (Nat.le_trans sol.2 s)))
  exact gives_unique g (show R.takes d x S v from takes_one hn ⟨q, hq, h q⟩ (fun w ⟨q, _, e⟩ => by rw [h q] at e; exact (Option.some.inj e).symm) sol.1 (by rw [f]; exact Nat.le_trans sol.2 s))

/-- A round that is firm with `n` machines. For `n ≥ 2d` this is the paper's "non-preserving" (or the round is solo-safe and has no lines to miss). -/
def Rule.firmAt (d n : Nat) (R : Rule) (h : Nat) : Prop := 1 ≤ R.one ∧ R.one ≤ h ∧ 1 ≤ R.two ∧ ∀ s, 2 ≤ s → h ≤ slot d n s → R.two ≤ slot d n s
theorem Rule.firm.at {h : Nat} (f : R.firm h) : R.firmAt d n h := ⟨f.1, f.2.2.1, f.2.1, fun _ _ b => Nat.le_trans f.2.2.2 b⟩

/-- If nobody holds a blank and the round is firm, nobody writes a blank. -/
theorem gives_some (hn : 0 < n) (h : ∀ p, x p ≠ none) {l : Nat} (f : R.firmAt d n l) (s : l ≤ slot d n (count S)) {u : Vote} (g : R.gives d x S u) : u ≠ none := by
  rintro rfl
  have e : size x S = count S := size_full h
  obtain ⟨q, hq⟩ := count_pos.1 (pos_of_slot hn (Nat.le_trans f.1 (Nat.le_trans f.2.1 s)))
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h q)
  have hv : hears x S v := ⟨q, hq, hv⟩
  by_cases o : ∀ w, hears x S w → w = v
  · exact g v (takes_one hn hv o f.1 (by rw [e]; exact Nat.le_trans f.2.1 s))
  · simp only [Classical.not_forall] at o; obtain ⟨w, hw, ne⟩ := o
    have t : 2 ≤ count S := by have := times_two (x := x) (S := S) ne; have := times_pos.2 hv; have := times_pos.2 hw; omega
    obtain ⟨o, ho⟩ := line_some f.2.2.1 (f.2.2.2 _ t s)
    obtain ⟨z, hz⟩ := op_total (x := x) (S := S) o ⟨v, hv⟩
    exact g z (Or.inr ⟨⟨w, v, hw, hv, ne⟩, o, by rw [pick_line hn, e]; exact ho, hz⟩)

end Wide
