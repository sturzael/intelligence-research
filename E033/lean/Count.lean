import Model
/-! Counting and rounding. The first part is copied from E027/lean/Base.lean. Lean 4.24.0, no Mathlib. -/
namespace Wide
variable {n d : Nat}

theorem count_succ (P : Fin (n + 1) → Bool) : count P = (if P 0 then 1 else 0) + count (fun i => P i.succ) := by
  simp only [count, List.finRange_succ, List.countP_cons, List.countP_map]; exact Nat.add_comm _ _
theorem count_congr {P Q : Fin n → Bool} (h : ∀ i, P i = Q i) : count P = count Q := by rw [funext h]
theorem count_le (P : Fin n → Bool) : count P ≤ n := by
  have := List.countP_le_length (p := P) (l := List.finRange n); simpa [count] using this
theorem count_mono {P Q : Fin n → Bool} (h : ∀ i, P i = true → Q i = true) : count P ≤ count Q := List.countP_mono_left fun i _ => h i
theorem count_pos : ∀ {n : Nat} {P : Fin n → Bool}, 0 < count P ↔ ∃ i, P i = true
  | 0, _ => ⟨fun h => by simp [count] at h, fun ⟨i, _⟩ => i.elim0⟩
  | n + 1, P => by
    rw [count_succ]; have ih := count_pos (P := fun i => P i.succ)
    constructor
    · intro h; by_cases p : P 0 = true
      · exact ⟨0, p⟩
      · obtain ⟨i, hi⟩ := ih.1 (by simpa [p] using h); exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩; refine Fin.cases (fun h => ?_) (fun i h => ?_) i hi
      · simp [h]; omega
      · have := ih.2 ⟨i, h⟩; omega
theorem count_zero {P : Fin n → Bool} : count P = 0 ↔ ∀ i, P i = false := by
  have := count_pos (P := P); simp only [← Bool.not_eq_true, ← not_exists, ← this]; omega
theorem count_true : ∀ n, count (fun _ : Fin n => true) = n
  | 0 => rfl
  | n + 1 => by rw [count_succ, count_true n]; simp; omega
theorem count_split (P Q : Fin n → Bool) : count P = count (fun i => P i && Q i) + count (fun i => P i && !Q i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count_succ P, count_succ, count_succ, ih (fun i => P i.succ) (fun i => Q i.succ)]; cases P 0 <;> cases Q 0 <;> simp <;> omega
theorem count_not (P : Fin n → Bool) : count P + count (fun i => !P i) = n := by
  have := count_split (fun _ : Fin n => true) P; simpa [count_true] using this.symm
/-- Two groups without a common member. -/
theorem count_disjoint {P Q : Fin n → Bool} (h : ∀ i, P i = true → Q i = false) : count P + count Q ≤ n := by
  have a := count_not P; have b : count Q ≤ count fun i => !P i := count_mono fun i hi => by
    cases p : P i with | false => rfl | true => rw [h i p] at hi; cases hi
  omega
/-- Any number up to the size of a group can be picked from it. -/
theorem exists_sub : ∀ {n : Nat} (P : Fin n → Bool) (k : Nat), k ≤ count P → ∃ Q : Fin n → Bool, (∀ i, Q i = true → P i = true) ∧ count Q = k
  | 0, _, k, h => ⟨fun _ => false, by simp, by simp [count] at h ⊢; omega⟩
  | n + 1, P, k, h => by
    rw [count_succ] at h
    by_cases p : P 0 = true ∧ 0 < k
    · obtain ⟨Q, sub, c⟩ := exists_sub (fun i => P i.succ) (k - 1) (by simp [p.1] at h; omega)
      refine ⟨Fin.cases true Q, fun i => Fin.cases (fun _ => p.1) (fun i => sub i) i, ?_⟩
      rw [count_succ]; show (if true = true then 1 else 0) + count (fun i => Q i) = k; rw [if_pos rfl]; have := p.2
      exact (by omega : ∀ c, c = k - 1 → 1 + c = k) _ c
    · obtain ⟨Q, sub, c⟩ := exists_sub (fun i => P i.succ) k (by by_cases q : P 0 = true <;> simp [q] at h p <;> omega)
      refine ⟨Fin.cases false Q, fun i => Fin.cases (by simp) (fun i => sub i) i, ?_⟩
      rw [count_succ]; show (if false = true then 1 else 0) + count (fun i => Q i) = k; simpa using c

/-- `d·c/n` rounded up: how many of the shares 0/d, 1/d, ... a group of `c` out of `n` machines exceeds. -/
def slot (d n c : Nat) : Nat := (d * c + n - 1) / n
theorem lt_slot (hn : 0 < n) {k c : Nat} : k < slot d n c ↔ k * n < d * c := by
  rw [slot, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hn, Nat.add_mul]; omega
theorem slot_zero (hn : 0 < n) : slot d n 0 = 0 := by
  have := lt_slot (d := d) hn (k := 0) (c := 0); simp at this; omega
theorem slot_mono {a b : Nat} (h : a ≤ b) : slot d n a ≤ slot d n b :=
  Nat.div_le_div_right (by have := Nat.mul_le_mul_left d h; omega)
theorem slot_pos (hn : 0 < n) (hd : 0 < d) {c : Nat} : 0 < slot d n c ↔ 0 < c := by
  rw [lt_slot hn]; simp [Nat.mul_pos_iff_of_pos_left hd]
theorem slot_all (hn : 0 < n) : slot d n n = d := by
  rcases Nat.lt_trichotomy (slot d n n) d with h | h | h
  · have := mt (lt_slot hn (k := slot d n n) (c := n)).2 (Nat.lt_irrefl _); exact absurd (Nat.mul_lt_mul_of_pos_right h hn) this
  · exact h
  · have := (lt_slot hn).1 h; omega
theorem slot_le (hn : 0 < n) {c : Nat} (h : c ≤ n) : slot d n c ≤ d := Nat.le_trans (slot_mono h) (Nat.le_of_eq (slot_all hn))
/-- Splitting a group never loses a share. -/
theorem slot_add (hn : 0 < n) (a b : Nat) : slot d n (a + b) ≤ slot d n a + slot d n b := by
  refine Nat.le_of_not_lt fun h => ?_
  have := (lt_slot hn).1 h
  have p := mt (lt_slot hn (k := slot d n a) (c := a)).2 (Nat.lt_irrefl _)
  have q := mt (lt_slot hn (k := slot d n b) (c := b)).2 (Nat.lt_irrefl _)
  rw [Nat.add_mul, Nat.mul_add] at this; omega
/-- **Two groups always fit into d + 1 machines.** Three may not, and that is where the published 2d + 1 comes from. -/
theorem two_fit (hn : 0 < n) {a b : Nat} (h : a + b ≤ n) : slot d n a + slot d n b ≤ d + 1 := by
  rcases Nat.eq_zero_or_pos (slot d n a) with ha | ha
  · have := slot_le (d := d) hn (c := b) (by omega); omega
  rcases Nat.eq_zero_or_pos (slot d n b) with hb | hb
  · have := slot_le (d := d) hn (c := a) (by omega); omega
  have p := (lt_slot (d := d) hn (k := slot d n a - 1) (c := a)).1 (by omega)
  have q := (lt_slot (d := d) hn (k := slot d n b - 1) (c := b)).1 (by omega)
  have r : (slot d n a - 1 + (slot d n b - 1)) * n < d * n := by
    have := Nat.mul_le_mul_left d h; rw [Nat.add_mul]; rw [Nat.mul_add] at this; omega
  have := Nat.lt_of_mul_lt_mul_right r; omega
end Wide
