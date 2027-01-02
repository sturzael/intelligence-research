import Words
/-! Choosing which large machine each small machine copies, when old inputs are kept where nothing is written. Pure counting, no voting. -/
namespace Machines
variable {n d : Nat}

/-! ### Groups of a given size -/

/-- What a larger group has beyond a smaller one. -/
theorem count_diff {P R : Fin n → Bool} (sub : ∀ i, P i = true → R i = true) : count P + count (fun i => R i && !P i) = count R := by
  rw [count_split R P, count_congr fun i => Bool.and_eq_right_iff_imp.2 (sub i)]

/-- Between a group and a larger one there are groups of every size in between. -/
theorem exists_between {P R : Fin n → Bool} (sub : ∀ i, P i = true → R i = true) {k : Nat} (hp : count P ≤ k) (hr : k ≤ count R) :
    ∃ T : Fin n → Bool, count T = k ∧ (∀ i, P i = true → T i = true) ∧ ∀ i, T i = true → R i = true := by
  have a := count_diff sub
  obtain ⟨S, out, size⟩ := exists_sub (fun i => R i && !P i) (count R - k) (by omega)
  have b := count_diff (P := S) (R := R) (by grind)
  exact ⟨fun i => R i && !S i, by omega, by grind, by grind⟩

/-- The same with a third group `Q` between the two, and with as few members from outside `Q` as possible. -/
theorem exists_chain {P Q R : Fin n → Bool} (pq : ∀ i, P i = true → Q i = true) (qr : ∀ i, Q i = true → R i = true) {k : Nat} (hp : count P ≤ k) (hr : k ≤ count R) :
    ∃ T : Fin n → Bool, count T = k ∧ (∀ i, P i = true → T i = true) ∧ (∀ i, T i = true → R i = true) ∧ count (fun i => T i && !Q i) ≤ k - count Q := by
  rcases Nat.le_total k (count Q) with h | h
  · obtain ⟨T, size, pt, tq⟩ := exists_between pq hp h
    exact ⟨T, size, pt, by grind, by rw [count_zero.2 (by grind)]; omega⟩
  · obtain ⟨T, size, qt, tr⟩ := exists_between qr h hr
    have := count_diff qt
    exact ⟨T, size, by grind, tr, by omega⟩

/-! ### Shares -/

/-- Two groups that overlap fit as well, if the overlap may be counted twice. -/
theorem overlap_fit (hn : 0 < n) (K A : Fin n → Bool) : slot d n (count K) + slot d n (count A) ≤ d + 1 + slot d n (count fun i => K i && A i) := by
  have a := slot_add (d := d) hn (count fun i => K i && A i) (count fun i => K i && !A i)
  have b := two_fit (d := d) hn (count_disjoint (P := fun i => K i && !A i) (Q := A) (by grind))
  rw [← count_split K A] at a; omega

/-- Inputs are never blank. -/
theorem num_full_none (a : Fin n → Bool) : num (full a) none = 0 := num_zero.2 (by simp [full])

/-- For inputs only the two values matter. -/
theorem fits_full (hn : 0 < n) {a : Fin n → Bool} {a' : Fin (d + 1) → Bool} (h : ∀ v, slot d n (num (full a) (some v)) ≤ num (full a') (some v)) : Fits (full a) (full a')
  | none => by rw [num_full_none, slot_zero hn]; exact Nat.zero_le _
  | some v => h v

/-- If one value gets exactly its share, there is room for the share of the other. -/
theorem fits_of_exact (hn : 0 < n) {a : Fin n → Bool} {a' : Fin (d + 1) → Bool} (v : Bool) (h : num (full a') (some v) = slot d n (num (full a) (some v))) :
    Fits (full a) (full a') := fits_full hn fun w => by
  have l := num_sum (full a); have s := num_sum (full a'); rw [num_full_none] at l s
  have := two_fit (d := d) hn (a := num (full a) (some false)) (b := num (full a) (some true)) (by omega)
  cases v <;> cases w <;> omega

/-! ### Whom to copy
A machine ends with the value it writes, or with its old input if it writes nothing. So if small machine `j` copies large machine `r`, it ends with `(y r).getD (x' j)`. -/

/-- Small machine `j` can end with `v` by copying a member of `B`. -/
def canEnd (x' : Fin (d + 1) → Bool) (y : Fin n → Vote) (v : Bool) (B : Fin n → Bool) (j : Fin (d + 1)) : Bool :=
  decide (∃ r, B r = true ∧ (y r).getD (x' j) = v)

/-- Take the members of `B` that end with `v`. At least their share of small machines can end with `v` by copying a member of `B`. -/
theorem share_canEnd (hn : 0 < n) {x : Fin n → Bool} {x' : Fin (d + 1) → Bool} (fit : Fits (full x) (full x')) (y : Fin n → Vote) (v : Bool) (B : Fin n → Bool) :
    slot d n (count fun r => full (next x y) r == some v && B r) ≤ count (canEnd x' y v B) := by
  by_cases all : ∃ r, B r = true ∧ y r = some v
  · have : ∀ j, canEnd x' y v B j = true := by grind [canEnd]
    rw [count_congr this, count_true]; exact Nat.le_succ_of_le (slot_le hn (count_le _))
  by_cases old : ∃ r, B r = true ∧ y r = none
  · calc slot d n (count fun r => full (next x y) r == some v && B r)
      _ ≤ slot d n (num (full x) (some v)) := slot_mono (count_mono (by grind [full, next, Option.getD_eq_iff]))
      _ ≤ num (full x') (some v) := fit (some v)
      _ ≤ count (canEnd x' y v B) := count_mono (by grind [canEnd, full])
  · rw [count_zero.2 (by grind [full, next, Option.getD_eq_iff]), slot_zero hn]; exact Nat.zero_le _

/-- Old inputs are kept where nothing is written. Any group `A` can get its share, and a chosen member `q` of it is copied. If `A` has a member that writes nothing (or if all write), machine 0 can copy a member of `A`. -/
theorem sample_keep (hd : 0 < d) (hn : 0 < n) {x : Fin n → Bool} {x' : Fin (d + 1) → Bool} (fit : Fits (full x) (full x')) (y : Fin n → Vote)
    (A : Fin n → Bool) (q : Fin n) (hq : A q = true) :
    ∃ m : Fin (d + 1) → Fin n, Fits (full (next x y)) (full (next x' fun j => y (m j))) ∧ slot d n (count A) ≤ count (fun j => A (m j)) ∧ (∃ j, m j = q) ∧
      (((∃ r, A r = true ∧ y r = none) ∨ ∀ r, y r ≠ none) → A (m 0) = true) := by
  have sA := slot_le (d := d) hn (count_le A)
  -- If it fits when all copy `q`, we are done. Otherwise too few end with some `v`.
  by_cases base : ∀ v, slot d n (num (full (next x y)) (some v)) ≤ num (full (next x' fun _ => y q)) (some v)
  · exact ⟨fun _ => q, fits_full hn base, by simp only [hq, count_true]; omega, ⟨0, rfl⟩, fun _ => hq⟩
  obtain ⟨v, few⟩ := Classical.not_forall.1 base
  have sK := slot_le (d := d) hn (num_le (full (next x y)) (some v))
  -- `R`: who can end with `v`. If machine 0 has to copy from `A`, it only counts if it can do it that way. There are enough of them.
  classical
  generalize hc : ((∃ r, A r = true ∧ y r = none) ∨ ∀ r, y r ≠ none) = c
  let R : Fin (d + 1) → Bool := fun j => canEnd x' y v (fun _ => true) j && decide (j = 0 → c → canEnd x' y v A j = true)
  have enough : slot d n (num (full (next x y)) (some v)) ≤ count R := by
    by_cases some_v : ∃ r, y r = some v
    · have : ∀ i : Fin d, R i.succ = true := by grind [canEnd, Fin.succ_ne_zero]
      rw [count_succ, count_congr this, count_true]; omega
    · exact Nat.le_trans (by simpa [num] using share_canEnd hn fit y v fun _ => true) (count_mono (by grind [canEnd, Option.getD_eq_iff]))
  -- `T`: who is to end with `v`. Just enough of `R`, and as few as possible that cannot do it by copying from `A`. All others copy `q`.
  obtain ⟨T, size, old, can, least⟩ := exists_chain (Q := canEnd x' y v A) (by grind [canEnd, full, next]) (by grind [canEnd]) (Nat.le_of_not_le few) enough
  have pick : ∀ j, ∃ r, ((y r).getD (x' j) = v ↔ T j = true) ∧ (T j = false → r = q) ∧ (canEnd x' y v A j = true → A r = true) := by grind [canEnd, full, next]
  obtain ⟨m, hm⟩ := Classical.skolem.1 pick
  refine ⟨m, fits_of_exact hn v ((count_congr (by grind [full, next])).trans size), ?_, ?_, by grind⟩
  · have all := count_not fun j => A (m j)
    have out : count (fun j => !A (m j)) ≤ count fun j => T j && !canEnd x' y v A j := count_mono (by grind)
    have room : slot d n (num (full (next x y)) (some v)) + slot d n (count A) ≤ _ := Nat.le_trans (overlap_fit hn _ A) (Nat.add_le_add_left (share_canEnd hn fit y v A) _)
    omega
  · have : ¬ ∀ j, T j = true := fun h => by rw [count_congr h, count_true] at size; omega
    grind
end Machines
