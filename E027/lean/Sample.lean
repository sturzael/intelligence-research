import Keep
/-! More about choosing which large machine each small machine copies, and which fields exist. Pure counting, no voting. -/
namespace Machines
variable {n d : Nat}

/-- Let `k ≤ d` small machines take `b` and the rest, machine 0 among them, take `a`. This counts how many then have a property `P`. -/
theorem exists_split {α : Type} (a b : α) {k : Nat} (h : k ≤ d) :
    ∃ m : Fin (d + 1) → α, m 0 = a ∧ ∀ P : α → Bool, count (fun j => P (m j)) = (if P a then d + 1 - k else 0) + if P b then k else 0 := by
  obtain ⟨Q, h0, c⟩ := exists_sub (fun j : Fin (d + 1) => decide (j ≠ 0)) k (by simpa [count_succ, Fin.succ_ne_zero, count_true])
  have c' := count_not Q
  refine ⟨fun j => if Q j then b else a, if_neg fun h => by simpa using h0 0 h, fun P => ?_⟩
  rw [count_congr fun j => apply_ite P (Q j = true) b a]
  cases P a <;> cases P b <;> simp [count_true, count_zero] <;> omega

/-- The share of `!w` leaves room for the share of any group without `!w`. -/
theorem share_fit (hn : 0 < n) {y : Fin n → Vote} {w : Bool} {A : Fin n → Bool} (h : ∀ q, A q = true → y q ≠ some (!w)) :
    slot d n (count A) + slot d n (num y (some (!w))) ≤ d + 1 :=
  two_fit hn (count_disjoint fun q hq => by simpa using h q hq)

/-- Only votes that occur need a share. -/
theorem fits_of (hn : 0 < n) {x : Fin n → Vote} {x' : Fin (d + 1) → Vote} (h : ∀ q, slot d n (num x (x q)) ≤ num x' (x q)) : Fits x x' := fun u => by
  by_cases e : ∃ q, x q = u
  · obtain ⟨q, rfl⟩ := e; exact h q
  · rw [num_zero.2 fun q hq => e ⟨q, hq⟩, slot_zero hn]; exact Nat.zero_le _

/-- Two classes `C q = some false` and `C q = some true` (and machines in neither). Only machines in the classes are copied, each class gets its share, and so does any group `A` with a member `q` in a class. -/
theorem sample_two (hd : 0 < d) (hn : 0 < n) (C : Fin n → Vote) (A : Fin n → Bool) (q : Fin n) (hq : A q = true) (hc : C q ≠ none) :
    ∃ m : Fin (d + 1) → Fin n, (∀ j, C (m j) ≠ none) ∧ (∀ v, slot d n (num C (some v)) ≤ num (fun j => C (m j)) (some v)) ∧
      slot d n (count A) ≤ count (fun j => A (m j)) ∧ m 0 = q := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hc
  -- `r` is the machine to copy for the other class, from `A` if possible.
  obtain ⟨r, hr, hA⟩ : ∃ r, (slot d n (num C (some (!v))) = 0 ∨ C r = some (!v)) ∧ (A r = true ∨ ∀ p, A p = true → C p ≠ some (!v)) := by
    by_cases both : ∃ r, A r = true ∧ C r = some (!v)
    · obtain ⟨r, a, c⟩ := both; exact ⟨r, .inr c, .inl a⟩
    rcases Nat.eq_zero_or_pos (slot d n (num C (some (!v)))) with zero | pos
    · exact ⟨q, .inl zero, .inl hq⟩
    · obtain ⟨r, c⟩ := num_pos.1 ((slot_pos hn hd).1 pos); exact ⟨r, .inr c, .inr fun p a c => both ⟨p, a, c⟩⟩
  obtain ⟨m, m0, c⟩ := exists_split q r (slot_le (d := d) hn (num_le C (some (!v))))
  have numC : ∀ u, num (fun j => C (m j)) u = _ := fun u => c (C · == u)
  refine ⟨m, num_zero.1 ?_, (Bool.forall_bool' v).2 ⟨?_, ?_⟩, ?_, m0⟩
  · rw [numC]; rcases hr with h | h <;> simp [hv, h]
  · have : slot d n (num C (some v)) + slot d n (num C (some (!v))) ≤ d + 1 := share_fit hn (by simp +contextual)
    rw [numC, if_pos (by simp [hv])]; omega
  · rw [numC]; rcases hr with h | h <;> simp [hv, h]
  · rw [c A, if_pos hq]; rcases hA with h | h
    · have := slot_le (d := d) hn (count_le A); rw [if_pos h]; omega
    · have := share_fit (d := d) hn h; omega

/-- A field with at most one value can be matched exactly by copying, while any group `A` gets its share and machine 0 copies a chosen member `q` of it. -/
theorem sample_single (hd : 0 < d) (hn : 0 < n) {y : Fin n → Vote} (s : Single y) (A : Fin n → Bool) (q : Fin n) (hq : A q = true) :
    ∃ m : Fin (d + 1) → Fin n, Exact y (fun j => y (m j)) ∧ slot d n (count A) ≤ count (fun j => A (m j)) ∧ m 0 = q := by
  obtain ⟨m, -, share, a, m0⟩ := sample_two hd hn (fun p => some (y p == none)) A q hq (by simp)
  refine ⟨m, ⟨.inr s, fits_of hn fun p => ?_⟩, a, m0⟩
  obtain ⟨v, hv⟩ := s
  have same : ∀ r, (some (y r == none) == some (y p == none)) = (y r == y p) := fun r => by
    have hr := hv r; have hp := hv p; revert hr hp
    rcases y r with _ | _ | _ <;> rcases y p with _ | _ | _ <;> cases v <;> decide
  simpa only [num, same] using share (y p == none)

/-- There is a rich input field with `w` at machine 0, in which `w` is so frequent that it covers the share of any group without `!w`. -/
theorem exists_rich_full (hd : 0 < d) (hn : 0 < n) (y : Fin n → Vote) (w : Bool) : ∃ x' : Fin (d + 1) → Bool, Rich y (full x') ∧ x' 0 = w ∧
    ∀ A : Fin n → Bool, (∀ q, A q = true → y q ≠ some (!w)) → slot d n (count A) ≤ num (full x') (some w) := by
  have le := slot_le (d := d) hn (num_le y (some (!w)))
  obtain ⟨k, hk⟩ : ∃ k, k = max 1 (slot d n (num y (some (!w)))) := ⟨_, rfl⟩
  obtain ⟨x', x0, c⟩ := exists_split w (!w) (show k ≤ d by omega)
  have yes : num (full x') (some w) = d + 1 - k := by simpa using c (some · == some w)
  have no : num (full x') (some (!w)) = k := by simpa using c (some · == some (!w))
  have cover : ∀ A : Fin n → Bool, (∀ q, A q = true → y q ≠ some (!w)) → slot d n (count A) ≤ num (full x') (some w) := fun A h => by
    have := share_fit (d := d) hn h; have := slot_le (d := d) hn (count_le A); omega
  have mixed : Mixed (full x') := (Bool.forall_bool' w).2 ⟨⟨0, congrArg some x0⟩, num_pos.1 (by omega)⟩
  have share : ∀ v, slot d n (num y (some v)) ≤ num (full x') (some v) := (Bool.forall_bool' w).2 ⟨cover (y · == some w) (by simp +contextual), by omega⟩
  exact ⟨x', ⟨fun _ => nofun, mixed, share⟩, x0, cover⟩

/-- Inputs can be matched with both values present and any value at machine 0. -/
theorem exists_fit (hd : 0 < d) (hn : 0 < n) (x : Fin n → Bool) (u : Bool) : ∃ x' : Fin (d + 1) → Bool, Fits (full x) (full x') ∧ Mixed (full x') ∧ x' 0 = u := by
  obtain ⟨x', ⟨-, mixed, share⟩, x0, -⟩ := exists_rich_full hd hn (full x) u
  exact ⟨x', fits_of hn fun q => share (x q), mixed, x0⟩

/-- A rich match exists. If nobody in `A` holds `!w`, then `w` can be so frequent that it covers the share of `A`. -/
theorem exists_rich (hd : 0 < d) (hn : 0 < n) (y : Fin n → Vote) (w : Bool) (A : Fin n → Bool) (h : ∀ q, A q = true → y q ≠ some (!w)) :
    ∃ y' : Fin (d + 1) → Vote, Rich y y' ∧ slot d n (count A) ≤ num y' (some w) ∧ y' 0 = some w := by
  obtain ⟨x', rich, x0, cover⟩ := exists_rich_full hd hn y w
  exact ⟨full x', rich, cover A h, congrArg some x0⟩

/-- From what can be reached, a good start for the next round can be chosen. -/
theorem Reach.start (hd : 0 < d) (hn : 0 < n) {R : (Fin (d + 1) → Vote) → Prop} {y : Fin n → Vote} (h : Reach R y) : ∃ y', R y' ∧ Start y y' := by
  rcases h with h | ⟨s, h⟩
  · obtain ⟨x', rich, -⟩ := exists_rich_full hd hn y false
    exact ⟨_, h _ rich.1, .inl rich⟩
  · obtain ⟨m, ex, -⟩ := sample_single hd hn s (fun _ => true) ⟨0, hn⟩ rfl
    exact ⟨_, h _ fun j => ⟨m j, rfl⟩, .inr ex⟩

/-- From what can be reached as new inputs, the next inputs can be matched. -/
theorem Reach.keep (hd : 0 < d) (hn : 0 < n) {x : Fin n → Bool} {x' : Fin (d + 1) → Bool} (fit : Fits (full x) (full x')) {R : (Fin (d + 1) → Vote) → Prop} {i : Fin n → Vote}
    (h : Reach R i) : ∃ i', R i' ∧ Fits (full (next x i)) (full (next x' i')) := by
  rcases h with h | ⟨-, h⟩
  · obtain ⟨new, fits, -⟩ := exists_fit hd hn (next x i) false
    exact ⟨full new, h _ fun _ => nofun, fits⟩
  · obtain ⟨m, fits, -⟩ := sample_keep hd hn fit i (fun _ => true) ⟨0, hn⟩ rfl
    exact ⟨_, h _ fun j => ⟨m j, rfl⟩, fits⟩
end Machines
