import Base
/-!
More facts about `count P`, the number of the `n` machines that satisfy `P`, and about `heard`, which is such a count.
Lean 4.24.0, no Mathlib.
-/
namespace Machines
variable {d n k : Nat} {P Q : Fin n → Bool}

/-- All but the first `k` machines are `n - k` machines. -/
theorem count_from (n k : Nat) : count (fun p : Fin n => decide (k ≤ p.val)) = n - k := by
  induction n generalizing k with
  | zero => simp [count]
  | succ n ih => cases k with
    | zero => simp [count]
    | succ k => simpa [count, List.finRange_succ, List.countP_cons, Function.comp_def] using ih k

/-- If more than `k/d` of all machines have `P`, then any group `Q` outside `P` is smaller than `(d-k)/d` of all. -/
theorem count_rest (h : k * n < d * count P) (hQ : ∀ p, Q p = true → P p = false) : d * count Q + k * n < d * n := by
  have h1 : count Q ≤ count fun p => !P p := count_mono fun p hp => by simp [hQ p hp]
  have h2 := count_not P
  have h3 := Nat.mul_le_mul_left d (show count P + count Q ≤ n by omega)
  rw [Nat.mul_add] at h3; omega

/-- If more than `(d-1)/d` of all machines have `P`, then any group `Q` outside `P` is smaller than `1/d` of all. -/
theorem few_left (h : (d - 1) * n < d * count P) (hQ : ∀ p, Q p = true → P p = false) : d * count Q < n := by
  have := count_rest h hQ
  rw [Nat.sub_one_mul] at this; omega

/-- With at most `d` machines, more than `(d-1)/d` of them means all of them. -/
theorem all_of_most (hn : n ≤ d) (h : (d - 1) * n < d * count P) (p : Fin n) : P p = true := by
  apply Classical.byContradiction; intro hp
  have h1 := few_left h (Q := fun q => !P q) (by simp)
  have h2 : 0 < count fun q => !P q := count_pos.mpr ⟨p, by simpa using hp⟩
  have := Nat.le_mul_of_pos_right d h2; omega

/-- A group larger than some share of all machines is not empty. -/
theorem exists_of_share (h : k * n < d * count P) : ∃ p, P p = true :=
  count_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h))

/-- If at most one machine has `P`, then any two machines with `P` are the same. -/
theorem same_of_count_le_one (h : count P ≤ 1) {p q : Fin n} (hp : P p = true) (hq : P q = true) : p = q := by
  apply Classical.byContradiction; intro hne
  have h1 := count_split P (· == p)
  have h2 : 0 < count fun r => P r && r == p := count_pos.mpr ⟨p, by simp [hp]⟩
  have h3 : 0 < count fun r => P r && !(r == p) := count_pos.mpr ⟨q, by simp [hq, Ne.symm hne]⟩
  omega

/-- If at most one machine holds a value, then only one value is held. -/
theorem one_value {x : Fin n → Vote} (h : count (fun q => x q != none) ≤ 1) : ∃ v, ∀ q u, x q = some u → u = v := by
  by_cases some_held : ∃ q v, x q = some v
  · obtain ⟨q, v, e⟩ := some_held
    refine ⟨v, fun r u e' => ?_⟩
    rw [same_of_count_le_one h (p := r) (q := q) (by simp [e']) (by simp [e]), e] at e'
    exact (Option.some.inj e').symm
  · exact ⟨false, fun q u e => absurd ⟨q, u, e⟩ some_held⟩

/-- `v` was heard at least once exactly when some heard machine sent it. -/
theorem heard_pos {x : Fin n → Vote} {S : Fin n → Bool} {v : Bool} : 0 < heard x S v ↔ ∃ q, S q = true ∧ x q = some v := by
  simp [heard, count_pos]

/-- If no machine sends a blank, every heard machine counts as a false or a true. -/
theorem heard_add (a S : Fin n → Bool) : heard (fun q => some (a q)) S false + heard (fun q => some (a q)) S true = count S := by
  rw [count_split S a, Nat.add_comm]; simp [heard]

end Machines
