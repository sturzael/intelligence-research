import Cayley
/-! # From any arrangement to any other one -/
namespace Cyc

theorem getElem_idxOf' (x : Nat) : ∀ (l : List Nat), x ∈ l → l[l.idxOf x]? = some x
  | [], h => by cases h
  | y :: l, h => by
    rw [List.idxOf_cons]
    by_cases e : y = x
    · subst e; simp
    · have h' : x ∈ l := by simpa [Ne.symm e] using h
      simpa [beq_false_of_ne e] using getElem_idxOf' x l h'

/-- `⌊n(n-1)/6⌋ + 1` moves lead from any arrangement of `n` distinct cards to any other one. -/
theorem upper_pairs (n : Nat) (h : 6 ≤ n) (l l' : List Nat) (hl : l.Perm l') (hn : l'.Nodup) (hlen : l'.length = n) :
    Within (n * (n - 1) / 6 + 1) l l' := by
  let g := fun x => l'.idxOf x
  let f := fun i => l'.getD i 0
  have gf : ∀ x ∈ l', f (g x) = x := by
    intro x hx
    simp [f, g, List.getD_eq_getElem?_getD, getElem_idxOf' x l' hx]
  have e1 : l'.map g = List.range n := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      have hi : i < l'.length := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, g]
      have h3 := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
      have h4 := (List.getElem?_eq_some_iff.1 (getElem_idxOf' _ l' (List.getElem_mem hi))).2
      have nd := List.pairwise_iff_getElem.1 hn
      rcases Nat.lt_trichotomy (l'.idxOf l'[i]) i with hlt | heq | hlt
      · exact absurd h4 (nd _ _ h3 hi hlt)
      · exact heq
      · exact absurd h4.symm (nd _ _ hi h3 hlt)
  have back : ∀ m : List Nat, (∀ x ∈ m, x ∈ l') → (m.map g).map f = m := by
    intro m hm
    rw [List.map_map]
    conv => rhs; rw [← List.map_id m]
    exact List.map_congr_left (fun x hx => gf x (hm x hx))
  have := (upper n h (l.map g) (by unfold IsPerm; rw [← e1]; exact hl.map g)).map f
  rwa [← e1, back _ (fun x hx => hl.mem_iff.1 hx), back _ (fun _ h => h)] at this

/-- The exact length of a sorting sequence has the parity of the inversion number. -/
theorem parity (n k : Nat) (l : List Nat) (hl : IsPerm n l) (h : Reach k l (List.range n)) :
    k % 2 = inv l % 2 := by
  have := reach_inv h (hl.nodup_iff.2 List.nodup_range)
  rw [inv_range] at this; omega

end Cyc
