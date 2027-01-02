import Lower
import Upper
/-! # The diameter -/
namespace Cyc

/-- **Main theorem.**  For `n ≥ 6`, every permutation of `n` cards can be sorted by at most `⌊n(n-1)/6⌋ + 1`
rotations of four consecutive cards, and some permutation cannot be sorted by `⌊n(n-1)/6⌋` of them. -/
theorem diameter (n : Nat) (h : 6 ≤ n) :
    (∀ l, IsPerm n l → Sortable n (n * (n - 1) / 6 + 1) l) ∧
    (∃ l, IsPerm n l ∧ ¬ Sortable n (n * (n - 1) / 6) l) :=
  ⟨upper n h, lower n (by omega)⟩

/-! ## Moves as an executable list of neighbours (used in `Sanity.lean`) -/

def nbrs : List Nat → List (List Nat)
  | a :: b :: c :: d :: v =>
    (b :: c :: d :: a :: v) :: (d :: a :: b :: c :: v) :: (nbrs (b :: c :: d :: v)).map (a :: ·)
  | _ => []

theorem mem_nbrs (l l' : List Nat) : l' ∈ nbrs l ↔ Move l l' := by
  constructor
  · fun_induction nbrs l generalizing l' with
    | case1 a b c d v ih =>
      intro h
      simp only [List.mem_cons, List.mem_map] at h
      rcases h with rfl | rfl | ⟨t, ht, rfl⟩
      · exact Move.left [] v a b c d
      · exact Move.right [] v a b c d
      · simpa using (ih t ht).append [a] []
    | case2 => intro h; cases h
  · intro h
    have big : ∀ (u v : List Nat) (a b c d x : Nat), ∃ b' c' d' v', u ++ a :: b :: c :: d :: v = b' :: c' :: d' :: v' := by
      intro u v a b c d _
      match u with
      | [] => exact ⟨_, _, _, _, rfl⟩
      | [_] => exact ⟨_, _, _, _, rfl⟩
      | [_, _] => exact ⟨_, _, _, _, rfl⟩
      | _ :: _ :: _ :: _ => exact ⟨_, _, _, _, rfl⟩
    cases h with
    | left u v a b c d =>
      induction u with
      | nil => simp [nbrs]
      | cons x u ih =>
        obtain ⟨b', c', d', v', e⟩ := big u v a b c d 0
        simp only [List.cons_append]
        rw [e] at ih ⊢
        simp [nbrs, ih]
    | right u v a b c d =>
      induction u with
      | nil => simp [nbrs]
      | cons x u ih =>
        obtain ⟨b', c', d', v', e⟩ := big u v a b c d 0
        simp only [List.cons_append]
        rw [e] at ih ⊢
        simp [nbrs, ih]

end Cyc
