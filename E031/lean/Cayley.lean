import Main
/-!
# The same theorem for the Cayley graph, with permutations as functions `Fin n → Fin n`

This file ties the list model to the group: words in the 4-cycles `(i i+1 i+2 i+3)` and their inverses.
-/
namespace Cyc

/-- A generator: the window start `i` (no wrap-around) and a flag for the inverse. -/
structure Gen (n : Nat) where
  i : Nat
  ok : i + 3 < n
  inverse : Bool

/-- The 4-cycle `i → i+1 → i+2 → i+3 → i`, or its inverse. -/
def Gen.val {n : Nat} (g : Gen n) (x : Nat) : Nat :=
  if g.inverse then (if x = g.i then g.i + 3 else if g.i < x ∧ x ≤ g.i + 3 then x - 1 else x)
  else (if x = g.i + 3 then g.i else if g.i ≤ x ∧ x < g.i + 3 then x + 1 else x)

def Gen.act {n : Nat} (g : Gen n) (x : Fin n) : Fin n :=
  ⟨g.val x.1, by have := g.ok; have := x.2; unfold Gen.val; (repeat' split) <;> omega⟩

/-- The product `g₁ ∘ g₂ ∘ ... ∘ gₖ`. -/
def prod {n : Nat} : List (Gen n) → Fin n → Fin n
  | [] => id
  | g :: gs => g.act ∘ prod gs

/-- The arrangement that belongs to a function. -/
def arr {n : Nat} (f : Fin n → Fin n) : List Nat := List.ofFn (fun x => (f x).1)

theorem arr_id (n : Nat) : arr (id : Fin n → Fin n) = List.range n := by
  apply List.ext_getElem
  · simp [arr]
  · intro i h1 h2; simp [arr]

theorem arr_inj {n : Nat} {f f' : Fin n → Fin n} (h : arr f = arr f') : f = f' := by
  funext x
  have h1 : (arr f)[x.1]? = (arr f')[x.1]? := by rw [h]
  simpa [arr, Fin.ext_iff] using h1

/-- Entry `x` of a list after one move. -/
theorem move_getElem (u v : List Nat) (a b c d x : Nat) :
    (u ++ b :: c :: d :: a :: v)[x]? = (u ++ a :: b :: c :: d :: v)[
      if x = u.length + 3 then u.length else if u.length ≤ x ∧ x < u.length + 3 then x + 1 else x]? ∧
    (u ++ d :: a :: b :: c :: v)[x]? = (u ++ a :: b :: c :: d :: v)[
      if x = u.length then u.length + 3 else if u.length < x ∧ x ≤ u.length + 3 then x - 1 else x]? := by
  by_cases h : x < u.length
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp [List.getElem?_append_left h]
  · obtain ⟨y, rfl⟩ : ∃ y, x = u.length + y := ⟨x - u.length, by omega⟩
    match y with
    | 0 | 1 | 2 | 3 => simp [Nat.add_assoc]
    | y + 4 =>
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp [List.getElem?_append_right]

theorem move_arr {n : Nat} (f : Fin n → Fin n) (l' : List Nat) :
    Move (arr f) l' ↔ ∃ g : Gen n, l' = arr (f ∘ g.act) := by
  have val : ∀ (h : Fin n → Fin n) (x : Nat) (hx : x < n), (arr h)[x]? = some (h ⟨x, hx⟩).1 := by
    intro h x hx; simp [arr, hx]
  constructor
  · intro h
    generalize hl : arr f = l at h
    have hlen : l.length = n := by rw [← hl]; simp [arr]
    cases h with
    | left u v a b c d =>
      have hn : u.length + 3 < n := by simp at hlen; omega
      refine ⟨⟨u.length, hn, false⟩, List.ext_getElem? ?_⟩
      intro x
      by_cases hx : x < n
      · rw [(move_getElem u v a b c d x).1, ← hl, val _ x hx]
        exact val f _ (Gen.act ⟨u.length, hn, false⟩ ⟨x, hx⟩).2
      · rw [List.getElem?_eq_none (by simp at hlen ⊢; omega), List.getElem?_eq_none (by simp [arr]; omega)]
    | right u v a b c d =>
      have hn : u.length + 3 < n := by simp at hlen; omega
      refine ⟨⟨u.length, hn, true⟩, List.ext_getElem? ?_⟩
      intro x
      by_cases hx : x < n
      · rw [(move_getElem u v a b c d x).2, ← hl, val _ x hx]
        exact val f _ (Gen.act ⟨u.length, hn, true⟩ ⟨x, hx⟩).2
      · rw [List.getElem?_eq_none (by simp at hlen ⊢; omega), List.getElem?_eq_none (by simp [arr]; omega)]
  · rintro ⟨⟨i, hi, r⟩, rfl⟩
    have hlen : (arr f).length = n := by simp [arr]
    obtain ⟨u, a, b, c, d, v, e, hu⟩ : ∃ u a b c d v, arr f = u ++ a :: b :: c :: d :: v ∧ u.length = i := by
      match hd : (arr f).drop i with
      | a :: b :: c :: d :: v =>
        exact ⟨(arr f).take i, a, b, c, d, v, by rw [← hd, List.take_append_drop], by simp [hlen]; omega⟩
      | [] | [_] | [_, _] | [_, _, _] =>
        have := congrArg List.length hd
        simp [hlen] at this; omega
    subst hu
    cases r with
    | false =>
      have : arr (f ∘ Gen.act ⟨u.length, hi, false⟩) = u ++ b :: c :: d :: a :: v := by
        apply List.ext_getElem?
        intro x
        by_cases hx : x < n
        · rw [(move_getElem u v a b c d x).1, ← e, val _ x hx]
          exact (val f _ (Gen.act ⟨u.length, hi, false⟩ ⟨x, hx⟩).2).symm
        · rw [List.getElem?_eq_none (by simp [arr]; omega),
            List.getElem?_eq_none (by rw [e] at hlen; simp at hlen ⊢; omega)]
      rw [this, e]; exact Move.left u v a b c d
    | true =>
      have : arr (f ∘ Gen.act ⟨u.length, hi, true⟩) = u ++ d :: a :: b :: c :: v := by
        apply List.ext_getElem?
        intro x
        by_cases hx : x < n
        · rw [(move_getElem u v a b c d x).2, ← e, val _ x hx]
          exact (val f _ (Gen.act ⟨u.length, hi, true⟩ ⟨x, hx⟩).2).symm
        · rw [List.getElem?_eq_none (by simp [arr]; omega),
            List.getElem?_eq_none (by rw [e] at hlen; simp at hlen ⊢; omega)]
      rw [this, e]; exact Move.right u v a b c d

theorem reach_arr {n k : Nat} (f : Fin n → Fin n) (l' : List Nat) :
    Reach k (arr f) l' ↔ ∃ gs : List (Gen n), gs.length = k ∧ l' = arr (f ∘ prod gs) := by
  induction k generalizing f with
  | zero =>
    constructor
    · intro h; cases h; exact ⟨[], rfl, rfl⟩
    · rintro ⟨gs, hgs, rfl⟩
      rw [List.length_eq_zero_iff.1 hgs]; exact Reach.refl _
  | succ k ih =>
    constructor
    · intro h
      cases h with
      | step m r =>
        obtain ⟨g, rfl⟩ := (move_arr f _).1 m
        obtain ⟨gs, h1, h2⟩ := (ih _).1 r
        exact ⟨g :: gs, by simp [h1], h2⟩
    · rintro ⟨gs, hgs, rfl⟩
      cases gs with
      | nil => cases hgs
      | cons g gs =>
        exact Reach.step ((move_arr f _).2 ⟨g, rfl⟩) ((ih _).2 ⟨gs, by simpa using hgs, rfl⟩)

theorem Reach.symm {k : Nat} {l l' : List Nat} (h : Reach k l l') : Reach k l' l := by
  induction h with
  | refl l => exact Reach.refl _
  | step m _ ih => exact ih.trans (Reach.step m.symm (Reach.refl _))

/-- `f` is a product of at most `k` generators. -/
def IsWord {n : Nat} (k : Nat) (f : Fin n → Fin n) : Prop :=
  ∃ gs : List (Gen n), gs.length ≤ k ∧ f = prod gs

theorem isWord_iff {n k : Nat} (f : Fin n → Fin n) : IsWord k f ↔ Sortable n k (arr f) := by
  constructor
  · rintro ⟨gs, h, rfl⟩
    exact ⟨_, h, ((reach_arr id _).2 ⟨gs, rfl, rfl⟩ |> fun r => by rw [arr_id] at r; exact r.symm)⟩
  · rintro ⟨j, hj, r⟩
    have r := r.symm
    rw [← arr_id] at r
    obtain ⟨gs, h1, h2⟩ := (reach_arr id _).1 r
    exact ⟨gs, by omega, arr_inj h2⟩

theorem perm_of_subset : ∀ (l r : List Nat), l.Nodup → l ⊆ r → r.length ≤ l.length → l.Perm r
  | [], r, _, _, h => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]
  | x :: t, r, hn, hs, h => by
    have hx : x ∈ r := hs (by simp)
    rw [List.nodup_cons] at hn
    have hl := List.length_erase_of_mem hx
    have hpos := List.length_pos_of_mem hx
    have ih := perm_of_subset t (r.erase x) hn.2
      (fun y hy => (List.mem_erase_of_ne (by rintro rfl; exact hn.1 hy)).2 (hs (by simp [hy])))
      (by simp only [List.length_cons] at h; omega)
    exact (List.Perm.cons x ih).trans (List.perm_cons_erase hx).symm

theorem arr_perm_iff {n : Nat} (f : Fin n → Fin n) : IsPerm n (arr f) ↔ ∀ x y, f x = f y → x = y := by
  have nd : (arr f).Nodup ↔ ∀ x y, f x = f y → x = y := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    have hl : (arr f).length = n := by simp [arr]
    have val : ∀ i (hi : i < n), (arr f)[i]'(by omega) = (f ⟨i, hi⟩).1 := by intro i hi; simp [arr]
    constructor
    · intro h x y hxy
      rcases Nat.lt_trichotomy x.1 y.1 with hlt | heq | hlt
      · exact absurd (by rw [val _ x.2, val _ y.2, hxy]) (h x.1 y.1 (by omega) (by omega) hlt)
      · exact Fin.ext heq
      · exact absurd (by rw [val _ x.2, val _ y.2, hxy]) (h y.1 x.1 (by omega) (by omega) hlt)
    · intro h i j hi hj hij e
      rw [val _ (by omega), val _ (by omega)] at e
      have := h ⟨i, by omega⟩ ⟨j, by omega⟩ (Fin.ext e)
      simp only [Fin.mk.injEq] at this; omega
  rw [← nd]
  constructor
  · intro h; exact h.nodup_iff.2 List.nodup_range
  · intro h
    have sub : arr f ⊆ List.range n := by
      intro x hx
      simp only [arr, List.mem_ofFn] at hx
      obtain ⟨y, rfl⟩ := hx
      exact List.mem_range.2 (f y).2
    exact perm_of_subset _ _ h sub (by simp [arr])

/-- **Main theorem, group form.**  For `n ≥ 6`, every permutation of `Fin n` is a product of at most
`⌊n(n-1)/6⌋ + 1` of the 4-cycles `(i i+1 i+2 i+3)` and their inverses, and some permutation is not a product of
at most `⌊n(n-1)/6⌋` of them. -/
theorem diameter_cayley (n : Nat) (h : 6 ≤ n) :
    (∀ f : Fin n → Fin n, (∀ x y, f x = f y → x = y) → IsWord (n * (n - 1) / 6 + 1) f) ∧
    (∃ f : Fin n → Fin n, (∀ x y, f x = f y → x = y) ∧ ¬ IsWord (n * (n - 1) / 6) f) := by
  refine ⟨fun f hf => (isWord_iff f).2 (upper n h _ ((arr_perm_iff f).2 hf)), ?_⟩
  obtain ⟨l, hl, hs⟩ := lower n (by omega)
  have hlen : l.length = n := by simpa using hl.length_eq
  have hlt : ∀ x : Fin n, l[x.1]'(by omega) < n := fun x =>
    List.mem_range.1 (hl.mem_iff.1 (List.getElem_mem _))
  have e : arr (fun x : Fin n => ⟨l[x.1]'(by omega), hlt x⟩) = l := by
    apply List.ext_getElem
    · simp [arr, hlen]
    · intro i h1 h2; simp [arr]
  refine ⟨_, (arr_perm_iff _).1 (by rw [e]; exact hl), ?_⟩
  rw [isWord_iff, e]; exact hs

end Cyc
