import Main
/-!
# The same theorem for the Cayley graph, with permutations as functions `Fin n → Fin n`

Words in the cycles `(i i+1 ... i+m)`, `m = k-1`, without wrap-around, and their inverses.
-/
namespace Win

/-- A generator: the window start `i` (no wrap-around) and a flag for the inverse. -/
structure Gen (m n : Nat) where
  i : Nat
  ok : i + m < n
  inverse : Bool

/-- The cycle `i → i+1 → ... → i+m → i`, or its inverse. -/
def Gen.val {m n : Nat} (g : Gen m n) (x : Nat) : Nat :=
  if g.inverse then (if x = g.i then g.i + m else if g.i < x ∧ x ≤ g.i + m then x - 1 else x)
  else (if x = g.i + m then g.i else if g.i ≤ x ∧ x < g.i + m then x + 1 else x)

def Gen.act {m n : Nat} (g : Gen m n) (x : Fin n) : Fin n :=
  ⟨g.val x.1, by have := g.ok; have := x.2; unfold Gen.val; (repeat' split) <;> omega⟩

/-- The product `g₁ ∘ g₂ ∘ ... ∘ gₖ`. -/
def prod {m n : Nat} : List (Gen m n) → Fin n → Fin n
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
theorem move_getElem {m : Nat} (u v w : List Nat) (a x : Nat) (hw : w.length = m) :
    (u ++ (w ++ [a]) ++ v)[x]? = (u ++ (a :: w) ++ v)[
      if x = u.length + m then u.length else if u.length ≤ x ∧ x < u.length + m then x + 1 else x]? ∧
    (u ++ (a :: w) ++ v)[x]? = (u ++ (w ++ [a]) ++ v)[
      if x = u.length then u.length + m else if u.length < x ∧ x ≤ u.length + m then x - 1 else x]? := by
  have left : ∀ x, (u ++ (w ++ [a]) ++ v)[x]? = (u ++ (a :: w) ++ v)[
      if x = u.length + m then u.length else if u.length ≤ x ∧ x < u.length + m then x + 1 else x]? := by
    intro x
    rw [show u ++ (w ++ [a]) ++ v = u ++ (w ++ a :: v) by simp, show u ++ (a :: w) ++ v = u ++ a :: (w ++ v) by simp]
    by_cases h : x < u.length
    · rw [if_neg (by omega), if_neg (by omega), List.getElem?_append_left h, List.getElem?_append_left h]
    · obtain ⟨y, rfl⟩ : ∃ y, x = u.length + y := ⟨x - u.length, by omega⟩
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      by_cases h1 : y < m
      · rw [if_neg (by omega), if_pos (by omega), List.getElem?_append_left (show y < w.length by omega),
          List.getElem?_append_right (show u.length ≤ u.length + y + 1 by omega),
          show u.length + y + 1 - u.length = y + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_append_left (by omega)]
      · rw [List.getElem?_append_right (by omega)]
        by_cases h2 : y = m
        · rw [if_pos (by omega), List.getElem?_append_right (by omega), show y - w.length = 0 by omega]
          simp
        · obtain ⟨z, rfl⟩ : ∃ z, y = m + 1 + z := ⟨y - (m + 1), by omega⟩
          rw [if_neg (by omega), if_neg (by omega), List.getElem?_append_right (by omega),
            show m + 1 + z - w.length = z + 1 by omega, show u.length + (m + 1 + z) - u.length = (m + z) + 1 by omega,
            List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_append_right (by omega),
            show m + z - w.length = z by omega]
  refine ⟨left x, ?_⟩
  rw [left]
  congr 1
  by_cases h1 : x = u.length
  · rw [if_pos h1, if_pos rfl]; exact h1
  · rw [if_neg h1]
    by_cases h2 : u.length < x ∧ x ≤ u.length + m
    · rw [if_pos h2, if_neg (by omega), if_pos (by omega)]; omega
    · rw [if_neg h2, if_neg (by omega), if_neg (by omega)]

theorem move_arr {m n : Nat} (f : Fin n → Fin n) (l' : List Nat) :
    Move m (arr f) l' ↔ ∃ g : Gen m n, l' = arr (f ∘ g.act) := by
  have val : ∀ (h : Fin n → Fin n) (x : Nat) (hx : x < n), (arr h)[x]? = some (h ⟨x, hx⟩).1 := by
    intro h x hx; simp [arr, hx]
  have alen : ∀ h : Fin n → Fin n, (arr h).length = n := by intro h; simp [arr]
  constructor
  · intro h
    generalize hl : arr f = l at h
    have hlen : l.length = n := by rw [← hl]; exact alen f
    have hlen' := h.perm.length_eq
    cases h with
    | left u v w a hw =>
      have hn : u.length + m < n := by simp at hlen; omega
      refine ⟨⟨u.length, hn, false⟩, List.ext_getElem? ?_⟩
      intro x
      by_cases hx : x < n
      · rw [(move_getElem u v w a x hw).1, ← hl, val _ x hx]
        exact val f _ (Gen.act ⟨u.length, hn, false⟩ ⟨x, hx⟩).2
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [alen]; omega)]
    | right u v w a hw =>
      have hn : u.length + m < n := by simp at hlen; omega
      refine ⟨⟨u.length, hn, true⟩, List.ext_getElem? ?_⟩
      intro x
      by_cases hx : x < n
      · rw [(move_getElem u v w a x hw).2, ← hl, val _ x hx]
        exact val f _ (Gen.act ⟨u.length, hn, true⟩ ⟨x, hx⟩).2
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [alen]; omega)]
  · rintro ⟨⟨i, hi, r⟩, rfl⟩
    have hlen := alen f
    obtain ⟨u, r1, e, hu⟩ := split_at (arr f) i (by omega)
    have h1 := congrArg List.length e
    rw [List.length_append] at h1
    obtain ⟨wa, v, rfl, hwa⟩ := split_at r1 (m + 1) (by omega)
    subst hu
    cases r with
    | false =>
      obtain ⟨a, w, rfl⟩ := split_cons wa (by omega)
      have hw : w.length = m := by simpa using hwa
      rw [← List.append_assoc] at e
      have mv := Move.left u v w a hw
      have : arr (f ∘ Gen.act ⟨u.length, hi, false⟩) = u ++ (w ++ [a]) ++ v := by
        apply List.ext_getElem?
        intro x
        by_cases hx : x < n
        · rw [(move_getElem u v w a x hw).1, ← e, val _ x hx]
          exact (val f _ (Gen.act ⟨u.length, hi, false⟩ ⟨x, hx⟩).2).symm
        · rw [List.getElem?_eq_none (by rw [alen]; omega),
            List.getElem?_eq_none (by rw [← mv.perm.length_eq, ← e, alen]; omega)]
      rw [this, e]; exact mv
    | true =>
      obtain ⟨w, t, rfl, ht⟩ := split_at wa m (by omega)
      have : ∃ a, t = [a] := by
        rw [List.length_append] at hwa
        match t, (show t.length = 1 by omega) with
        | [a], _ => exact ⟨a, rfl⟩
      obtain ⟨a, rfl⟩ := this
      rw [← List.append_assoc] at e
      have mv := Move.right u v w a ht
      have : arr (f ∘ Gen.act ⟨u.length, hi, true⟩) = u ++ (a :: w) ++ v := by
        apply List.ext_getElem?
        intro x
        by_cases hx : x < n
        · rw [(move_getElem u v w a x ht).2, ← e, val _ x hx]
          exact (val f _ (Gen.act ⟨u.length, hi, true⟩ ⟨x, hx⟩).2).symm
        · rw [List.getElem?_eq_none (by rw [alen]; omega),
            List.getElem?_eq_none (by rw [← mv.perm.length_eq, ← e, alen]; omega)]
      rw [this, e]; exact mv

theorem reach_arr {m n k : Nat} (f : Fin n → Fin n) (l' : List Nat) :
    Reach m k (arr f) l' ↔ ∃ gs : List (Gen m n), gs.length = k ∧ l' = arr (f ∘ prod gs) := by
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

theorem arr_perm_iff {n : Nat} (f : Fin n → Fin n) : (arr f).Perm (List.range n) ↔ ∀ x y, f x = f y → x = y := by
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

/-- `f` is a product of exactly `N` generators. -/
def IsWord (m : Nat) {n : Nat} (N : Nat) (f : Fin n → Fin n) : Prop := ∃ gs : List (Gen m n), gs.length = N ∧ f = prod gs

theorem isWord_iff {m n N : Nat} (f : Fin n → Fin n) : IsWord m N f ↔ Reach m N (arr f) (List.range n) := by
  constructor
  · rintro ⟨gs, rfl, rfl⟩
    have r := (reach_arr id _).2 ⟨gs, rfl, rfl⟩
    rw [arr_id] at r; exact r.symm
  · intro r
    have r := r.symm
    rw [← arr_id] at r
    obtain ⟨gs, h1, h2⟩ := (reach_arr id _).1 r
    exact ⟨gs, h1, arr_inj h2⟩

/-- **Main theorem, group form.**  Let `k ≥ 3`, let `G` be the group generated by the cycles `(i, i+1, ..., i+k-1)`
(without wrap-around) in the permutations of `n` points, and let `d = ⌈(n(n-1)/2 - 1)/(k-1)⌉ + [k even]`.  For all large `n`
every element of `G` is a product of at most `d` such cycles and inverses, and some element of `G` is no product of
fewer than `d`.  (The elements of `G` are injective maps, see `word_injective`.) -/
theorem diameter_cayley (k : Nat) (hk : 3 ≤ k) : ∃ n0, ∀ n, n0 ≤ n →
    (∀ f : Fin n → Fin n, (∃ N, IsWord (k - 1) N f) →
      ∃ N, N ≤ (n * (n - 1) / 2 - 1 + (k - 2)) / (k - 1) + (k - 1) % 2 ∧ IsWord (k - 1) N f) ∧
    (∃ f : Fin n → Fin n, (∃ N, IsWord (k - 1) N f) ∧
      ∀ N, IsWord (k - 1) N f → (n * (n - 1) / 2 - 1 + (k - 2)) / (k - 1) + (k - 1) % 2 ≤ N) := by
  obtain ⟨n0, h⟩ := diameter k hk
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨h1, l, hl, ⟨M, hM⟩, h3⟩ := h n hn
  constructor
  · rintro f ⟨N, hN⟩
    have hr := (isWord_iff f).1 hN
    obtain ⟨N', h4, h5⟩ := h1 (arr f) hr.perm ⟨N, hr⟩
    exact ⟨N', h4, (isWord_iff f).2 h5⟩
  · have hr := hM.symm
    rw [← arr_id] at hr
    obtain ⟨gs, h4, h5⟩ := (reach_arr id _).1 hr
    have h6 : l = arr (prod gs) := h5
    exact ⟨prod gs, ⟨M, gs, h4, rfl⟩, fun N hN => h3 N (by rw [h6]; exact (isWord_iff _).1 hN)⟩

/-- The group: for even `k` and `n ≥ k+1` every permutation is a product of the cycles. -/
theorem all_words (k n : Nat) (hk : 3 ≤ k) (he : k % 2 = 0) (hn : k + 1 ≤ n) (f : Fin n → Fin n) :
    (∃ N, IsWord (k - 1) N f) ↔ ∀ x y, f x = f y → x = y := by
  rw [← arr_perm_iff]
  constructor
  · rintro ⟨N, h⟩; exact ((isWord_iff f).1 h).perm
  · intro h
    obtain ⟨N, h1⟩ := (sortable_iff k n hk hn _ h).2 (by omega)
    exact ⟨N, (isWord_iff f).2 h1⟩

theorem word_injective {m n N : Nat} (f : Fin n → Fin n) (h : IsWord m N f) : ∀ x y, f x = f y → x = y :=
  (arr_perm_iff f).1 ((isWord_iff f).1 h).perm

end Win
