import Inv
/-! # Everything allowed by parity can be sorted, with linear waste -/
namespace Win
variable {m : Nat}

theorem split_at (l : List Nat) (i : Nat) (h : i ≤ l.length) : ∃ a b, l = a ++ b ∧ a.length = i :=
  ⟨l.take i, l.drop i, (List.take_append_drop i l).symm, by rw [List.length_take]; omega⟩

theorem split_last (l : List Nat) (i : Nat) (h : i ≤ l.length) : ∃ a b, l = a ++ b ∧ b.length = i := by
  obtain ⟨a, b, h1, h2⟩ := split_at l (l.length - i) (by omega)
  refine ⟨a, b, h1, ?_⟩
  have := congrArg List.length h1
  rw [List.length_append] at this; omega

theorem split_cons (l : List Nat) (h : 1 ≤ l.length) : ∃ x t, l = x :: t := by
  cases l with
  | nil => simp at h
  | cons x t => exact ⟨x, t, rfl⟩

/-- A whole window can be rotated by any amount. -/
theorem rot : ∀ (u r : List Nat), u.length + r.length = m + 1 → Reach m u.length (u ++ r) (r ++ u) := by
  intro u
  induction u with
  | nil => intro r _; simpa using Reach.refl r
  | cons a u ih =>
    intro r h
    simp only [List.length_cons] at h
    have s1 := Reach.one (m := m) (Move.left [] [] (u ++ r) a (by simp; omega))
    have s2 := ih (r ++ [a]) (by simp; omega)
    exact ((s1.to (b := u ++ (r ++ [a])) (by simp)).trans s2).cast (by simp; omega) (by simp) (by simp)

/-- Four moves make a 3-cycle of three neighbours. -/
theorem word3 (a b c x : Nat) (T : List Nat) (h : T.length + 2 = m) :
    Reach m 4 (a :: b :: c :: T ++ [x]) (b :: c :: a :: T ++ [x]) := by
  have s1 := Reach.one (m := m) (Move.left [a] [] (c :: T ++ [x]) b (by simp; omega))
  have s2 := Reach.one (m := m) (Move.left [a] [] (T ++ [x, b]) c (by simp; omega))
  have s3 := Reach.one (m := m) (Move.right [] [c] (a :: T ++ [x]) b (by simp; omega))
  have s4 := Reach.one (m := m) (Move.right [b] [] (a :: T ++ [x]) c (by simp; omega))
  have s12 := (s1.to (b := [a] ++ (c :: (T ++ [x, b])) ++ []) (by simp)).trans s2
  have s34 := (s3.to (b := [b] ++ ((a :: T ++ [x]) ++ [c]) ++ []) (by simp)).trans s4
  exact ((s12.to (b := [] ++ ((a :: T ++ [x]) ++ [b]) ++ [c]) (by simp)).trans s34).cast rfl (by simp) (by simp)

theorem cyc3 (hm : 2 ≤ m) (a b c : Nat) (u v : List Nat) (h : m ≤ u.length + v.length + 1) :
    ∃ N, N ≤ 4 + 2 * m ∧ Reach m N (u ++ (a :: b :: c :: v)) (u ++ (b :: c :: a :: v)) := by
  by_cases hv : 1 ≤ v.length
  · obtain ⟨u0, u1, rfl, h1⟩ := split_last u (m - 1 - v.length) (by omega)
    obtain ⟨v1, v', rfl, h2⟩ := split_at v (m - 2 - u1.length) (by omega)
    rw [List.length_append] at *
    obtain ⟨x, v2, rfl⟩ := split_cons v' (by omega)
    have s1 := (rot (m := m) u1 (a :: b :: c :: v1) (by simp; omega)).ctx u0 (x :: v2)
    have s2 := (word3 (m := m) a b c x (v1 ++ u1) (by simp; omega)).ctx u0 v2
    have s3 := (rot (m := m) u1 (b :: c :: a :: v1) (by simp; omega)).symm.ctx u0 (x :: v2)
    refine ⟨u1.length + (4 + u1.length), by omega, ?_⟩
    have s23 := (s2.to (b := u0 ++ (b :: c :: a :: v1 ++ u1) ++ x :: v2) (by simp)).trans s3
    exact ((s1.to (b := u0 ++ (a :: b :: c :: (v1 ++ u1) ++ [x]) ++ v2) (by simp)).trans s23).cast rfl
      (by simp) (by simp)
  · have : v = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    simp only [List.length_nil] at h
    obtain ⟨u0, u', rfl, h1⟩ := split_last u (m - 1) (by omega)
    obtain ⟨x, T, rfl⟩ := split_cons u' (by omega)
    simp only [List.length_cons] at h1
    have s := ((word3 (m := m) a c b x T.reverse (by simp; omega)).symm.reverse).ctx u0 []
    exact ⟨4, by omega, s.cast rfl (by simp) (by simp)⟩

theorem three_len {w : List Nat} (h : w.length = 2) : ∃ b c, w = [b, c] := by
  match w, h with
  | [b, c], _ => exact ⟨b, c, rfl⟩

theorem move_two (hm : 2 ≤ m) {l l' : List Nat} (h : Move 2 l l') (hl : m + 2 ≤ l.length) :
    ∃ N, N ≤ 4 + 2 * m ∧ Reach m N l l' := by
  cases h with
  | left u v w a hw =>
    obtain ⟨b, c, rfl⟩ := three_len hw
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    obtain ⟨N, h1, h2⟩ := cyc3 hm a b c u v (by omega)
    exact ⟨N, h1, h2.cast rfl (by simp) (by simp)⟩
  | right u v w a hw =>
    obtain ⟨b, c, rfl⟩ := three_len hw
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    obtain ⟨N, h1, h2⟩ := cyc3 hm a b c u v (by omega)
    exact ⟨N, h1, h2.symm.cast rfl (by simp) (by simp)⟩

theorem reach_two (hm : 2 ≤ m) {M : Nat} {l l' : List Nat} (h : Reach 2 M l l') (hl : m + 2 ≤ l.length) :
    ∃ N, N ≤ (4 + 2 * m) * M ∧ Reach m N l l' := by
  induction h with
  | refl l => exact ⟨0, by omega, .refl _⟩
  | step s _ ih =>
    obtain ⟨N, h1, h2⟩ := move_two hm s hl
    obtain ⟨N', h3, h4⟩ := ih (by rw [← s.perm.length_eq]; exact hl)
    exact ⟨N + N', by rw [Nat.mul_succ]; omega, h2.trans h4⟩

/-- A card within `m` places of the end is brought to the end, one place a move. -/
theorem shift_end (x : Nat) : ∀ (t : Nat) (P T : List Nat), T.length = t → t ≤ m → m ≤ P.length + t →
    ∃ W, Reach m t (P ++ x :: T) (W ++ [x]) := by
  intro t
  induction t with
  | zero => intro P T h _ _; have := List.length_eq_zero_iff.1 h; subst this; exact ⟨P, .refl _⟩
  | succ t ih =>
    intro P T h h1 h2
    rcases List.eq_nil_or_concat T with rfl | ⟨T', e, rfl⟩
    · simp at h
    · simp only [List.concat_eq_append, List.length_append, List.length_cons, List.length_nil] at h ⊢
      obtain ⟨P0, P1, rfl, h3⟩ := split_last P (m - 1 - t) (by omega)
      rw [List.length_append] at h2
      have s1 := Reach.one (m := m) (Move.right P0 [] (P1 ++ x :: T') e (by simp; omega))
      obtain ⟨W, s2⟩ := ih (P0 ++ e :: P1) T' (by omega) (by omega) (by simp; omega)
      exact ⟨W, ((s1.to (b := P0 ++ e :: P1 ++ x :: T') (by simp)).trans s2).cast (by omega) (by simp) rfl⟩

/-- Crude peeling of the largest card. -/
theorem crude_peel (hm : 1 ≤ m) (P S : List Nat) (x : Nat) (hx : ∀ y ∈ S, y < x) (hl : m ≤ P.length + S.length) :
    ∃ W q t, t < m ∧ S.length = m * q + t ∧ Reach m (q + t) (P ++ x :: S) (W ++ [x]) ∧
      inv (W ++ [x]) + m * q ≤ inv (P ++ x :: S) + m * t := by
  have hd := Nat.div_add_mod S.length m
  have hr := Nat.mod_lt S.length hm
  obtain ⟨w, T, rfl, h1⟩ := split_at S (m * (S.length / m)) (by omega)
  generalize hq : (w ++ T).length / m = q at *
  rw [List.length_append] at *
  have s1 := ((jumpR (m := m) x q w h1).ctx P T)
  obtain ⟨W, s2⟩ := shift_end (m := m) x T.length (P ++ w) T rfl (by omega) (by simp; omega)
  refine ⟨W, q, T.length, by omega, by omega, ?_, ?_⟩
  · exact ((s1.to (b := (P ++ w) ++ x :: T) (by simp)).trans s2).frm (by simp)
  · have e1 := inv_ctx P T (List.perm_append_singleton x w).symm
    have e2 : inv (x :: w) = below x w + inv w := rfl
    have e3 : inv (w ++ [x]) = inv w + above x w := by rw [inv_append, cross_single]; simp [inv, below]
    rw [below_all x w (fun y hy => hx y (by simp [hy]))] at e2
    rw [above_none x w (fun y hy => Nat.le_of_lt (hx y (by simp [hy])))] at e3
    have e4 := (reach_inv s2).2.1
    have e5 : P ++ w ++ x :: T = P ++ (w ++ [x]) ++ T := by simp
    have e6 : P ++ x :: (w ++ T) = P ++ (x :: w) ++ T := by simp
    rw [e5] at e4; rw [e6]
    omega

theorem max_split (l : List Nat) (hl : l ≠ []) (hn : l.Nodup) :
    ∃ P x S, l = P ++ x :: S ∧ (∀ y ∈ P, y < x) ∧ ∀ y ∈ S, y < x := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    by_cases h : l = []
    · subst h; exact ⟨[], a, [], rfl, by simp, by simp⟩
    · rw [List.nodup_cons] at hn
      obtain ⟨P, x, S, rfl, h1, h2⟩ := ih h hn.2
      by_cases hax : a < x
      · refine ⟨a :: P, x, S, by simp, ?_, h2⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hax
        · exact h1 y hy
      · have hne : a ≠ x := fun e => hn.1 (by simp [e])
        refine ⟨[], a, P ++ x :: S, rfl, by simp, ?_⟩
        intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · have := h1 y hy; omega
        · rcases List.mem_cons.1 hy with rfl | hy
          · omega
          · have := h2 y hy; omega

/-- After the top card is last, sorting the rest sorts everything. -/
theorem sorts_concat {N : Nat} {W : List Nat} {x : Nat} (hx : ∀ y ∈ W, y < x) (h : Sorts m N W) :
    Sorts m N (W ++ [x]) := by
  obtain ⟨W', h1, h2⟩ := h
  refine ⟨W' ++ [x], by simpa using h1.ctx [] [x], ?_⟩
  rw [inv_append, h2, cross_none W' [x]]
  · rfl
  · intro a ha b hb
    rw [List.mem_singleton] at hb; subst hb
    exact Nat.le_of_lt (hx a (h1.perm.mem_iff.2 ha))

theorem Sorts.pre {M N : Nat} {l l' : List Nat} (h : Reach m M l l') (h' : Sorts m N l') : Sorts m (M + N) l :=
  let ⟨a, h1, h2⟩ := h'; ⟨a, h.trans h1, h2⟩

theorem inv_concat_top {W : List Nat} {x : Nat} (hx : ∀ y ∈ W, y < x) : inv (W ++ [x]) = inv W := by
  rw [inv_append, cross_single, above_none x W (fun y hy => Nat.le_of_lt (hx y hy))]; simp [inv, below]

/-- facts on what is left after peeling the top card -/
theorem peel_rest {N : Nat} {P S W : List Nat} {x : Nat} (h : Reach m N (P ++ x :: S) (W ++ [x]))
    (hP : ∀ y ∈ P, y < x) (hS : ∀ y ∈ S, y < x) (hn : (P ++ x :: S).Nodup) :
    W.Nodup ∧ W.length = P.length + S.length ∧ (∀ y ∈ W, y < x) ∧ W.Perm (P ++ S) := by
  have h1 := h.perm
  have h2 : (x :: (P ++ S)).Perm (x :: W) :=
    List.perm_middle.symm.trans (h1.trans (List.perm_append_singleton x W))
  have h3 := h2.cons_inv
  refine ⟨?_, ?_, ?_, h3.symm⟩
  · have := h1.nodup hn
    exact (List.nodup_append.1 this).1
  · rw [← h3.length_eq]; simp
  · intro y hy
    rcases List.mem_append.1 (h3.mem_iff.2 hy) with h | h
    · exact hP y h
    · exact hS y h

theorem sort_two : ∀ (n : Nat) (l : List Nat), l.length = n → l.Nodup → inv l % 2 = 0 →
    ∃ N, N ≤ n * n ∧ Sorts 2 N l := by
  intro n
  induction n with
  | zero => intro l h _ _; have := List.length_eq_zero_iff.1 h; subst this; exact ⟨0, by omega, [], .refl _, rfl⟩
  | succ n ih =>
    intro l hl hn he
    by_cases h3 : n + 1 ≤ 2
    · refine ⟨0, by omega, l, .refl _, ?_⟩
      have h1 := inv_add_ninv hn
      have h2 := tri_mono (show l.length ≤ 2 by omega)
      simp only [tri] at h2; omega
    · obtain ⟨P, x, S, rfl, hP, hS⟩ := max_split l (by intro h; subst h; simp at hl) hn
      simp only [List.length_append, List.length_cons] at hl
      obtain ⟨W, q, t, ht, hq, hr, _⟩ := crude_peel (m := 2) (by omega) P S x hS (by omega)
      obtain ⟨h1, h2, h4, _⟩ := peel_rest hr hP hS hn
      have h5 := (reach_inv hr).2.2 hn
      rw [inv_concat_top h4] at h5
      obtain ⟨N, h6, h7⟩ := ih W (by omega) h1 (by omega)
      refine ⟨q + t + N, ?_, Sorts.pre hr (sorts_concat h4 h7)⟩
      rw [Nat.succ_mul, Nat.mul_succ]; omega

/-- Parity condition: the group is the alternating group for even `m`. -/
def Par (m : Nat) (l : List Nat) : Prop := m % 2 = 0 → inv l % 2 = 0

theorem Par.of_reach {N : Nat} {l l' : List Nat} (h : Reach m N l l') (hn : l.Nodup) (hp : Par m l) : Par m l' := by
  intro h0
  have h1 := (reach_inv h).2.2 hn
  have h2 := hp h0
  have h3 : m * N % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
  omega

theorem gen (hm : 2 ≤ m) (l : List Nat) (hl : m + 2 ≤ l.length) (hn : l.Nodup) (hp : Par m l) :
    ∃ N, N ≤ (4 + 2 * m) * (l.length * l.length) + 1 ∧ Sorts m N l := by
  have even : ∀ l : List Nat, m + 2 ≤ l.length → l.Nodup → inv l % 2 = 0 →
      ∃ N, N ≤ (4 + 2 * m) * (l.length * l.length) ∧ Sorts m N l := by
    intro l hl hn he
    obtain ⟨M, h1, l', h2, h3⟩ := sort_two _ l rfl hn he
    obtain ⟨N, h4, h5⟩ := reach_two hm h2 hl
    exact ⟨N, Nat.le_trans h4 (Nat.mul_le_mul_left _ h1), l', h5, h3⟩
  by_cases he : inv l % 2 = 0
  · obtain ⟨N, h1, h2⟩ := even l hl hn he
    exact ⟨N, by omega, h2⟩
  · have hmo : m % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · exact absurd (hp h) he
      · exact h
    obtain ⟨a, r, rfl⟩ := split_cons l (by omega)
    simp only [List.length_cons] at hl
    obtain ⟨w, v, rfl, hw⟩ := split_at r m (by omega)
    have s := Reach.one (m := m) (Move.left [] v w a hw)
    have s : Reach m 1 (a :: (w ++ v)) (w ++ a :: v) := s.cast rfl (by simp) (by simp)
    have h1 := (reach_inv s).2.2 hn
    obtain ⟨N, h2, h3⟩ := even _ (by rw [← s.len]; simp only [List.length_cons]; omega) (s.perm.nodup hn) (by omega)
    rw [← s.len] at h2
    exact ⟨1 + N, by omega, Sorts.pre s h3⟩

/-- constant waste of the last `m+2` cards -/
def G (m : Nat) : Nat := m * ((4 + 2 * m) * ((m + 2) * (m + 2)) + 1)

/-- Everything can be sorted with linear waste. -/
theorem crude_all (hm : 2 ≤ m) : ∀ (n : Nat) (l : List Nat), l.length = m + 2 + n → l.Nodup → Par m l →
    ∃ N, Sorts m N l ∧ m * N ≤ inv l + 2 * (m * m) * n + G m := by
  intro n
  induction n with
  | zero =>
    intro l hl hn hp
    obtain ⟨N, h1, h2⟩ := gen hm l (by omega) hn hp
    rw [show l.length = m + 2 by omega] at h1
    have := Nat.mul_le_mul_left m h1
    exact ⟨N, h2, by unfold G; omega⟩
  | succ n ih =>
    intro l hl hn hp
    obtain ⟨P, x, S, rfl, hP, hS⟩ := max_split l (by intro h; subst h; simp only [List.length_nil] at hl; omega) hn
    simp only [List.length_append, List.length_cons] at hl
    obtain ⟨W, q, t, ht, hq, hr, hi⟩ := crude_peel (m := m) (by omega) P S x hS (by omega)
    obtain ⟨h1, h2, h4, _⟩ := peel_rest hr hP hS hn
    have h5 := hp.of_reach hr hn
    unfold Par at h5
    rw [inv_concat_top h4] at h5 hi
    obtain ⟨N, h6, h7⟩ := ih W (by omega) h1 h5
    refine ⟨q + t + N, Sorts.pre hr (sorts_concat h4 h6), ?_⟩
    have : m * t ≤ m * m := Nat.mul_le_mul_left m (by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_succ]; omega

end Win
