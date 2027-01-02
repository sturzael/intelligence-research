import Gen
/-! # Peeling the top card without waste, and the sublinear-waste theorem -/
namespace Win
variable {m : Nat}

/-- A path of `N` moves, each of which repairs `m` inversions. -/
def Perf (m N : Nat) (l l' : List Nat) : Prop := Reach m N l l' ∧ inv l' + m * N = inv l

theorem Perf.refl (l : List Nat) : Perf m 0 l l := ⟨.refl _, by simp⟩
theorem Perf.trans {M N : Nat} {l l' l'' : List Nat} (h : Perf m M l l') (h' : Perf m N l' l'') :
    Perf m (M + N) l l'' := ⟨h.1.trans h'.1, by have := h.2; have := h'.2; rw [Nat.mul_add]; omega⟩
theorem Perf.cast {M N : Nat} {l l' a b : List Nat} (h : Perf m M l l') (e : M = N) (e1 : l = a) (e2 : l' = b) :
    Perf m N a b := by subst e e1 e2; exact h
theorem Perf.to {N : Nat} {l a b : List Nat} (h : Perf m N l a) (e : a = b) : Perf m N l b := e ▸ h
theorem Perf.ctx {N : Nat} {l l' : List Nat} (h : Perf m N l l') (x y : List Nat) :
    Perf m N (x ++ l ++ y) (x ++ l' ++ y) :=
  ⟨h.1.ctx x y, by have := inv_ctx x y h.1.perm; have := h.2; omega⟩

theorem perf_jR (x q : Nat) (w : List Nat) (hw : w.length = m * q) (hx : ∀ y ∈ w, y < x) :
    Perf m q (x :: w) (w ++ [x]) := by
  refine ⟨jumpR x q w hw, ?_⟩
  rw [inv_concat_top hx, inv, below_all x w hx]; omega

theorem perf_jL (x q : Nat) (w : List Nat) (hw : w.length = m * q) (hx : ∀ y ∈ w, x < y) :
    Perf m q (w ++ [x]) (x :: w) := by
  refine ⟨jumpL x q w hw, ?_⟩
  have h1 := below_none x w (fun y hy => Nat.le_of_lt (hx y hy))
  have h2 : above x w = w.length := by
    have := below_add_above x w (fun h => Nat.lt_irrefl _ (hx x h)); omega
  rw [inv_append, cross_single]; simp only [inv, below]; omega

/-- `S` contains a card smaller than the `m-1` cards just before it. -/
def Good (m : Nat) (S : List Nat) : Prop :=
  ∃ C U y C', S = C ++ U ++ y :: C' ∧ U.length + 1 = m ∧ ∀ u ∈ U, y < u

theorem chain (hm : 2 ≤ m) : ∀ (n : Nat) (P : List Nat) (y : Nat), P.length = n → (P ++ [y]).Nodup →
    ¬ Good m (P ++ [y]) → P.length + 1 ≤ (m - 1) * below y P + (m - 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro P y hP hn hg
    by_cases h : P.length < m - 1
    · omega
    · obtain ⟨P0, U, rfl, hU⟩ := split_last P (m - 1) (by omega)
      by_cases hall : ∀ u ∈ U, y < u
      · exact absurd ⟨P0, U, y, [], rfl, by omega, hall⟩ hg
      · have : ∃ u, u ∈ U ∧ ¬ y < u := by
          apply Classical.byContradiction
          intro h; exact hall (fun u hu => Classical.byContradiction (fun h' => h ⟨u, hu, h'⟩))
        obtain ⟨u, hu, huy⟩ := this
        obtain ⟨U1, U2, rfl⟩ := List.append_of_mem hu
        have hne : u ≠ y := by
          rintro rfl
          have := (List.nodup_append.1 hn).2.2 u (by simp) u (by simp)
          exact this rfl
        simp only [List.length_append, List.length_cons] at hU hP h ⊢
        have e : P0 ++ (U1 ++ u :: U2) ++ [y] = (P0 ++ U1 ++ [u]) ++ (U2 ++ [y]) := by simp
        rw [e] at hn hg
        have h1 := ih (P0 ++ U1).length (by simp; omega) (P0 ++ U1) u rfl (List.nodup_append.1 hn).1 (by
          rintro ⟨C, V, z, C', e', h1, h2⟩
          exact hg ⟨C, V, z, C' ++ (U2 ++ [y]), by rw [e']; simp, h1, h2⟩)
        have h2 : below u (P0 ++ U1) + 1 ≤ below y (P0 ++ (U1 ++ u :: U2)) := by
          have mono : ∀ l : List Nat, below u l ≤ below y l := by
            intro l
            induction l with
            | nil => simp [below]
            | cons z l ih => simp only [below]; split <;> split <;> omega
          have h3 := mono P0; have h4 := mono U1
          simp only [below_append, below]
          rw [if_pos (by omega)]; omega
        have h3 := Nat.mul_le_mul_left (m - 1) h2
        rw [Nat.mul_succ] at h3
        simp only [List.length_append] at h1
        omega

theorem ninv_not_good (hm : 2 ≤ m) : ∀ (n : Nat) (S : List Nat), S.length = n → S.Nodup → ¬ Good m S →
    tri n ≤ m * ninv S + m * n := by
  intro n
  induction n with
  | zero => intro S _ _ _; simp [tri]
  | succ n ih =>
    intro S hS hn hg
    rcases List.eq_nil_or_concat S with rfl | ⟨P, y, rfl⟩
    · simp at hS
    · simp only [List.concat_eq_append] at *
      simp only [List.length_append, List.length_cons, List.length_nil] at hS
      have h1 := ih P (by omega) (List.nodup_append.1 hn).1 (by
          rintro ⟨C, V, z, C', e', h1, h2⟩
          exact hg ⟨C, V, z, C' ++ [y], by rw [e']; simp, h1, h2⟩)
      have h2 := chain hm _ P y rfl hn hg
      have h3 : (m - 1) * below y P ≤ m * below y P := Nat.mul_le_mul_right _ (by omega)
      rw [ninv_concat, Nat.mul_add, Nat.mul_succ]; simp only [tri]; omega

/-- **Perfect pass.**  The top card `x` travels over `T ++ S` without any waste, if `S` consists of enough chunks of
length `L` and has few noninversions. -/
theorem pass (hm : 2 ≤ m) (L H x : Nat) (hH : ∀ S : List Nat, S.length = L → S.Nodup → ¬ Good m S → H ≤ ninv S) :
    ∀ (q r k : Nat) (T S : List Nat), S.length = L * q → S.Nodup → (∀ y ∈ T ++ S, y < x) → r < m →
      T.length + S.length = m * k + r → ninv S + H * r < H * (q + 1) →
      ∃ W N, Perf m N (x :: (T ++ S)) (W ++ [x]) ∧ m * N = T.length + S.length + (m - 1) * r := by
  intro q
  induction q with
  | zero =>
    intro r k T S hS hn hx hr hk hi
    cases r with
    | zero => exact ⟨T ++ S, k, perf_jR x k _ (by simp; omega) hx, by omega⟩
    | succ r => rw [Nat.mul_succ] at hi; omega
  | succ q ih =>
    intro r k T S hS hn hx hr hk hi
    cases r with
    | zero => exact ⟨T ++ S, k, perf_jR x k _ (by simp; omega) hx, by omega⟩
    | succ r =>
      rw [Nat.mul_succ] at hS
      rw [Nat.mul_succ, Nat.mul_succ] at hi
      obtain ⟨S1, S2, rfl, h1⟩ := split_at S L (by omega)
      rw [List.length_append] at hS hk
      have hn' := List.nodup_append.1 hn
      have hni := ninv_append_le S1 S2
      by_cases hg : Good m S1
      · obtain ⟨C, U, y, C', rfl, hU, hy⟩ := hg
        have hd := Nat.div_add_mod (T.length + C.length + U.length) m
        have hr' := Nat.mod_lt (T.length + C.length + U.length) (show m > 0 by omega)
        generalize (T.length + C.length + U.length) / m = a at *
        generalize ht : (T.length + C.length + U.length) % m = t at *
        obtain ⟨U1, U2, rfl, hU2⟩ := split_last U t (by omega)
        simp only [List.length_append, List.length_cons] at *
        have hak : a ≤ k := by
          apply Nat.le_of_lt_succ
          apply Nat.lt_of_mul_lt_mul_left (a := m)
          rw [Nat.mul_succ]; omega
        obtain ⟨k', rfl⟩ := Nat.le.dest hak
        rw [Nat.mul_add] at hk
        obtain ⟨W, N, hp, hN⟩ := ih r k' (U2 ++ C') S2 (by omega) hn'.2.1
          (by intro z hz; apply hx; simp at hz ⊢; rcases hz with h | h | h <;> simp [h]) (by omega)
          (by simp; omega) (by omega)
        have s1 := (perf_jR (m := m) x a (T ++ C ++ U1) (by simp; omega)
          (by intro z hz; apply hx; simp at hz ⊢; rcases hz with h | h | h <;> simp [h])).ctx []
            (U2 ++ y :: C' ++ S2)
        have s2 := (perf_jL (m := m) y 1 (U1 ++ x :: U2) (by simp; omega) (by
          intro z hz
          simp only [List.mem_append, List.mem_cons] at hz
          rcases hz with h | h | h
          · exact hy z (by simp [h])
          · subst h; exact hx y (by simp)
          · exact hy z (by simp [h]))).ctx (T ++ C) (C' ++ S2)
        have s3 := hp.ctx (T ++ C ++ y :: U1) []
        have s12 := (s1.to (b := T ++ C ++ (U1 ++ x :: U2 ++ [y]) ++ (C' ++ S2)) (by simp)).trans s2
        have s123 := (s12.to (b := T ++ C ++ y :: U1 ++ x :: (U2 ++ C' ++ S2) ++ []) (by simp)).trans s3
        refine ⟨T ++ C ++ y :: U1 ++ W, a + 1 + N, s123.cast rfl (by simp) (by simp), ?_⟩
        have e : (m - 1) * (r + 1) = (m - 1) * r + (m - 1) := Nat.mul_succ _ _
        rw [Nat.mul_add, Nat.mul_add, hN]
        simp only [List.length_append]; omega
      · have h3 := hH S1 h1 hn'.1 hg
        obtain ⟨W, N, hp, hN⟩ := ih (r + 1) k (T ++ S1) S2 (by omega) hn'.2.1 (by simpa using hx) hr
          (by simp; omega) (by rw [Nat.mul_succ]; omega)
        refine ⟨W, N, hp.cast rfl (by simp) rfl, ?_⟩
        rw [hN]; simp only [List.length_append]; omega

/-- chunk length and threshold for noninversion density `c` -/
def Len (m c : Nat) : Nat := 8 * (c * m) + 2 * m + 1
def Thr (m c : Nat) : Nat := 4 * (Len m c * (m + 1)) + 4 * Len m c + 8

theorem chunk (hm : 2 ≤ m) (c : Nat) (S : List Nat) (h : S.length = Len m c) (hn : S.Nodup) (hg : ¬ Good m S) :
    4 * (c * Len m c) ≤ ninv S := by
  have h1 := ninv_not_good hm _ S h hn hg
  have h2 := two_tri (Len m c)
  have h3 : Len m c * Len m c = 2 * (m * (4 * (c * Len m c))) + 2 * (m * Len m c) + Len m c := by
    have e : Len m c = 8 * (c * m) + 2 * m + 1 := rfl
    conv => lhs; lhs; rw [e]
    generalize Len m c = L
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc 2]
    have e1 : m * (4 * (c * L)) = 4 * (c * m * L) := by
      rw [Nat.mul_left_comm, Nat.mul_comm c m, Nat.mul_assoc]
    rw [e1]; omega
  apply Nat.le_of_mul_le_mul_left (c := m) _ (by omega)
  omega

/-- Peeling the top card without waste when it lies in the left half. -/
theorem perfect_peel (hm : 2 ≤ m) (c : Nat) (hc : 1 ≤ c) (P S : List Nat) (x : Nat) (hx : ∀ y ∈ S, y < x)
    (hn : (P ++ x :: S).Nodup) (h1 : P.length ≤ S.length) (h2 : Thr m c ≤ P.length + S.length + 1)
    (h3 : ninv (P ++ x :: S) ≤ c * (P.length + S.length + 1)) :
    ∃ W N, Perf m N (P ++ x :: S) (W ++ [x]) ∧ m * N ≤ S.length + m * m := by
  have hL : 1 ≤ Len m c := by unfold Len; omega
  have hd := Nat.div_add_mod S.length (Len m c)
  have hr := Nat.mod_lt S.length hL
  have hd' := Nat.div_add_mod S.length m
  have hr' := Nat.mod_lt S.length (show m > 0 by omega)
  generalize hq : S.length / Len m c = q at *
  generalize hk : S.length / m = k at *
  generalize hrr : S.length % m = r at *
  obtain ⟨T, S', rfl, h4⟩ := split_last S (Len m c * q) (by omega)
  have hnS := (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).2
  have hni : ninv S' ≤ c * (P.length + (T ++ S').length + 1) := by
    have a1 := ninv_append_le P (x :: (T ++ S'))
    have a2 : ninv (x :: (T ++ S')) = above x (T ++ S') + ninv (T ++ S') := rfl
    have a3 := ninv_append_le T S'
    omega
  obtain ⟨W, N, hp, hN⟩ := pass hm (Len m c) (4 * (c * Len m c)) x (fun S h hn hg => chunk hm c S h hn hg) q r k T S' h4
    (List.nodup_append.1 hnS).2.1 hx hr' (by rw [← List.length_append]; omega) (by
      have b1 : 4 * (c * Len m c) * r ≤ 4 * (c * Len m c) * m := Nat.mul_le_mul_left _ (by omega)
      refine Nat.lt_of_le_of_lt (Nat.add_le_add hni b1) ?_
      generalize hnn : P.length + (T ++ S').length + 1 = n at *
      generalize hLL : Len m c = L at *
      have b2 : n + 4 * (L * m) < 4 * (L * (q + 1)) := by
        unfold Thr at h2; rw [hLL] at h2
        rw [Nat.mul_succ] at h2 ⊢
        omega
      have b3 := (Nat.mul_lt_mul_left (show 0 < c by omega)).2 b2
      have e1 : 4 * (c * L) * m = c * (4 * (L * m)) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm]
      have e2 : 4 * (c * L) * (q + 1) = c * (4 * (L * (q + 1))) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm]
      rw [e1, e2, ← Nat.mul_add]; exact b3)
  refine ⟨P ++ W, N, (hp.ctx P []).cast rfl (by simp) (by simp), ?_⟩
  have : (m - 1) * r ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
  rw [hN, List.length_append]; omega

/-- Peel from `E + d` cards to `E` cards; only `O(1)` peelings waste anything. -/
theorem loop (hm : 2 ≤ m) (c E : Nat) (hc : 1 ≤ c) (hE : Thr m c ≤ E) (hE' : m + 2 ≤ E) : ∀ (d : Nat) (l : List Nat),
    l.length = E + d → l.Nodup → Par m l → ninv l + m * m * d ≤ c * E →
    ∃ N w, Sorts m N l ∧ m * N ≤ inv l + w + (2 * (m * m) * E + G m) ∧
      w * E ≤ 4 * (m * m) * (ninv l + m * m * d) := by
  intro d
  induction d with
  | zero =>
    intro l hl hn hp _
    obtain ⟨N, h1, h2⟩ := crude_all hm (E - (m + 2)) l (by omega) hn hp
    have : 2 * (m * m) * (E - (m + 2)) ≤ 2 * (m * m) * E := Nat.mul_le_mul_left _ (by omega)
    exact ⟨N, 0, h1, by omega, by omega⟩
  | succ d ih =>
    intro l hl hn hp hi
    obtain ⟨P, x, S, rfl, hP, hS⟩ := max_split l (by intro h; subst h; simp only [List.length_nil] at hl; omega) hn
    have hl' := hl
    simp only [List.length_append, List.length_cons] at hl
    have hnn := inv_add_ninv hn
    rw [hl', show E + (d + 1) = (E + d) + 1 from rfl] at hnn
    simp only [tri] at hnn
    rw [Nat.mul_succ] at hi ⊢
    have cont : ∀ (W : List Nat) (N1 w1 : Nat), Reach m N1 (P ++ x :: S) (W ++ [x]) →
        m * N1 + inv W ≤ inv (P ++ x :: S) + w1 → w1 * E + 4 * (m * m) * P.length ≤ 4 * (m * m) * (2 * P.length) →
        m * N1 ≤ S.length + m * m →
        ∃ N w, Sorts m N (P ++ x :: S) ∧ m * N ≤ inv (P ++ x :: S) + w + (2 * (m * m) * E + G m) ∧
          w * E ≤ 4 * (m * m) * (ninv (P ++ x :: S) + (m * m * d + m * m)) := by
      intro W N1 w1 hr h1 h2 h3
      obtain ⟨a1, a2, a3, _⟩ := peel_rest hr hP hS hn
      have a4 := hp.of_reach hr hn
      unfold Par at a4
      rw [inv_concat_top a3] at a4
      have a5 := (reach_inv hr).1
      rw [inv_concat_top a3] at a5
      have a6 := inv_add_ninv a1
      rw [show W.length = E + d by omega] at a6
      obtain ⟨N, w, b1, b2, b3⟩ := ih W (by omega) a1 a4 (by omega)
      refine ⟨N1 + N, w1 + w, Sorts.pre hr (sorts_concat a3 b1), by rw [Nat.mul_add]; omega, ?_⟩
      have b4 : ninv W + P.length + m * m * d ≤ ninv (P ++ x :: S) + (m * m * d + m * m) := by omega
      have b5 := Nat.mul_le_mul_left (4 * (m * m)) b4
      rw [Nat.add_mul]
      rw [Nat.mul_left_comm _ 2] at h2
      rw [Nat.mul_add, Nat.mul_add] at b5
      rw [Nat.mul_add] at b3
      omega
    by_cases hh : P.length ≤ S.length
    · obtain ⟨W, N, h1, h2⟩ := perfect_peel hm c hc P S x hS hn hh (by omega) (by
        have : c * E ≤ c * (P.length + S.length + 1) := Nat.mul_le_mul_left _ (by omega)
        omega)
      obtain ⟨a1, a2, a3, _⟩ := peel_rest h1.1 hP hS hn
      have := h1.2
      rw [inv_concat_top a3] at this
      exact cont W N 0 h1.1 (by omega) (by rw [Nat.mul_left_comm _ 2]; omega) h2
    · obtain ⟨W, q, t, ht, hq, hr, hi'⟩ := crude_peel (m := m) (by omega) P S x hS (by omega)
      obtain ⟨a1, a2, a3, _⟩ := peel_rest hr hP hS hn
      rw [inv_concat_top a3] at hi'
      have ht' : m * t ≤ m * m := Nat.mul_le_mul_left m (by omega)
      refine cont W (q + t) (2 * (m * m)) hr (by rw [Nat.mul_add]; omega) ?_ (by rw [Nat.mul_add]; omega)
      have : 2 * (m * m) * E ≤ 2 * (m * m) * (2 * P.length) := Nat.mul_le_mul_left _ (by omega)
      have e1 : 2 * (m * m) * (2 * P.length) = 4 * (m * m * P.length) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm _ 2]; omega
      have e2 : 4 * (m * m) * (2 * P.length) = 8 * (m * m * P.length) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm _ 2]; omega
      have e3 : 4 * (m * m) * P.length = 4 * (m * m * P.length) := Nat.mul_assoc _ _ _
      omega

/-- **Arrangements with at least linearly many noninversions are not extremal.** -/
theorem sparse (hm : 2 ≤ m) : ∃ N1, ∀ l : List Nat, N1 ≤ l.length → l.Nodup → Par m l →
    l.length ≤ 4 * m * (ninv l + 1) → ∃ N, Sorts m N l ∧ m * N ≤ tri l.length := by
  let D := 16 * (m * m * m)
  let c := 2 * D * (3 * (m * m) + G m)
  let E0 := Thr m c + m + 2
  refine ⟨D * E0 + 8 * m * (4 * (m * m) * c + G m + 1), ?_⟩
  intro l hl hn hp hs
  have hmm : 1 ≤ m * m * m := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hD : 1 ≤ D := by show 1 ≤ 16 * (m * m * m); omega
  have hE0 : 1 ≤ E0 := by show 1 ≤ Thr m c + m + 2; omega
  have hDE : E0 ≤ D * E0 := Nat.le_mul_of_pos_left _ hD
  have hnn := inv_add_ninv hn
  have hmp : 4 ≤ m * m := Nat.mul_le_mul hm hm
  by_cases hA : 2 * (m * m) * l.length + G m ≤ ninv l
  · have : E0 = Thr m c + m + 2 := rfl
    obtain ⟨N, h1, h2⟩ := crude_all hm (l.length - (m + 2)) l (by omega) hn hp
    have : 2 * (m * m) * (l.length - (m + 2)) ≤ 2 * (m * m) * l.length := Nat.mul_le_mul_left _ (by omega)
    exact ⟨N, h1, by omega⟩
  · have hd := Nat.div_add_mod l.length D
    have hr := Nat.mod_lt l.length hD
    have hE : E0 ≤ l.length / D := by
      rw [Nat.le_div_iff_mul_le hD, Nat.mul_comm]; omega
    generalize l.length / D = E at *
    have h2DE : l.length ≤ 2 * D * E := by
      have : D * 1 ≤ D * E := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_assoc]; omega
    have hEl : E ≤ l.length := by
      have : 1 * E ≤ D * E := Nat.mul_le_mul_right _ hD
      omega
    have hG : G m ≤ G m * l.length := Nat.le_mul_of_pos_right _ (by omega)
    have hbig : ninv l + m * m * (l.length - E) ≤ (3 * (m * m) + G m) * l.length := by
      have : m * m * (l.length - E) ≤ m * m * l.length := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_mul, Nat.mul_assoc 3]
      rw [Nat.mul_assoc 2] at hA
      omega
    have hcE : (3 * (m * m) + G m) * l.length ≤ c * E := by
      have := Nat.mul_le_mul_left (3 * (m * m) + G m) h2DE
      have e : c * E = (3 * (m * m) + G m) * (2 * D * E) := by
        show 2 * D * (3 * (m * m) + G m) * E = _
        rw [Nat.mul_comm (2 * D), Nat.mul_assoc]
      omega
    have hc1 : 1 ≤ c := Nat.mul_pos (by omega) (by omega)
    obtain ⟨N, w, h1, h2, h3⟩ := loop hm c E hc1 (by have : E0 = Thr m c + m + 2 := rfl; omega)
      (by have : E0 = Thr m c + m + 2 := rfl; omega) (l.length - E) l (by omega) hn hp (by omega)
    refine ⟨N, h1, ?_⟩
    have hw : w ≤ 4 * (m * m) * c := by
      apply Nat.le_of_mul_le_mul_right (c := E) _ (by omega)
      refine Nat.le_trans h3 ?_
      rw [Nat.mul_assoc (4 * (m * m))]
      exact Nat.mul_le_mul_left _ (by omega)
    -- `2 m^2 E` is at most `n / (8 m)`
    have h4 : 8 * m * (2 * (m * m) * E) ≤ l.length := by
      have : 8 * m * (2 * (m * m) * E) = D * E := by
        show _ = 16 * (m * m * m) * E
        rw [← Nat.mul_assoc]; congr 1
        rw [Nat.mul_assoc 8, Nat.mul_left_comm m 2, ← Nat.mul_assoc 8, Nat.mul_assoc m m m]
      omega
    have h5 := Nat.mul_le_mul_left (8 * m) hw
    rw [show 8 * m * (4 * (m * m) * c + G m + 1) = 8 * m * (4 * (m * m) * c) + 8 * m * G m + 8 * m by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]] at hl
    have h6 : 8 * m * (w + 2 * (m * m) * E + G m) ≤ 8 * m * ninv l := by
      have e1 : 8 * m * ninv l = 2 * (4 * m * ninv l) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [Nat.mul_add, Nat.mul_succ] at *
      rw [Nat.mul_add]
      omega
    have h7 := Nat.le_of_mul_le_mul_left h6 (by omega)
    omega

end Win
