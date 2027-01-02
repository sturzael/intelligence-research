import Near1
/-! # Near reversals, part 2: bookkeeping of residues -/
namespace Win
variable {m : Nat}

/-- `l` can be sorted without any waste. -/
def SP (m : Nat) (l : List Nat) : Prop := ∃ N, Sorts m N l ∧ m * N = inv l

theorem SP.pre {N : Nat} {l l' : List Nat} (h : Perf m N l l') (h' : SP m l') : SP m l := by
  obtain ⟨M, h1, h2⟩ := h'
  exact ⟨N + M, Sorts.pre h.1 h1, by have := h.2; rw [Nat.mul_add]; omega⟩

theorem SP.concat {W : List Nat} {x : Nat} (hx : ∀ y ∈ W, y < x) (h : SP m W) : SP m (W ++ [x]) := by
  obtain ⟨M, h1, h2⟩ := h
  exact ⟨M, sorts_concat hx h1, by rw [inv_concat_top hx]; exact h2⟩

theorem SP.prepend {S F : List Nat} (h0 : inv S = 0) (hx : ∀ s ∈ S, ∀ f ∈ F, s ≤ f) (h : SP m F) : SP m (S ++ F) := by
  obtain ⟨M, ⟨F', h1, h2⟩, h3⟩ := h
  refine ⟨M, ⟨S ++ F', by simpa using h1.ctx S [], ?_⟩, ?_⟩
  · rw [inv_append, h0, h2, cross_none]
    intro s hs f hf; exact hx s hs f (h1.perm.mem_iff.2 hf)
  · rw [inv_append, h0, cross_none S F hx]; omega

theorem SP.strip (hm : 1 ≤ m) {A V B : List Nat} (hc : Clean A V B) (hV : V.length = 2 * m) (h : SP m (A ++ B)) :
    SP m (A ++ V ++ B) := by
  obtain ⟨M, h1, h2⟩ := h
  refine ⟨_, strip_sorts hm hc hV h1, ?_⟩
  rw [strip_inv hc, Nat.mul_add, strip_cost hm, hV, h2]; omega

/-- a decreasing list whose length is a multiple of `2m` -/
theorem SP.dec (hm : 1 ≤ m) : ∀ (q : Nat) (F : List Nat), F.length = 2 * m * q → F.Pairwise (· > ·) → SP m F := by
  intro q
  induction q with
  | zero => intro F h _; have := List.length_eq_zero_iff.1 (by simpa using h); subst this; exact ⟨0, ⟨[], .refl _, rfl⟩, rfl⟩
  | succ q ih =>
    intro F h hd
    rw [Nat.mul_succ] at h
    obtain ⟨V, F', rfl, hV⟩ := split_at F (2 * m) (by omega)
    rw [List.pairwise_append] at hd
    rw [List.length_append] at h
    have := SP.strip (A := []) (B := F') hm ⟨by simp, hd.2.2, hd.1⟩ hV (by simpa using ih F' (by omega) hd.2.1)
    simpa using this

/-! ## Counting flags -/

theorem cnt_congr {f g : Nat → Bool} : ∀ h, (∀ i, i < h → f i = g i) → cnt f h = cnt g h := by
  intro h
  induction h generalizing f g with
  | zero => intro _; rfl
  | succ h ih => intro H; simp only [cnt]; rw [H 0 (by omega), ih (fun i hi => H (i + 1) (by omega))]

theorem cnt_zero : ∀ h, cnt (fun _ => false) h = 0 := by
  intro h
  induction h with
  | zero => rfl
  | succ h ih => simp only [cnt, ih]; simp

theorem cnt_lt : ∀ (h r : Nat), r ≤ h → cnt (fun i => decide (i < r)) h = r := by
  intro h
  induction h with
  | zero => intro r hr; simp [cnt]; omega
  | succ h ih =>
    intro r hr
    cases r with
    | zero => simp only [cnt]; simpa using cnt_zero h
    | succ r =>
      have := ih r (by omega)
      simp only [cnt]
      rw [cnt_congr (g := fun i => decide (i < r)) h (fun i _ => by simp), this]; simp; omega

theorem cnt_eq : ∀ (h c : Nat), c < h → cnt (fun i => decide (i = c)) h = 1 := by
  intro h
  induction h with
  | zero => intro c hc; omega
  | succ h ih =>
    intro c hc
    cases c with
    | zero => simp only [cnt]; rw [cnt_congr (g := fun _ => false) h (fun i _ => by simp), cnt_zero]; simp
    | succ c =>
      simp only [cnt]; rw [cnt_congr (g := fun i => decide (i = c)) h (fun i _ => by simp), ih c (by omega)]; simp

theorem cnt_split (p q : Nat → Bool) : ∀ h, cnt p h = cnt (fun i => p i && q i) h + cnt (fun i => p i && !q i) h := by
  intro h
  induction h generalizing p q with
  | zero => rfl
  | succ h ih =>
    simp only [cnt]; rw [ih (fun i => p (i + 1)) (fun i => q (i + 1))]
    rcases Bool.eq_false_or_eq_true (p 0) with h1 | h1 <;> rcases Bool.eq_false_or_eq_true (q 0) with h2 | h2 <;>
      simp only [h1, h2] <;> simp <;> omega

theorem cnt_add (f : Nat → Bool) : ∀ a b, cnt f (a + b) = cnt f a + cnt (fun i => f (a + i)) b := by
  intro a
  induction a generalizing f with
  | zero => intro b; simp [cnt]
  | succ a ih =>
    intro b
    rw [show a + 1 + b = (a + b) + 1 by omega]; simp only [cnt]; rw [ih]
    rw [cnt_congr (f := fun i => f (a + i + 1)) (g := fun i => f (a + 1 + i)) b
      (fun i _ => by show f _ = f _; congr 1; omega)]; omega

theorem cnt_pos {f : Nat → Bool} : ∀ h i, i < h → f i = true → 1 ≤ cnt f h := by
  intro h
  induction h generalizing f with
  | zero => intro i hi; omega
  | succ h ih =>
    intro i hi hf
    simp only [cnt]
    cases i with
    | zero => simp only [hf, if_true]; omega
    | succ i => have := ih (f := fun i => f (i + 1)) i (by omega) hf; omega

/-- pick `a` of the rows with `P` -/
theorem select : ∀ (T : Nat) (P : Nat → Bool) (a : Nat), a ≤ cnt P T →
    ∃ P1 : Nat → Bool, (∀ t, P1 t = true → P t = true) ∧ cnt P1 T = a := by
  intro T
  induction T with
  | zero => intro P a h; exact ⟨fun _ => false, by simp, by simp [cnt] at h ⊢; omega⟩
  | succ T ih =>
    intro P a h
    simp only [cnt] at h
    by_cases h0 : P 0 = true ∧ 1 ≤ a
    · rw [if_pos h0.1] at h
      obtain ⟨P1, h1, h2⟩ := ih (fun t => P (t + 1)) (a - 1) (by omega)
      refine ⟨fun t => match t with | 0 => true | t + 1 => P1 t, ?_, ?_⟩
      · intro t; cases t with
        | zero => intro _; exact h0.1
        | succ t => exact h1 t
      · have h2' : cnt (fun i => P1 i) T = a - 1 := h2
        simp only [cnt, if_true]; omega
    · have h' : a ≤ cnt (fun t => P (t + 1)) T := by
        by_cases h1 : P 0 = true
        · have : ¬ 1 ≤ a := fun h => h0 ⟨h1, h⟩
          omega
        · rw [if_neg h1] at h; omega
      obtain ⟨P1, h1, h2⟩ := ih (fun t => P (t + 1)) a h'
      refine ⟨fun t => match t with | 0 => false | t + 1 => P1 t, ?_, ?_⟩
      · intro t; cases t with
        | zero => intro h; simp at h
        | succ t => exact h1 t
      · simp only [cnt]; simpa using h2

/-- distribute free rows over columns `1, ..., h-1` with prescribed residues, column `0` takes the rest -/
theorem assign (hm : 1 ≤ m) (T : Nat) (g : Nat → Nat) : ∀ (h : Nat) (P : Nat → Bool), m * h ≤ cnt P T →
    ∃ col : Nat → Nat, (∀ t, col t < h + 1) ∧
      ∀ i, 1 ≤ i → i < h + 1 → cnt (fun t => P t && decide (i = col t)) T % m = g i % m := by
  intro h
  induction h with
  | zero => intro P _; exact ⟨fun _ => 0, by simp, fun i h1 h2 => by omega⟩
  | succ h ih =>
    intro P hP
    rw [Nat.mul_succ] at hP
    have hr := Nat.mod_lt (g (h + 1)) hm
    obtain ⟨P1, h1, h2⟩ := select T P (g (h + 1) % m) (by omega)
    have h3 := cnt_split P P1 T
    have h4 : cnt (fun i => P i && P1 i) T = cnt P1 T := cnt_congr T (fun i _ => by
      cases hh : P1 i with
      | false => simp
      | true => simp [h1 i hh])
    obtain ⟨col, h5, h6⟩ := ih (fun i => P i && !P1 i) (by omega)
    refine ⟨fun t => if P1 t then h + 1 else col t, ?_, ?_⟩
    · intro t; have := h5 t; show (if P1 t then h + 1 else col t) < h + 1 + 1; split <;> omega
    · intro i hi1 hi2
      by_cases hi : i = h + 1
      · subst hi
        rw [cnt_congr (g := P1) T, h2, Nat.mod_mod]
        intro t _
        cases hh : P1 t with
        | true => simp [hh, h1 t hh]
        | false => have := h5 t; simp [hh]; intro _; omega
      · rw [← h6 i hi1 (by omega)]
        congr 1
        apply cnt_congr
        intro t _
        cases hh : P1 t with
        | true => simp [hh]; intro _; exact hi
        | false => simp [hh]

theorem many_free (hm : 2 ≤ m) : ∀ (u T K : Nat), m * u ≤ T → T < K →
    u ≤ cnt (fun t => decide ((K - t) % m = 1)) T := by
  intro u
  induction u with
  | zero => intros; omega
  | succ u ih =>
    intro T K h1 h2
    rw [Nat.mul_succ] at h1
    obtain ⟨T', rfl⟩ : ∃ T', T = m + T' := ⟨T - m, by omega⟩
    rw [cnt_add]
    have h3 := ih T' (K - m) (by omega) (by omega)
    rw [cnt_congr (g := fun i => decide ((K - (m + i)) % m = 1)) T' (fun i _ => by
      rw [show K - m - i = K - (m + i) by omega])] at h3
    have h4 := Nat.div_add_mod (K - 1) m
    have h5 := Nat.mod_lt (K - 1) (show m > 0 by omega)
    have h6 : 1 ≤ cnt (fun t => decide ((K - t) % m = 1)) m := by
      refine cnt_pos m ((K - 1) % m) h5 ?_
      rw [decide_eq_true_eq, show K - (K - 1) % m = m * ((K - 1) / m) + 1 by omega, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    omega

/-- **The flags.**  Row `t` has `(K-t) % m` flags; columns `1..h-1` get prescribed residues. -/
theorem flags (hm : 2 ≤ m) (h T K : Nat) (hh : m ≤ h) (hT : m * (m * h) ≤ T) (hK : T < K) (g : Nat → Nat) :
    ∃ fl : Nat → Nat → Bool, (∀ t, cnt (fl t) h = (K - t) % m) ∧
      ∀ i, 1 ≤ i → i < h → cnt (fun t => fl t i) T % m = g i % m := by
  let P : Nat → Bool := fun t => decide ((K - t) % m = 1)
  have hP : m * h ≤ cnt P T := many_free hm (m * h) T K hT hK
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  obtain ⟨col, h1, h2⟩ := assign (m := m) (by omega) T
    (fun i => g i + (m - 1) * cnt (fun t => !P t && decide (i < (K - t) % m)) T) h' P
    (Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hP)
  refine ⟨fun t i => if P t then decide (i = col t) else decide (i < (K - t) % m), ?_, ?_⟩
  · intro t
    have hr := Nat.mod_lt (K - t) (show m > 0 by omega)
    by_cases hp : P t = true
    · simp only [hp, if_true]
      rw [cnt_eq _ _ (h1 t)]; exact (of_decide_eq_true hp).symm
    · simp only [hp, if_false, Bool.false_eq_true]
      exact cnt_lt _ _ (by omega)
  · intro i hi1 hi2
    have h3 := h2 i hi1 hi2
    rw [cnt_split _ P T]
    rw [cnt_congr (g := fun t => P t && decide (i = col t)) T (fun t _ => by cases hh : P t <;> simp [hh]),
      cnt_congr (f := fun t => (if P t then decide (i = col t) else decide (i < (K - t) % m)) && !P t)
        (g := fun t => !P t && decide (i < (K - t) % m)) T (fun t _ => by cases hh : P t <;> simp [hh])]
    generalize cnt (fun t => !P t && decide (i < (K - t) % m)) T = b at *
    rw [Nat.add_mod, h3, ← Nat.add_mod, Nat.add_assoc, ← Nat.succ_mul, show (m - 1).succ = m by omega,
      Nat.add_mul_mod_self_left]

/-! ## Residues of the low cards -/

/-- number of larger cards before the `i`-th low card, once the low cards before it are collected with `S` -/
def ev : List Nat → List (Nat × Nat) → Nat → Nat
  | _, [], _ => 0
  | S, (c, b) :: _, 0 => c + above b S
  | S, (_, b) :: t, i + 1 => ev (b :: S) t i

theorem ev_sub {g o e : Nat} (S : List Nat) (cs : List (Nat × Nat)) (d : Nat → Nat) (i : Nat) (h : Spaced g o e cs)
    (hd : ∀ i, d i ≤ o + g) (hi : i < cs.length) : ev S (sub d cs) i + d i = ev S cs i := by
  induction cs generalizing S d i o with
  | nil => simp at hi
  | cons p t ih =>
    obtain ⟨c, b⟩ := p
    have h1 := h.1
    cases i with
    | zero => have := hd 0; simp only [sub, ev]; omega
    | succ i =>
      simp only [sub, ev]
      exact ih (b :: S) _ i h.2 (fun j => by have := hd (j + 1); omega) (by simpa using hi)

def sumE : List Nat → List (Nat × Nat) → Nat
  | _, [] => 0
  | S, (c, b) :: t => c + above b S + sumE (b :: S) t

theorem sumE_dvd (S : List Nat) (cs : List (Nat × Nat)) (h : ∀ i, i < cs.length → m ∣ ev S cs i) : m ∣ sumE S cs := by
  induction cs generalizing S with
  | nil => exact Nat.dvd_zero _
  | cons p t ih =>
    obtain ⟨c, b⟩ := p
    exact Nat.dvd_add (h 0 (by simp)) (ih (b :: S) (fun i hi => h (i + 1) (by simpa using hi)))

theorem st_perm (o : Nat) (F : List Nat) (cs : List (Nat × Nat)) : (st o F cs).Perm (F ++ cs.map Prod.snd) := by
  induction cs generalizing o F with
  | nil => simp [st]
  | cons p t ih =>
    obtain ⟨c, b⟩ := p
    have h1 := (ih c (F.drop (c - o))).cons b |>.append_left (F.take (c - o))
    refine h1.trans ?_
    have h2 : (F.take (c - o) ++ b :: (F.drop (c - o) ++ t.map Prod.snd)).Perm
        (b :: (F.take (c - o) ++ (F.drop (c - o) ++ t.map Prod.snd))) := List.perm_middle
    refine h2.trans ?_
    rw [← List.append_assoc, List.take_append_drop]
    exact List.perm_middle.symm

theorem above_eq_cross (b : Nat) (S : List Nat) : above b S = cross S [b] := (cross_single S b).symm

theorem cross_append_right (S a b : List Nat) : cross S (a ++ b) = cross S a + cross S b := by
  induction S with
  | nil => rfl
  | cons x S ih => simp only [cross, below_append, ih]; omega

def sumC : List (Nat × Nat) → Nat
  | [] => 0
  | (c, _) :: t => c + sumC t

theorem sumE_eq (S : List Nat) (cs : List (Nat × Nat)) :
    sumE S cs = sumC cs + inv (cs.map Prod.snd) + cross S (cs.map Prod.snd) := by
  induction cs generalizing S with
  | nil => simp only [sumE, sumC, List.map_nil, inv]; rw [cross_none S [] (by simp)]
  | cons p t ih =>
    obtain ⟨c, b⟩ := p
    simp only [sumE, sumC, List.map_cons, ih, inv, cross]
    rw [above_eq_cross, show b :: t.map Prod.snd = [b] ++ t.map Prod.snd from rfl, cross_append_right]; omega

theorem inv_st {g e : Nat} (o : Nat) (F : List Nat) (cs : List (Nat × Nat)) (h : Spaced g o e cs) (he : e = o + F.length)
    (hb : ∀ b ∈ cs.map Prod.snd, ∀ y ∈ F, b < y) :
    inv (st o F cs) + o * cs.length = inv F + sumC cs + inv (cs.map Prod.snd) := by
  induction cs generalizing o F with
  | nil => simp [st, sumC, inv]
  | cons p t ih =>
    obtain ⟨c, b⟩ := p
    have h1 := h.1
    have h2 := h.2.len_le
    obtain ⟨F1, F2, rfl, hF1⟩ := split_at F (c - o) (by omega)
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hb
    rw [List.length_append] at he
    have h3 := ih c F2 h.2 (by omega) (fun b' hb' y hy => hb.2 b' hb' y (by simp [hy]))
    have hp := st_perm c F2 t
    simp only [st, sumC, List.map_cons, inv, List.length_cons]
    rw [show c - o = F1.length from hF1.symm, List.take_left, List.drop_left, inv_append, inv_append]
    simp only [inv]
    rw [cross_perm_right F1 (hp.cons b), below_perm b hp, below_append,
      below_none b F2 (fun y hy => Nat.le_of_lt (hb.1 y (by simp [hy]))),
      show b :: (F2 ++ t.map Prod.snd) = [b] ++ (F2 ++ t.map Prod.snd) from rfl, cross_append_right, cross_append_right,
      cross_all F1 [b] (by intro y hy z hz; rw [List.mem_singleton] at hz; subst hz; exact hb.1 y (by simp [hy])),
      cross_all F1 (t.map Prod.snd) (by intro y hy z hz; exact hb.2 z hz y (by simp [hy]))]
    simp only [List.length_map, List.length_cons, List.length_nil]
    obtain ⟨u, rfl⟩ : ∃ u, c = o + u := ⟨c - o, by omega⟩
    have hu : F1.length = u := by omega
    have hm1 : o * (t.length + 1) = o * t.length + o := Nat.mul_succ _ _
    rw [hu]; rw [Nat.add_mul] at h3
    omega

/-! ## The low cards leave to the left -/

theorem filter_above (b : Nat) (S : List Nat) : (S.filter (fun x => !decide (x < b + 1))).length = above b S := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    simp only [List.filter_cons, above]
    by_cases h : x < b + 1
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, if_false, if_neg (show ¬ b < x by omega), ih]; omega
    · simp only [h, decide_false, Bool.not_false, if_true, if_pos (show b < x by omega), List.length_cons, ih]; omega

theorem above_perm (x : Nat) {l l' : List Nat} (h : l.Perm l') : above x l = above x l' := by
  rw [← filter_above, ← filter_above]; exact (h.filter _).length_eq

theorem exit {e : Nat} (F : List Nat) (he : e = F.length) (hF : SP m F) : ∀ (cs : List (Nat × Nat)) (S Sp : List Nat),
    S.Perm Sp → inv Sp = 0 → (∀ s ∈ Sp, ∀ f ∈ F, s < f) → (∀ b ∈ cs.map Prod.snd, ∀ f ∈ F, b < f) →
    Spaced 0 0 e cs → (∀ i, i < cs.length → m ∣ ev S cs i) → SP m (Sp ++ st 0 F cs) := by
  intro cs
  induction cs with
  | nil =>
    intro S Sp _ h0 h1 _ _ _
    exact SP.prepend h0 (fun s hs f hf => Nat.le_of_lt (h1 s hs f hf)) hF
  | cons p t ih =>
    obtain ⟨c, b⟩ := p
    intro S Sp hp h0 h1 hb hsp hd
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hb
    obtain ⟨q, hq⟩ := hd 0 (by simp)
    simp only [ev] at hq
    rw [above_perm b hp] at hq
    have hlen := hsp.2.len_le
    have hhd := hsp.2.hd_le
    have hs := sorted_split (b + 1) Sp h0
    have hl := filter_above b Sp
    have m1 : ∀ x ∈ Sp.filter (fun x => decide (x < b + 1)), x ≤ b := by
      intro x hx; have := (List.mem_filter.1 hx).2; simp at this; omega
    have m2 : ∀ x ∈ Sp.filter (fun x => !decide (x < b + 1)), b < x := by
      intro x hx; have := (List.mem_filter.1 hx).2; simp at this; omega
    generalize Sp.filter (fun x => decide (x < b + 1)) = S1 at *
    generalize Sp.filter (fun x => !decide (x < b + 1)) = S2 at *
    subst hs
    obtain ⟨F1, F2, rfl, hF1⟩ := split_at F c (by omega)
    have e1 : st 0 (F1 ++ F2) ((c, b) :: t) = F1 ++ b :: st c F2 t := by
      simp only [st, Nat.sub_zero]; rw [← hF1, List.take_left, List.drop_left]
    have e2 : st 0 (F1 ++ F2) t = F1 ++ st c F2 t := by
      have := st_pre F1 F2 0 e t (.inr (by omega))
      rwa [Nat.zero_add, hF1] at this
    have j := (perf_jL (m := m) b q (S2 ++ F1) (by simp; omega) (by
      intro y hy
      rcases List.mem_append.1 hy with h | h
      · exact m2 y h
      · exact hb.1 y (by simp [h]))).ctx S1 (st c F2 t)
    rw [inv_append] at h0
    have h3 := ih (b :: S) (S1 ++ b :: S2) ((hp.cons b).trans List.perm_middle.symm) (by
        rw [inv_append, inv, below_none b S2 (fun y hy => Nat.le_of_lt (m2 y hy)), cross_none]
        · omega
        · intro x hx y hy
          rcases List.mem_cons.1 hy with rfl | h
          · exact m1 x hx
          · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (m1 x hx) (m2 y h)))
      (by
        intro s hs f hf
        rcases List.mem_append.1 hs with h | h
        · exact h1 s (by simp [h]) f hf
        · rcases List.mem_cons.1 h with rfl | h
          · exact hb.1 f hf
          · exact h1 s (by simp [h]) f hf) hb.2 (hsp.2.mono (Nat.le_refl _) (by omega))
      (fun i hi => hd (i + 1) (by simpa using hi))
    rw [e1]
    refine SP.pre (N := q) (j.cast rfl (by simp) ?_) h3
    rw [e2]; simp

end Win
