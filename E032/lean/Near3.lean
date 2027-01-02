import Near2
/-! # Near reversals, part 3: zero waste when `m` divides the number of inversions -/
namespace Win
variable {m : Nat}

/-- total lowering of the positions after `T` passes -/
def D (m : Nat) : Nat → (Nat → Nat → Bool) → Nat → Nat
  | 0, _, _ => 0
  | T + 1, fl, i => (if fl 0 i then m else 1) + D m T (fun t => fl (t + 1)) i

theorem D_eq (hm : 1 ≤ m) : ∀ T fl i, D m T fl i = T + (m - 1) * cnt (fun t => fl t i) T := by
  intro T
  induction T with
  | zero => intros; simp [D, cnt]
  | succ T ih =>
    intro fl i
    simp only [D, cnt, ih, Nat.mul_add]
    split <;> simp <;> omega

theorem D_le (hm : 1 ≤ m) : ∀ T fl i, D m T fl i ≤ T * m := by
  intro T
  induction T with
  | zero => intros; simp [D]
  | succ T ih =>
    intro fl i
    have := ih (fun t => fl (t + 1)) i
    simp only [D, Nat.succ_mul]; split <;> omega

theorem sub_zero' (cs : List (Nat × Nat)) : sub (fun _ => 0) cs = cs := by
  induction cs with
  | nil => rfl
  | cons p t ih => obtain ⟨c, b⟩ := p; simp only [sub, ih, Nat.sub_zero]

/-- one pass of the top card `x`, standing at position `|Q|` among the fillers -/
theorem one_pass (hm : 2 ≤ m) (Q F : List Nat) (x k : Nat) (cs : List (Nat × Nat)) (f : Nat → Bool)
    (hsp : Spaced (m + m) Q.length (Q.length + F.length + 1) cs)
    (hx : ∀ y ∈ Q ++ F, y < x) (hb : ∀ b ∈ cs.map Prod.snd, ∀ y ∈ Q ++ x :: F, b < y)
    (hr : cnt f cs.length < m) (hk : F.length + cs.length = m * k + cnt f cs.length) :
    ∃ N, Perf m N (st 0 (Q ++ x :: F) cs) (st 0 (Q ++ F) (sub (fun i => if f i then m else 1) cs) ++ [x]) := by
  have h1 := hsp.hd_le
  have e1 : st 0 (Q ++ x :: F) cs = Q ++ x :: st Q.length F (sub (fun _ => 1) cs) := by
    have h2 := st_pre (Q ++ [x]) F 0 (Q.length + F.length + 1) cs (.inr (by simp; omega))
    rw [show Q ++ x :: F = Q ++ [x] ++ F by simp, h2]
    have h3 := st_shift (e := Q.length + F.length + 1) F Q.length cs
      (by
        cases cs with
        | nil => simp only [Spaced] at hsp ⊢; omega
        | cons p t => exact ⟨by have := hsp.1; omega, hsp.2.mono (by omega) (Nat.le_refl _)⟩)
    rw [show 0 + (Q ++ [x]).length = Q.length + 1 by simp, h3]; simp
  have h4 : Spaced m Q.length (Q.length + F.length) (sub (fun _ => 1) cs) :=
    Spaced.sub (d0 := m) hsp (Nat.le_refl _) (by omega) _ (fun _ => by omega)
  have h5 := h4.hd_le
  obtain ⟨N, hp⟩ := pass_low hm x (sub (fun _ => 1) cs) f 0 k Q F
    (by rw [Nat.zero_add]; exact h4.mono (Nat.le_refl _) (by omega)) (by rw [Nat.zero_add]; omega) hx
    (by rw [sub_snd]; intro b hb' y hy; exact hb b hb' y (by simp at hy ⊢; rcases hy with h | h <;> simp [h]))
    (by rw [sub_snd]; intro b hb'; exact hb b hb' x (by simp)) (by rw [sub_length]; exact hr)
    (by rw [sub_length]; exact hk)
  refine ⟨N, hp.cast rfl (by rw [e1, Nat.zero_add]) ?_⟩
  have e2 : (fun i => 1 + lower m f i) = (fun i => if f i then m else 1) := by
    funext i; unfold lower; split <;> omega
  rw [sub_sub, e2]

/-- consequence of one pass for waste-free sorting -/
theorem one_step (hm : 2 ≤ m) (Q F : List Nat) (x : Nat) (cs : List (Nat × Nat)) (f : Nat → Bool)
    (hsp : Spaced (m + m) Q.length (Q.length + F.length + 1) cs)
    (hx : ∀ y ∈ Q ++ F, y < x) (hb : ∀ b ∈ cs.map Prod.snd, ∀ y ∈ Q ++ x :: F, b < y)
    (hk : cnt f cs.length = (F.length + cs.length) % m) :
    (SP m (st 0 (Q ++ F) (sub (fun i => if f i then m else 1) cs)) → SP m (st 0 (Q ++ x :: F) cs)) ∧
    (m ∣ inv (st 0 (Q ++ x :: F) cs) → m ∣ inv (st 0 (Q ++ F) (sub (fun i => if f i then m else 1) cs))) := by
  have hmo := Nat.mod_lt (F.length + cs.length) (show m > 0 by omega)
  have hdm := Nat.div_add_mod (F.length + cs.length) m
  obtain ⟨N, hp⟩ := one_pass hm Q F x ((F.length + cs.length) / m) cs f hsp hx hb (by omega) (by omega)
  have top : ∀ y ∈ st 0 (Q ++ F) (sub (fun i => if f i then m else 1) cs), y < x := by
    intro y hy
    have := (st_perm _ _ _).mem_iff.1 hy
    rw [sub_snd] at this
    rcases List.mem_append.1 this with h | h
    · exact hx y h
    · exact hb y h x (by simp)
  refine ⟨fun h => SP.pre hp (SP.concat top h), fun h => ?_⟩
  have h6 := hp.2
  rw [inv_concat_top top] at h6
  rw [← h6] at h
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right m N)).2 h

/-- The cards of `A` go to the end, one after the other. -/
theorem runA (hm : 2 ≤ m) (g : Nat) (hg : m ≤ g) (Z : List Nat) : ∀ (n : Nat) (A : List Nat) (cs : List (Nat × Nat)),
    A.length = n → (A ++ Z).Nodup → (∀ a ∈ A, ∀ z ∈ Z, z < a) → m ≤ cs.length →
    Spaced (g + n * m) n (n + Z.length) cs → (∀ b ∈ cs.map Prod.snd, ∀ y ∈ A ++ Z, b < y) →
    ∃ cs', Spaced g 0 Z.length cs' ∧ cs'.length = cs.length ∧ cs'.map Prod.snd = cs.map Prod.snd ∧
      (SP m (st 0 Z cs') → SP m (st 0 (A ++ Z) cs)) ∧ (m ∣ inv (st 0 (A ++ Z) cs) → m ∣ inv (st 0 Z cs')) := by
  intro n
  induction n with
  | zero =>
    intro A cs hA _ _ _ hsp _
    have : A = [] := List.length_eq_zero_iff.1 hA
    subst this
    exact ⟨cs, by simpa using hsp, rfl, rfl, by simp, by simp⟩
  | succ n ih =>
    intro A cs hA hn hAZ hcs hsp hb
    rw [Nat.succ_mul] at hsp
    obtain ⟨P, x, S, rfl, hP, hS⟩ := max_split A (by intro h; subst h; simp at hA) (List.nodup_append.1 hn).1
    simp only [List.length_append, List.length_cons] at hA
    have e1 : P ++ x :: S ++ Z = P ++ x :: (S ++ Z) := by simp
    have e2 : P ++ S ++ Z = P ++ (S ++ Z) := by simp
    have hmo := Nat.mod_lt ((S ++ Z).length + cs.length) (show m > 0 by omega)
    have h1 := one_step hm P (S ++ Z) x cs (fun i => decide (i < ((S ++ Z).length + cs.length) % m))
      (by rw [show P.length + (S ++ Z).length + 1 = n + 1 + Z.length by simp; omega]
          exact hsp.mono (by omega) (by omega))
      (by
        intro y hy
        simp only [List.mem_append] at hy
        rcases hy with h | h | h
        · exact hP y h
        · exact hS y h
        · exact hAZ x (by simp) y h)
      (by rw [← e1]; exact hb) (cnt_lt _ _ (by omega))
    obtain ⟨cs', h2, h3, h4, h5, h6⟩ := ih (P ++ S)
      (sub (fun i => if decide (i < ((S ++ Z).length + cs.length) % m) then m else 1) cs) (by simp; omega)
      (by rw [e1] at hn; rw [e2]; exact List.Sublist.nodup (by simp) hn)
      (by intro a ha z hz; exact hAZ a (by simp at ha ⊢; rcases ha with h | h <;> simp [h]) z hz)
      (by rw [sub_length]; exact hcs)
      (by
        rw [show n + Z.length = n + 1 + Z.length - 1 by omega]
        exact Spaced.sub (d0 := m) (by rw [Nat.add_assoc]; exact hsp) (by omega) (by omega) _
          (fun i => by split <;> omega))
      (by rw [sub_snd]; intro b hb' y hy
          exact hb b hb' y (by simp at hy ⊢; rcases hy with h | h | h <;> simp [h]))
    refine ⟨cs', h2, by rw [h3, sub_length], by rw [h4, sub_snd], ?_, ?_⟩
    · intro h; rw [e1]; have := h5 h; rw [e2] at this; exact h1.1 this
    · intro h; rw [e1] at h; have := h1.2 h; rw [← e2] at this; exact h6 this

/-- **`T` passes.**  The first `T` cards of the decreasing list `Z` go to the end. -/
theorem run (hm : 2 ≤ m) : ∀ (T : Nat) (Z : List Nat) (cs : List (Nat × Nat)) (fl : Nat → Nat → Bool) (K : Nat),
    Z.Pairwise (· > ·) → Spaced (m + T * m) 0 Z.length cs → (∀ b ∈ cs.map Prod.snd, ∀ y ∈ Z, b < y) →
    K + 1 = Z.length + cs.length → (∀ t, cnt (fl t) cs.length = (K - t) % m) →
    (SP m (st 0 (Z.drop T) (sub (D m T fl) cs)) → SP m (st 0 Z cs)) ∧
    (m ∣ inv (st 0 Z cs) → m ∣ inv (st 0 (Z.drop T) (sub (D m T fl) cs))) := by
  intro T
  induction T with
  | zero =>
    intro Z cs fl K _ _ _ _ _
    have e : D m 0 fl = fun _ => 0 := rfl
    rw [e, sub_zero']; simp
  | succ T ih =>
    intro Z cs fl K hZ hsp hb hK hfl
    have hlen := hsp.len_le
    rw [Nat.succ_mul] at hsp hlen
    obtain ⟨x, Z', rfl⟩ := split_cons Z (by omega)
    rw [List.pairwise_cons] at hZ
    rw [List.length_cons] at hsp hK hlen
    have f0 := hfl 0
    have h1 := one_step hm [] Z' x cs (fl 0) (by simpa using hsp.mono (by omega) (Nat.le_refl _)) hZ.1 hb
      (by rw [f0]; congr 1; omega)
    have key := ih Z' (sub (fun i => if fl 0 i then m else 1) cs) (fun t => fl (t + 1)) (K - 1) hZ.2
      (by
        rw [show Z'.length = Z'.length + 1 - 1 by omega]
        exact Spaced.sub (d0 := m) (by rw [Nat.add_assoc]; exact hsp) (Nat.le_refl _) (by omega) _
          (fun i => by split <;> omega))
      (by rw [sub_snd]; intro b hb' y hy; exact hb b hb' y (by simp [hy]))
      (by rw [sub_length]; omega)
      (fun t => by rw [sub_length, hfl (t + 1)]; congr 1; omega)
    rw [sub_sub] at key
    exact ⟨fun h => h1.1 (key.1 h), fun h => key.2 (h1.2 h)⟩

/-! ## Spreading the low cards -/

def mkc (g e : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | b :: bs => (e - g * (bs.length + 1), b) :: mkc g e bs

theorem mkc_snd (g e : Nat) (bs : List Nat) : (mkc g e bs).map Prod.snd = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [mkc, List.map_cons, ih]

theorem mkc_spaced (g e : Nat) : ∀ (bs : List Nat) (o : Nat), o + g * (bs.length + 1) ≤ e → Spaced g o e (mkc g e bs) := by
  intro bs
  induction bs with
  | nil => intro o h; simpa [mkc, Spaced] using h
  | cons b bs ih =>
    intro o h
    simp only [List.length_cons] at h
    rw [Nat.mul_succ] at h
    exact ⟨by omega, ih _ (by omega)⟩

theorem spread (g : Nat) : ∀ (bs F : List Nat) (o : Nat), m * g * bs.length ≤ F.length →
    (∀ b ∈ bs, ∀ y ∈ F, b < y) → ∃ N, Perf m N (F ++ bs) (st o F (mkc (m * g) (o + F.length) bs)) := by
  intro bs
  induction bs with
  | nil => intro F o _ _; exact ⟨0, (Perf.refl F).cast rfl (by simp) (by simp [mkc, st])⟩
  | cons b bs ih =>
    intro F o h hb
    simp only [List.length_cons] at h
    obtain ⟨F1, F2, rfl, hF⟩ := split_last F (m * g * (bs.length + 1)) h
    rw [Nat.mul_succ] at h
    have hF' := hF
    rw [Nat.mul_succ] at hF'
    obtain ⟨N, hp⟩ := ih F2 (o + F1.length) (by omega) (fun b' h' y hy => hb b' (by simp [h']) y (by simp [hy]))
    have j := (perf_jL (m := m) b (g * (bs.length + 1)) F2 (by rw [hF, Nat.mul_assoc])
      (fun y hy => hb b (by simp) y (by simp [hy]))).ctx F1 bs
    have j2 := hp.ctx (F1 ++ [b]) []
    refine ⟨_, ((j.to (b := F1 ++ [b] ++ (F2 ++ bs) ++ []) (by simp)).trans j2).cast rfl (by simp) ?_⟩
    simp only [mkc, st]
    have e1 : o + (F1 ++ F2).length - m * g * (bs.length + 1) = o + F1.length := by rw [List.length_append]; omega
    rw [e1, show o + F1.length - o = F1.length by omega, List.take_left, List.drop_left, List.length_append,
      Nat.add_assoc]
    simp

/-- residue arithmetic for the final positions -/
theorem residue (_ : 2 ≤ m) (e T c v : Nat) (h : v + (T + (m - 1) * c) = e) (hc : c % m = (T + (m - 1) * e) % m) :
    m ∣ v := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at *
  have h1 : ((n + 1 : Nat) : Int) ∣ (c : Int) - ((T : Int) + n * e) := by
    have := Int.emod_emod_of_dvd
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact_mod_cast hc
  obtain ⟨q, hq⟩ := h1
  have h2 : (v : Int) = e - T - n * c := by
    have : ((v + (T + n * c) : Nat) : Int) = e := by rw [h]
    push_cast at this; omega
  have h3 : (v : Int) = ((n + 1 : Nat) : Int) * ((1 - n) * e - T - n * q) := by
    have h4 : (c : Int) = (T : Int) + n * e + ((n + 1 : Nat) : Int) * q := by omega
    rw [h2, h4]; push_cast; grind
  exact Int.natCast_dvd_natCast.1 ⟨_, h3⟩

theorem dvd_tri (q : Nat) : m ∣ tri (2 * m * q) := by
  have h := two_tri (2 * m * q)
  refine ⟨q * (2 * m * q) - q, ?_⟩
  have e1 : 2 * m * q * (2 * m * q) = 2 * (m * (q * (2 * m * q))) := by
    rw [Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.mul_assoc m]
  have e2 : 2 * m * q = 2 * (m * q) := Nat.mul_assoc _ _ _
  rw [Nat.mul_sub]; omega

/-- **Near reversals, divisible case.** -/
theorem near0 (hm : 2 ≤ m) (c : Nat) : ∃ s, ∀ A Z B : List Nat, A.length + B.length ≤ c → s ≤ Z.length →
    Clean A Z B → (A ++ Z ++ B).Nodup → m ∣ inv (A ++ Z ++ B) → SP m (A ++ Z ++ B) := by
  let T0 := m * (m * (m + c)) + c + 2 * m
  let g := 1 + T0
  refine ⟨m + m * g * (m + c + 1) + c + T0, ?_⟩
  intro A Z B hc hs hcl hn hd
  have hT0 : T0 = m * (m * (m + c)) + c + 2 * m := rfl
  have hg : g = 1 + T0 := rfl
  clear_value T0 g
  obtain ⟨Z', H, rfl, hH⟩ := split_last Z m (by omega)
  rw [List.length_append] at hs
  have hdec := List.pairwise_append.1 hcl.dec
  let bs := H ++ B
  have hbs : bs.length = m + B.length := by simp [bs, hH]
  have hlow : ∀ b ∈ bs, ∀ y ∈ A ++ Z', b < y := by
    intro b hb y hy
    rcases List.mem_append.1 hb with hb | hb <;> rcases List.mem_append.1 hy with hy | hy
    · exact hcl.lt y hy b (by simp [hb])
    · exact hdec.2.2 y hy b hb
    · obtain ⟨w, hw⟩ : ∃ w, w ∈ H := by
        obtain ⟨w, t, rfl⟩ := split_cons H (by omega); exact ⟨w, by simp⟩
      exact Nat.lt_trans (hcl.gt w (by simp [hw]) b hb) (hcl.lt y hy w (by simp [hw]))
    · exact hcl.gt y (by simp [hy]) b hb
  have hl : A ++ (Z' ++ H) ++ B = (A ++ Z') ++ bs := by simp [bs]
  rw [hl] at hn hd ⊢
  have hgh : m * g * (bs.length + 1) ≤ m * g * (m + c + 1) := Nat.mul_le_mul_left _ (by omega)
  have hgg : m * g * (bs.length + 1) = m * g * bs.length + m * g := Nat.mul_succ _ _
  obtain ⟨N, hp⟩ := spread (m := m) g bs (A ++ Z') 0 (by simp; omega) hlow
  rw [Nat.zero_add] at hp
  have hsp := mkc_spaced (m * g) (A ++ Z').length bs A.length (by simp; omega)
  have hsnd := mkc_snd (m * g) (A ++ Z').length bs
  have hclen : (mkc (m * g) (A ++ Z').length bs).length = bs.length := by
    have := congrArg List.length hsnd; simpa using this
  generalize hcs : mkc (m * g) (A ++ Z').length bs = cs0 at *
  refine SP.pre hp ?_
  have hd1 : m ∣ inv (st 0 (A ++ Z') cs0) := by
    rw [← hp.2] at hd
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right m N)).2 hd
  -- number of passes
  let T1 := m * (m * bs.length)
  have hT1 : T1 ≤ m * (m * (m + c)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hT1' : T1 = m * (m * bs.length) := rfl
  clear_value T1
  have hdm := Nat.div_add_mod (Z'.length - T1) (2 * m)
  have hmo := Nat.mod_lt (Z'.length - T1) (show 2 * m > 0 by omega)
  generalize (Z'.length - T1) / (2 * m) = q at *
  generalize (Z'.length - T1) % (2 * m) = r at *
  have hT : T1 + A.length + r ≤ T0 := by omega
  let T := T1 + r
  have hTdef : T = T1 + r := rfl
  clear_value T
  have hTm : m + T * m + A.length * m ≤ m * g := by
    have h1 : (T + A.length) * m ≤ T0 * m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at h1
    rw [hg, Nat.mul_add, Nat.mul_one, Nat.mul_comm m T0]; omega
  have hAZ : ∀ a ∈ A, ∀ z ∈ Z', z < a := fun a ha z hz => hcl.lt a ha z (by simp [hz])
  obtain ⟨cs, hsp', hcl2, hsnd2, hA1, hA2⟩ := runA hm (m + T * m) (by omega) Z' A.length A cs0 rfl
    (List.nodup_append.1 hn).1 hAZ (by omega) (by rw [← List.length_append]; exact hsp.mono hTm (Nat.le_refl _))
    (by rw [hsnd]; exact hlow)
  refine hA1 ?_
  have hd1 := hA2 hd1
  have hclen : cs.length = bs.length := by omega
  rw [hsnd] at hsnd2
  obtain ⟨fl, hf1, hf2⟩ := flags hm bs.length T (Z'.length + bs.length - 1) (by omega) (by omega)
    (by omega) (fun i => T + (m - 1) * ev [] cs i)
  have hR := run hm T Z' cs fl (Z'.length + bs.length - 1) hdec.1 hsp'
    (by rw [hsnd2]; exact fun b hb y hy => hlow b hb y (by simp [hy])) (by omega) (fun t => by rw [hclen]; exact hf1 t)
  refine hR.1 ?_
  have hd2 := hR.2 hd1
  have hFl : (Z'.drop T).length = 2 * m * q := by rw [List.length_drop]; omega
  have hFd : (Z'.drop T).Pairwise (· > ·) := hdec.1.sublist (List.drop_sublist _ _)
  have hFm : ∀ y ∈ Z'.drop T, y ∈ A ++ Z' := fun y hy => by simp [List.mem_of_mem_drop hy]
  generalize hF : Z'.drop T = F at *
  have hDle : ∀ i, D m T fl i ≤ T * m := D_le (by omega) T fl
  -- the spacing of the final positions
  have hsF : Spaced 0 0 F.length (sub (D m T fl) cs) := by
    have gen : ∀ (cs : List (Nat × Nat)) (o o' : Nat) (d : Nat → Nat), Spaced (m + T * m) o (Z'.length) cs →
        o' ≤ o → (∀ i, d i ≤ T * m) → Spaced 0 o' F.length (sub d cs) := by
      intro cs
      induction cs with
      | nil =>
        intro o o' d h h1 _
        simp only [sub, Spaced] at h ⊢
        have : T ≤ T * m := Nat.le_mul_of_pos_right _ (by omega)
        have h2 : F.length = Z'.length - T := by rw [← hF, List.length_drop]
        omega
      | cons p t ih =>
        intro o o' d h h1 h2
        obtain ⟨c, b⟩ := p
        have h3 := h.1
        have h4 := h2 0
        exact ⟨by omega, ih c _ _ h.2 (by omega) (fun i => h2 (i + 1))⟩
    exact gen cs _ 0 _ hsp' (Nat.zero_le _) hDle
  have hbF : ∀ b ∈ (sub (D m T fl) cs).map Prod.snd, ∀ f ∈ F, b < f := by
    rw [sub_snd, hsnd2]; exact fun b hb f hf => hlow b hb f (hFm f hf)
  -- columns `1, 2, ...` are right by the choice of the flags
  have hev : ∀ i, 1 ≤ i → i < (sub (D m T fl) cs).length → m ∣ ev [] (sub (D m T fl) cs) i := by
    intro i hi1 hi2
    rw [sub_length] at hi2
    have h1 := ev_sub [] cs (D m T fl) i hsp' (fun i => by have := hDle i; omega) hi2
    rw [D_eq (by omega)] at h1
    exact residue hm _ T _ _ h1 (hf2 i hi1 (by omega))
  -- column `0` is right by counting inversions
  have hev0 : m ∣ ev [] (sub (D m T fl) cs) 0 := by
    have h1 := inv_st 0 F (sub (D m T fl) cs) hsF (by omega) hbF
    have h2 := sumE_eq [] (sub (D m T fl) cs)
    have h3 : cross [] ((sub (D m T fl) cs).map Prod.snd) = 0 := rfl
    have h4 : inv F = tri (2 * m * q) := by rw [inv_dec hFd, hFl]
    have h5 : inv (st 0 F (sub (D m T fl) cs)) = tri (2 * m * q) + sumE [] (sub (D m T fl) cs) := by omega
    rw [h5] at hd2
    have h6 := (Nat.dvd_add_iff_right (dvd_tri (m := m) q)).2 hd2
    revert h6 hev
    generalize sub (D m T fl) cs = cs'
    intro h7 h6
    cases cs' with
    | nil => exact Nat.dvd_zero _
    | cons p t =>
      obtain ⟨c, b⟩ := p
      exact (Nat.dvd_add_iff_left (sumE_dvd (m := m) [b] t (fun i hi => h7 (i + 1) (by omega) (by simpa using hi)))).2 h6
  have := exit (m := m) F rfl (SP.dec (by omega) q F hFl hFd) (sub (D m T fl) cs) [] [] (List.Perm.refl _) rfl
    (by simp) hbF hsF (fun i hi => by
      cases i with
      | zero => exact hev0
      | succ i => exact hev (i + 1) (by omega) hi)
  simpa using this

/-- small cards jump over a block of `m` larger ones -/
theorem small_pass (Y : List Nat) (hY : Y.length = m) : ∀ X : List Nat, (∀ x ∈ X, ∀ y ∈ Y, x < y) →
    Perf m X.length (Y ++ X) (X ++ Y) := by
  intro X
  induction X with
  | nil => intro _; simpa using Perf.refl (m := m) Y
  | cons x X ih =>
    intro h
    have s1 := (perf_jL (m := m) x 1 Y (by omega) (h x (by simp))).ctx [] X
    have s2 := (ih (fun z hz => h z (by simp [hz]))).ctx [x] []
    exact ((s1.to (b := [x] ++ (Y ++ X) ++ []) (by simp)).trans s2).cast (by simp; omega) (by simp) (by simp)

theorem above_all (x : Nat) (l : List Nat) (h : ∀ y ∈ l, x < y) : above x l = l.length := by
  have h1 := below_add_above x l (fun h' => Nat.lt_irrefl _ (h x h'))
  have h2 := below_none x l (fun y hy => Nat.le_of_lt (h y hy))
  omega

/-- **Near reversals.**  One move with exactly `j` wrong crossings repairs the residue. -/
theorem near1 (hm : 2 ≤ m) (c : Nat) : ∃ s, ∀ A Z B : List Nat, A.length + B.length ≤ c → s ≤ Z.length →
    Clean A Z B → (A ++ Z ++ B).Nodup → ∀ j, j < m → m ∣ inv (A ++ Z ++ B) + 2 * j →
    ∃ N, Sorts m N (A ++ Z ++ B) ∧ m * N = inv (A ++ Z ++ B) + 2 * j := by
  obtain ⟨s, hs⟩ := near0 hm (c + 2 * m)
  refine ⟨s + 2 * m, ?_⟩
  intro A Z B hc hz hcl hn j hj hd
  by_cases hj0 : j = 0
  · subst hj0
    exact hs A Z B (by omega) (by omega) hcl hn hd
  obtain ⟨Y, Z1, rfl, hY⟩ := split_at Z m (by omega)
  rw [List.length_append] at hz
  obtain ⟨X, Z2, rfl, hX⟩ := split_at Z1 j (by omega)
  obtain ⟨Y1, Y', rfl, hY1⟩ := split_at Y (m - j) (by omega)
  simp only [List.length_append] at hY hz
  obtain ⟨y, Y2, rfl⟩ := split_cons Y' (by omega)
  simp only [List.length_cons] at hY hz
  have d1 := List.pairwise_append.1 hcl.dec
  have d2 := List.pairwise_append.1 d1.1
  have d3 := List.pairwise_append.1 d1.2.1
  have hyX : ∀ x ∈ X, x < y := fun x hx => d1.2.2 y (by simp) x (by simp [hx])
  have hyY : ∀ x ∈ Y1, y < x := fun x hx => d2.2.2 x hx y (by simp)
  have s1 := (small_pass (m := m) (Y1 ++ y :: Y2) (by simp; omega) X
    (fun x hx z hz => d1.2.2 z hz x (by simp [hx]))).ctx A (Z2 ++ B)
  have s2 := Reach.one (m := m) (Move.right A (Y2 ++ Z2 ++ B) (X ++ Y1) y (by simp; omega))
  have i2 := inv_ctx A (Y2 ++ Z2 ++ B) (List.perm_append_singleton y (X ++ Y1))
  have i3 : inv (X ++ Y1 ++ [y]) = inv (X ++ Y1) + (m - j) := by
    rw [inv_append, cross_single, above_append, above_none y X (fun z hz => Nat.le_of_lt (hyX z hz)),
      above_all y Y1 hyY]; simp [inv, below]; omega
  have i4 : inv (y :: (X ++ Y1)) = inv (X ++ Y1) + j := by
    rw [inv, below_append, below_all y X hyX, below_none y Y1 (fun z hz => Nat.le_of_lt (hyY z hz))]; omega
  have i1 := s1.2
  have e1 : A ++ (X ++ (Y1 ++ y :: Y2)) ++ (Z2 ++ B) = A ++ (X ++ Y1 ++ [y]) ++ (Y2 ++ Z2 ++ B) := by simp
  have e2 : A ++ (y :: (X ++ Y1)) ++ (Y2 ++ Z2 ++ B) = (A ++ (y :: (X ++ Y1)) ++ Y2) ++ Z2 ++ B := by simp
  have e0 : A ++ (Y1 ++ y :: Y2 ++ X) ++ (Z2 ++ B) = A ++ (Y1 ++ y :: Y2 ++ (X ++ Z2)) ++ B := by simp
  have r := (s1.1.to e1).trans (s2.to e2)
  rw [e0] at r i1
  rw [e1] at i1
  rw [e2] at i2
  rw [hX] at r i1
  have hinv : inv ((A ++ (y :: (X ++ Y1)) ++ Y2) ++ Z2 ++ B) + m * (j + 1) =
      inv (A ++ (Y1 ++ y :: Y2 ++ (X ++ Z2)) ++ B) + 2 * j := by
    rw [Nat.mul_succ]; omega
  rw [← hinv] at hd
  obtain ⟨M, h1, h2⟩ := hs (A ++ (y :: (X ++ Y1)) ++ Y2) Z2 B (by simp; omega) (by omega)
    ⟨by
      intro a ha v hv
      simp only [List.mem_append, List.mem_cons] at ha
      rcases ha with (h | h | h | h) | h
      · exact hcl.lt a h v (by simp [hv])
      · subst h; exact d1.2.2 a (by simp) v (by simp [hv])
      · exact d3.2.2 a h v hv
      · exact d1.2.2 a (by simp [h]) v (by simp [hv])
      · exact d1.2.2 a (by simp [h]) v (by simp [hv]),
     fun v hv b hb => hcl.gt v (by simp [hv]) b hb, d3.2.1⟩ (r.perm.nodup hn)
    ((Nat.dvd_add_iff_left (Nat.dvd_mul_right m (j + 1))).2 hd)
  exact ⟨j + 1 + M, Sorts.pre r h1, by rw [Nat.mul_add]; omega⟩

end Win
