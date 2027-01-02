import Route
/-! # Upper bound -/
namespace Cyc

/-- `⌊n(n-1)/6⌋ + 1`. -/
def T (n : Nat) : Nat := n * (n - 1) / 6 + 1

/-- Every arrangement of the block `s, ..., s+n-1` can be sorted in at most `k` moves. -/
def Sorts (s n k : Nat) : Prop := ∀ l, l.Perm (List.range' s n) → Within k l (List.range' s n)

theorem map_add_range' (s n : Nat) : ∀ i, (List.range' i n).map (· + s) = List.range' (i + s) n := by
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    rw [List.range'_succ, List.range'_succ, List.map_cons, ih (i + 1), show i + 1 + s = i + s + 1 by omega]

/-- Sorting does not depend on the first value of the block. -/
theorem Sorts.shift {n k : Nat} (h : Sorts 0 n k) (s : Nat) : Sorts s n k := by
  intro l hl
  have e0 : (List.range' 0 n).map (· + s) = List.range' s n := by simpa using map_add_range' s n 0
  have hp : (l.map (· - s)).Perm (List.range' 0 n) := by
    have := hl.map (· - s)
    rw [← e0, List.map_map] at this
    simpa [Function.comp_def] using this
  have := (h _ hp).map (· + s)
  rw [e0, List.map_map] at this
  have e1 : l.map ((· + s) ∘ (· - s)) = l := by
    conv => rhs; rw [← List.map_id l]
    apply List.map_congr_left
    intro x hx
    have := List.mem_range'_1.1 (hl.mem_iff.1 hx)
    simp only [Function.comp_apply, id_eq]; omega
  rwa [e1] at this

/-- Once the lowest `lo` and the highest `hi` values are in place, only the middle block is left. -/
theorem finish {lo m hi j k : Nat} {l mid : List Nat} (hl : l.Perm (List.range' 0 (lo + m + hi)))
    (h : Within j l (List.range' 0 lo ++ mid ++ List.range' (lo + m) hi)) (hs : Sorts 0 m k) :
    Within (j + k) l (List.range' 0 (lo + m + hi)) := by
  have e : List.range' 0 (lo + m + hi) = List.range' 0 lo ++ List.range' lo m ++ List.range' (lo + m) hi := by
    have h1 := List.range'_append_1 (s := 0) (m := lo) (n := m)
    have h2 := List.range'_append_1 (s := 0) (m := lo + m) (n := hi)
    simp only [Nat.zero_add] at h1 h2
    rw [h1, h2]
  have hp := (h.perm.symm.trans hl)
  rw [e] at hp
  have hmid := (List.perm_append_left_iff _).1 ((List.perm_append_right_iff _).1 hp)
  rw [e]
  exact h.trans ((hs.shift lo mid hmid).append _ _)

/-! ## Bases, by certificate -/

/-- The values below `lo` and the top `hi` values are in place after `k` moves of `w`. -/
def gPart (k lo hi n w : Nat) (q : PL) : Bool :=
  (run k w q).take lo == (List.range' 0 lo).map some &&
  (run k w q).drop (n - hi) == (List.range' (n - hi) hi).map some

def gFull (k n w : Nat) (q : PL) : Bool := run k w q == (List.range' 0 n).map some

def g7 (w : Nat) (q : PL) : Bool := gPart 2 0 1 7 w q || gPart 2 1 0 7 w q || gFull 8 7 w q

def g8 (w : Nat) (q : PL) : Bool :=
  gPart 4 0 2 8 w q || gPart 4 1 1 8 w q || gPart 4 2 0 8 w q || gFull 10 8 w q

/-- `[n-1, n-2, n-3, _, ..., _, 2, 1, 0]` with `m` blanks, `n = m + 6`. -/
def worst (m : Nat) : PL :=
  [some (m + 5), some (m + 4), some (m + 3)] ++ List.replicate m none ++ [some 2, some 1, some 0]

theorem check6 : (chk (gFull 6 6) [5, 4, 3, 2, 1, 0] (List.replicate 6 none) c6).isSome = true := by
  decide +kernel
theorem check7 : (chk g7 [6, 0, 5, 1, 4, 3, 2] (List.replicate 7 none) c7).isSome = true := by
  decide +kernel
theorem check8 : (chk g8 [7, 0, 6, 1, 5, 4, 3, 2] (List.replicate 8 none) c8).isSome = true := by
  decide +kernel
theorem check9 : (chk (gFull 13 9) [3, 4, 5] (worst 3) c9).isSome = true := by decide +kernel
theorem check10 : (chk (gFull 16 10) [3, 4, 5, 6] (worst 4) c10).isSome = true := by decide +kernel
theorem check11 : (chk (gFull 19 11) [3, 4, 5, 6, 7] (worst 5) c11).isSome = true := by decide +kernel

theorem gFull_sound {k n w : Nat} {q : PL} {l : List Nat} (h : gFull k n w q = true) (hq : Fits q l) :
    Within k l (List.range' 0 n) := by
  have := run_fits k w hq
  rw [eq_of_beq h] at this
  rw [← this.all_known]
  exact run_within k w l

theorem gPart_sound {k lo m hi w : Nat} {q : PL} {l : List Nat} (h : gPart k lo hi (lo + m + hi) w q = true)
    (hq : Fits q l) : ∃ mid, Within k l (List.range' 0 lo ++ mid ++ List.range' (lo + m) hi) := by
  unfold gPart at h
  rw [Bool.and_eq_true, Nat.add_sub_cancel] at h
  have h1 := (run_fits k w hq).take lo
  have h2 := (run_fits k w hq).drop (lo + m)
  rw [eq_of_beq h.1] at h1; rw [eq_of_beq h.2] at h2
  refine ⟨((run k w l).drop lo).take m, ?_⟩
  rw [← h1.all_known, ← h2.all_known, List.append_assoc, ← List.drop_drop, List.take_append_drop,
    List.take_append_drop]
  exact run_within k w l

theorem use_chk {G : Nat → PL → Bool} {ts : List Nat} {p : PL} {s : List Nat} (n : Nat)
    (h : (chk G ts p s).isSome = true) (hts : ∀ t ∈ ts, t < n) {l : List Nat}
    (hl : l.Perm (List.range' 0 n)) (hp : Fits p l) : ∃ w q, G w q = true ∧ Fits q l := by
  obtain ⟨s', hs⟩ := Option.isSome_iff_exists.1 h
  exact chk_sound _ _ _ _ _ hs l hp
    (fun t ht => hl.mem_iff.2 (List.mem_range'_1.2 ⟨Nat.zero_le _, by simpa using hts t ht⟩))

theorem blanks_of_perm {n : Nat} {l : List Nat} (hl : l.Perm (List.range' 0 n)) :
    Fits (List.replicate n none) l := by
  have := Fits.blanks l
  rwa [show l.length = n by simpa using hl.length_eq] at this

theorem sorts6 : Sorts 0 6 6 := by
  intro l hl
  obtain ⟨w, q, hg, hq⟩ := use_chk 6 check6 (by decide) hl (blanks_of_perm hl)
  exact gFull_sound hg hq

theorem sorts7 : Sorts 0 7 8 := by
  intro l hl
  obtain ⟨w, q, hg, hq⟩ := use_chk 7 check7 (by decide) hl (blanks_of_perm hl)
  simp only [g7, Bool.or_eq_true] at hg
  rcases hg with (h | h) | h
  · obtain ⟨mid, h⟩ := gPart_sound (lo := 0) (m := 6) (hi := 1) h hq
    exact finish (lo := 0) (m := 6) (hi := 1) hl h sorts6
  · obtain ⟨mid, h⟩ := gPart_sound (lo := 1) (m := 6) (hi := 0) h hq
    exact finish (lo := 1) (m := 6) (hi := 0) hl h sorts6
  · exact gFull_sound h hq

theorem sorts8 : Sorts 0 8 10 := by
  intro l hl
  obtain ⟨w, q, hg, hq⟩ := use_chk 8 check8 (by decide) hl (blanks_of_perm hl)
  simp only [g8, Bool.or_eq_true] at hg
  rcases hg with ((h | h) | h) | h
  · obtain ⟨mid, h⟩ := gPart_sound (lo := 0) (m := 6) (hi := 2) h hq
    exact finish (lo := 0) (m := 6) (hi := 2) hl h sorts6
  · obtain ⟨mid, h⟩ := gPart_sound (lo := 1) (m := 6) (hi := 1) h hq
    exact finish (lo := 1) (m := 6) (hi := 1) hl h sorts6
  · obtain ⟨mid, h⟩ := gPart_sound (lo := 2) (m := 6) (hi := 0) h hq
    exact finish (lo := 2) (m := 6) (hi := 0) hl h sorts6
  · exact gFull_sound h hq

/-! ## The doubly bad arrangements `[n-1, n-2, n-3, σ, 2, 1, 0]` -/

/-- A block of three moves past one entry per move. -/
theorem slide (x y z : Nat) (σ v : List Nat) : Within σ.length (x :: y :: z :: σ ++ v) (σ ++ x :: y :: z :: v) := by
  induction σ with
  | nil => exact Within.refl _ _
  | cons s σ ih =>
    have h1 := Within.one (Move.right [] (σ ++ v) x y z s)
    have h2 := ih.append [s] []
    simp only [List.append_nil, List.nil_append, List.cons_append] at h1 h2 ⊢
    exact (h1.trans h2).mono (by simp; omega)

theorem reverse6 (a b c d e f : Nat) : Within 5 [a, b, c, d, e, f] [f, e, d, c, b, a] :=
  run_within 5 33718432 [a, b, c, d, e, f]

theorem doubly_bad (a b c x y z : Nat) (σ : List Nat) :
    Within (2 * σ.length + 5) ([c, b, a] ++ σ ++ [z, y, x]) ([x, y, z] ++ σ ++ [a, b, c]) := by
  have h1 := slide c b a σ [z, y, x]
  have h2 := (reverse6 c b a z y x).append σ []
  have h3 := ((slide z y x σ.reverse []).reverse).append [] [a, b, c]
  simp only [List.append_nil, List.nil_append, List.cons_append, List.append_assoc, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h3 ⊢
  exact ((h1.trans h2).trans h3).mono (by omega)

theorem Fits.append {p p' : PL} {l l' : List Nat} (h : Fits p l) (h' : Fits p' l') : Fits (p ++ p') (l ++ l') := by
  induction h with
  | nil => exact h'
  | blank x _ ih => exact .blank x ih
  | known x _ ih => exact .known x ih

theorem worst_fits (σ : List Nat) :
    Fits (worst σ.length) ([σ.length + 5, σ.length + 4, σ.length + 3] ++ σ ++ [2, 1, 0]) :=
  ((Fits.known _ (.known _ (.known _ .nil))).append (Fits.blanks σ)).append
    (.known _ (.known _ (.known _ .nil)))

/-! ## The induction -/

theorem T_three (m : Nat) : T (m + 3) = T m + (m + 1) := by
  unfold T
  cases m with
  | zero => rfl
  | succ m =>
    rw [show m + 1 + 3 - 1 = m + 3 by omega, show m + 1 - 1 = m by omega]
    have : (m + 1 + 3) * (m + 3) = (m + 1) * m + 6 * (m + 2) := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    omega

theorem upper_sorts : ∀ n, 6 ≤ n → Sorts 0 n (T n) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases h6 : n = 6
    · subst h6; exact sorts6
    by_cases h7 : n = 7
    · subst h7; exact sorts7
    by_cases h8 : n = 8
    · subst h8; exact sorts8
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 + 3 := ⟨n - 9, by omega⟩
    intro l hl
    have hlen : l.length = m + 3 + 6 := by simpa using hl.length_eq
    have mem : ∀ t, t < m + 6 + 3 → t ∈ l := fun t ht =>
      hl.mem_iff.2 (List.mem_range'_1.2 ⟨Nat.zero_le _, by omega⟩)
    have IH := ih (m + 6) (by omega) (by omega)
    have eT := T_three (m + 6)
    -- try the top three
    rcases route (m + 6) (m + 7) (m + 8) (by omega) (by omega) (by omega) (m + 3) l hlen
      (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega)) with ⟨l', h⟩ | ⟨r, e1, _⟩
    · have := finish (lo := 0) (m := m + 6) (hi := 3) (mid := l') (by simpa using hl)
        (by simpa [List.range'_succ] using h) IH
      simp only [Nat.zero_add] at this
      exact this.mono (by omega)
    -- try the bottom three
    rcases route 2 1 0 (by omega) (by omega) (by omega) (m + 3) l.reverse (by simpa using hlen)
      (by simpa using mem 2 (by omega)) (by simpa using mem 1 (by omega)) (by simpa using mem 0 (by omega))
      with ⟨l', h⟩ | ⟨r', e2, _⟩
    · have h := h.reverse
      have := finish (l := l) (lo := 3) (m := m + 6) (hi := 0) (mid := l'.reverse) (j := m + 7)
        (by rw [show 3 + (m + 6) + 0 = m + 6 + 3 by omega]; exact hl)
        (by simpa [List.range'_succ] using h) IH
      rw [show 3 + (m + 6) + 0 = m + 6 + 3 by omega] at this
      exact this.mono (by omega)
    -- both fail
    obtain ⟨σ, hσ⟩ : ∃ σ, l = [m + 8, m + 7, m + 6] ++ σ ++ [2, 1, 0] := by
      have e3 : l = r'.reverse ++ [2, 1, 0] := by
        have := congrArg List.reverse e2
        simpa using this
      have hr : r'.reverse.length = m + 6 := by
        have := congrArg List.length e3
        simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
      match hh : r'.reverse, hr with
      | x :: y :: z :: σ, _ =>
        rw [hh, e1] at e3
        simp only [List.cons_append, List.cons.injEq] at e3
        obtain ⟨rfl, rfl, rfl, e3⟩ := e3
        exact ⟨σ, by rw [e1, e3]; simp⟩
    have hs : σ.length = m + 3 := by
      have := congrArg List.length hσ
      simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
    have hw := worst_fits σ
    rw [hs, show m + 3 + 5 = m + 8 by omega, show m + 3 + 4 = m + 7 by omega,
      show m + 3 + 3 = m + 6 by omega, ← hσ] at hw
    by_cases h0 : m = 0
    · subst h0
      obtain ⟨w, q, hg, hq⟩ := use_chk 9 check9 (by decide) hl hw
      exact gFull_sound hg hq
    by_cases h1 : m = 1
    · subst h1
      obtain ⟨w, q, hg, hq⟩ := use_chk 10 check10 (by decide) hl hw
      exact gFull_sound hg hq
    by_cases h2 : m = 2
    · subst h2
      obtain ⟨w, q, hg, hq⟩ := use_chk 11 check11 (by decide) hl hw
      exact gFull_sound hg hq
    have IH := ih (m + 3) (by omega) (by omega)
    have eT' : T (m + 6) = T (m + 3) + (m + 3 + 1) := T_three (m + 3)
    have hd := doubly_bad (m + 6) (m + 7) (m + 8) 0 1 2 σ
    rw [← hσ] at hd
    have := finish (l := l) (lo := 3) (m := m + 3) (hi := 3) (mid := σ)
      (by rw [show 3 + (m + 3) + 3 = m + 6 + 3 by omega]; exact hl)
      (by rw [show 3 + (m + 3) = m + 6 by omega]; simpa [List.range'_succ] using hd) IH
    rw [show 3 + (m + 3) + 3 = m + 6 + 3 by omega] at this
    exact this.mono (by rw [hs]; omega)

/-- **Upper bound.** -/
theorem upper (n : Nat) (h : 6 ≤ n) (l : List Nat) (hl : IsPerm n l) : Sortable n (n * (n - 1) / 6 + 1) l := by
  unfold IsPerm Sortable at *
  rw [List.range_eq_range'] at *
  exact upper_sorts n h l hl

end Cyc
