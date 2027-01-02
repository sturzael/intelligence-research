import discovery.representation.proofs.Horizon

/- A local gate is a fixed list of swaps on the offsets 0,...,g.
   A use of the entire gate counts as one instruction. A pair of large
   tests also certifies a smaller ring even when the two words together
   touch too many addresses to fit there. -/
namespace LocalGate
open RingTest (Word Op drift sites bounds Faithful wrap)
open RingTest.Op

abbrev Gate := List (Int × Int)

def Fits (g : Int) (gate : Gate) :=
  ∀ e ∈ gate, 0 ≤ e.1 ∧ e.1 ≤ g ∧ 0 ≤ e.2 ∧ e.2 ≤ g

def translate (k : Int) (gate : Gate) : Gate := gate.map fun e => (e.1+k, e.2+k)
def tape (gate : Gate) (w : Word) := (sites w).flatMap fun i => translate i gate

def run (f : Int → Int) : Gate → Int → Int
  | [], x => x
  | (a,b) :: t, x => run f t (RingTest.flip (f a) (f b) x)

def position (gate : Gate) (n : Int) (w : Word) (x : Int) :=
  (run (wrap n) (tape gate w) (x%n) - drift w) % n

def Agree (gate : Gate) (n : Int) (p q : Word) :=
  ∀ x, position gate n p x = position gate n q x

def Hit (t : Gate) (x : Int) := ∃ e ∈ t, x = e.1 ∨ x = e.2

variable {gate : Gate} {p q w : Word} {g m n x y : Int} {d : Nat}

private theorem origin (fit : Fits g gate) (hx : Hit (tape gate w) x) :
    ∃ i ∈ sites w, i ≤ x ∧ x ≤ i+g := by
  obtain ⟨_,he,side⟩ := hx
  obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp he
  obtain ⟨e,hm,rfl⟩ := List.mem_map.mp ht
  have h := fit e hm
  refine ⟨i,hi,?_⟩
  simp only at side
  omega

-- A common interval, centred using the final displacement.
private theorem band (fit : Fits g gate) (hw : w.length ≤ d)
    (hx : Hit (tape gate w) x) :
    drift w - d + 1 ≤ 2*x ∧ 2*x ≤ drift w + d - 1 + 2*g := by
  obtain ⟨i, hi, a, b⟩ := origin fit hx
  have := (bounds w).2.2 i hi
  have := List.length_pos_of_mem hi
  omega

-- A single word has a tighter span. With just one use, all offsets
-- share one cursor. With more uses there are at most d-2 turns.
private theorem span (fit : Fits g gate) (hw : w.length ≤ d) (hd : 2 ≤ d)
    (hx : Hit (tape gate w) x) (hy : Hit (tape gate w) y) :
    x - y ≤ (d : Int)+g-2 := by
  obtain ⟨i, hi, _, _⟩ := origin fit hx
  obtain ⟨j, hj, _, _⟩ := origin fit hy
  have := (bounds w).2.2 i hi
  have := (bounds w).2.2 j hj
  have := List.length_pos_of_mem hi
  by_cases one : (sites w).length = 1
  · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp one
    simp [ha] at hi hj
    omega
  · omega

private theorem stays (f : Int → Int) (t : Gate) (x : Int)
    (h : ∀ y, Hit t y → f y ≠ x) : run f t x = x := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨a,b⟩ := e
    have ha := h a ⟨(a,b), by simp, .inl rfl⟩
    have hb := h b ⟨(a,b), by simp, .inr rfl⟩
    rw [run, RingTest.flip, if_neg (Ne.symm ha), if_neg (Ne.symm hb)]
    apply ih
    rintro y ⟨e,he,side⟩
    exact h y ⟨e, List.mem_cons_of_mem _ he, side⟩

private theorem fixed_or_hit (t : Gate) (x : Int) :
    run id t x = x ∨ Hit t (run id t x) := by
  induction t generalizing x with
  | nil => exact .inl rfl
  | cons e t ih =>
    obtain ⟨a,b⟩ := e
    rw [run]
    rcases ih (RingTest.flip (id a) (id b) x) with e | ⟨pair,h,side⟩
    · rw [e]
      unfold RingTest.flip
      split
      · exact .inr ⟨(a,b),by simp,.inr rfl⟩
      · split
        · exact .inr ⟨(a,b),by simp,.inl rfl⟩
        · exact .inl rfl
    · exact .inr ⟨pair, List.mem_cons_of_mem _ h, side⟩

private theorem project {P : Int → Prop} (inj : Faithful P n)
    (t : Gate) (all : ∀ i, Hit t i → P i) (x : Int) (hx : P x) :
    run (wrap n) t (x%n) = (run id t x)%n := by
  induction t generalizing x with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨a,b⟩ := e
    have ha := all a ⟨(a,b),by simp,.inl rfl⟩
    have hb := all b ⟨(a,b),by simp,.inr rfl⟩
    have ht : ∀ z, Hit t z → P z := by
      rintro z ⟨e,he,side⟩
      exact all z ⟨e, List.mem_cons_of_mem _ he, side⟩
    have ea : x%n = a%n ↔ x = a := ⟨inj x a hx ha, by intro h; rw [h]⟩
    have eb : x%n = b%n ↔ x = b := ⟨inj x b hx hb, by intro h; rw [h]⟩
    simp only [run, RingTest.flip, wrap, id_eq, ea, eb]
    split
    · exact ih ht _ hb
    · split
      · exact ih ht _ ha
      · exact ih ht _ hx

-- Pick an untouched integer at or just beyond the right edge of the band.
-- At an occupied integral endpoint the next site works by the tighter span.
private theorem marker (fit : Fits g gate) (hw : w.length ≤ d) (hd : 2 ≤ d) :
    ∃ x : Int, drift w + d - 1 + 2*g ≤ 2*x ∧ 2*x ≤ drift w + d + 1 + 2*g ∧
      ∀ n : Int, (d : Int)+g ≤ n → ∀ y, Hit (tape gate w) y → y%n ≠ x%n := by
  let z := (drift w + d + 2*g)/2
  have hz : drift w + d - 1 + 2*g ≤ 2*z ∧ 2*z ≤ drift w + d + 2*g := by
    unfold z
    omega
  by_cases h : Hit (tape gate w) z
  · have := band fit hw h
    refine ⟨z+1, by omega, by omega, ?_⟩
    intro n hn y hy eq
    have := span fit hw hd h hy
    have := band fit hw hy
    have := Offset.close (by omega) (by omega) eq
    omega
  · refine ⟨z, hz.1, by omega, ?_⟩
    intro n hn y hy eq
    have := band fit hw hy
    have same := Offset.close (by omega) (by omega) eq
    exact h (same ▸ hy)

private theorem two_moduli {a b : Int}
    (pos : 0 < b-a) (small : b-a < 2*n)
    (h : a%n = b%n) (j : a%(n+1) = b%(n+1)) : False := by
  have h₀ := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h.symm
  have j₀ := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp j.symm
  have e : b-a = n := Offset.close (by omega) (by omega) (h₀.trans Int.emod_self.symm)
  have f : b-a = n+1 := Offset.close (by omega) (by omega) (j₀.trans Int.emod_self.symm)
  omega

-- At the marker for q a greater drift would put p strictly to the left
-- on the line. The difference is less than two whole turns on the ring.
private theorem drift_le (fit : Fits g gate) (hp : p.length ≤ d) (hq : q.length ≤ d)
    (hd : 2 ≤ d) (hg : 1 ≤ g) (hn : (d : Int)+g ≤ n)
    (h : Agree gate n p q) (j : Agree gate (n+1) p q) : drift p ≤ drift q := by
  by_cases bigger : drift p ≤ drift q
  · exact bigger
  obtain ⟨x, lo, hi, free⟩ := marker fit hq hd
  obtain ⟨lp,up,_⟩ := bounds p
  obtain ⟨lq,uq,_⟩ := bounds q
  let P := fun z => z = x ∨ Hit (tape gate p) z
  have width (u v : Int) (hu : P u) (hv : P v) : u-v < n := by
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · omega
    · have := band fit hp hv
      omega
    · have := band fit hp hu
      omega
    · have := span fit hp hd hu hv
      omega
  let y := run id (tape gate p) x
  have congr (m : Int) (hm : n ≤ m) (agree : Agree gate m p q) :
      (y - drift p)%m = (x - drift q)%m := by
    have inj : Faithful P m := by
      intro u v hu hv eq
      have := width u v hu hv
      have := width v u hv hu
      exact Offset.close (by omega) (by omega) eq
    have e := agree x
    unfold position at e
    rw [stays (wrap m) _ _ (free m (by omega)),
        project inj _ (fun _ hz => .inr hz) x (.inl rfl),
        Int.emod_sub_emod, Int.emod_sub_emod] at e
    exact e
  have gap : 0 < x - drift q - (y - drift p) ∧
      x - drift q - (y - drift p) < 2*n := by
    rcases fixed_or_hit (tape gate p) x with eq | hy
    · have : y = x := eq
      omega
    · have := band fit hp hy
      unfold y
      omega
  exact False.elim (two_moduli gap.1 gap.2 (congr n (by omega) h) (congr _ (by omega) j))

theorem same_drift (fit : Fits g gate) (hp : p.length ≤ d) (hq : q.length ≤ d)
    (hd : 2 ≤ d) (hg : 1 ≤ g) (hn : (d : Int)+g ≤ n)
    (h : Agree gate n p q) (j : Agree gate (n+1) p q) : drift p = drift q := by
  have := drift_le fit hp hq hd hg hn h j
  have := drift_le fit hq hp hd hg hn (fun x => (h x).symm) (fun x => (j x).symm)
  omega

private theorem on_line (fit : Fits g gate) (hp : p.length ≤ d) (hq : q.length ≤ d)
    (hn : (d : Int)+g ≤ n) (eq : drift p = drift q) (h : Agree gate n p q) :
    ∀ x, run id (tape gate p) x = run id (tape gate q) x := by
  let P := fun z => Hit (tape gate p) z ∨ Hit (tape gate q) z
  have box (z : Int) (hz : P z) :
      drift p - d + 1 ≤ 2*z ∧ 2*z ≤ drift p + d - 1 + 2*g := by
    rcases hz with hz | hz
    · exact band fit hp hz
    · rw [eq]
      exact band fit hq hz
  have inj : Faithful P n := by
    intro u v hu hv same
    have := box u hu
    have := box v hv
    exact Offset.close (by omega) (by omega) same
  intro x
  by_cases hx : P x
  · have e := h x
    unfold position at e
    rw [project inj _ (fun _ hz => .inl hz) x hx,
        project inj _ (fun _ hz => .inr hz) x hx,
        Int.emod_sub_emod, Int.emod_sub_emod, eq,
        Int.emod_eq_emod_iff_emod_sub_eq_zero, show ∀ a b c : Int, a-c-(b-c) = a-b by intros; omega,
        ← Int.emod_eq_emod_iff_emod_sub_eq_zero] at e
    apply inj _ _ _ _ e
    · rcases fixed_or_hit (tape gate p) x with a | a
      · rwa [a]
      · exact .inl a
    · rcases fixed_or_hit (tape gate q) x with a | a
      · rwa [a]
      · exact .inr a
  · rw [stays id (tape gate p) x (fun _ hy e => hx (.inl (e ▸ hy))),
        stays id (tape gate q) x (fun _ hy e => hx (.inr (e ▸ hy)))]

private theorem moved {t : Gate} (h : run id t x ≠ x) : Hit t x := by
  by_cases a : Hit t x
  · exact a
  · exact False.elim (h (stays id t x (fun _ hy e => a (e ▸ hy))))

private theorem unmoved (t : Gate) (inj : Faithful (Hit t) m)
    (h : ∀ y, y%m = x%m → run id t y = y) : run (wrap m) t (x%m) = x%m := by
  by_cases found : ∃ y, Hit t y ∧ y%m = x%m
  · obtain ⟨y,hy,same⟩ := found
    rw [← same, project inj _ (fun _ e => e) y hy, h y same]
  · exact stays (wrap m) t (x%m) (fun y hy eq => found ⟨y,hy,eq⟩)

-- At the target size the union of the two footprints need not embed.
-- The points moved on the line are common to both, so individual
-- injectivity is sufficient. Unmoved points cannot create a discrepancy.
private theorem descend {s t : Gate} (a : Faithful (Hit s) m) (b : Faithful (Hit t) m)
    (line : ∀ y, run id s y = run id t y) (x : Int) :
    run (wrap m) s (x%m) = run (wrap m) t (x%m) := by
  by_cases found : ∃ y, y%m = x%m ∧ run id s y ≠ y
  · obtain ⟨y,same,ne⟩ := found
    have ne' : run id t y ≠ y := by rwa [← line y]
    rw [← same, project a _ (fun _ e => e) y (moved ne),
        project b _ (fun _ e => e) y (moved ne'), line y]
  · have fixed (y : Int) (e : y%m = x%m) : run id s y = y := by
      by_cases c : run id s y = y
      · exact c
      · exact False.elim (found ⟨y,e,c⟩)
    rw [unmoved s a fixed, unmoved t b (fun y e => (line y).symm.trans (fixed y e))]

theorem transfer (fit : Fits g gate) (hp : p.length ≤ d) (hq : q.length ≤ d)
    (hd : 2 ≤ d) (hg : 1 ≤ g) (hn : (d : Int)+g ≤ n) (hm : (d : Int)+g-1 ≤ m)
    (h : Agree gate n p q) (j : Agree gate (n+1) p q) : Agree gate m p q := by
  have eq := same_drift fit hp hq hd hg hn h j
  have each (w : Word) (hw : w.length ≤ d) : Faithful (Hit (tape gate w)) m := by
    intro u v hu hv same
    have := span fit hw hd hu hv
    have := span fit hw hd hv hu
    exact Offset.close (by omega) (by omega) same
  intro x
  unfold position
  rw [eq, descend (each p hp) (each q hq) (on_line fit hp hq hn eq h) x]

theorem two_sizes (fit : Fits g gate) (hg : 1 ≤ g)
    (hp : (p.length : Int) ≤ g+2) (hq : (q.length : Int) ≤ g+2) :
    (∀ m, 2*g < m → Agree gate m p q) ↔
      Agree gate (2*g+2) p q ∧ Agree gate (2*g+3) p q := by
  constructor
  · exact fun a => ⟨a _ (by omega),a _ (by omega)⟩
  · rintro ⟨h,j⟩ m hm
    rw [show 2*g+3 = 2*g+2+1 by omega] at j
    exact transfer (d := g.toNat+2) fit (by omega) (by omega) (by omega) hg
      (by omega) (by omega) h j

-- No finite rings are needed when we can read the program.
theorem line_iff (fit : Fits g gate) (hg : 1 ≤ g)
    (hp : (p.length : Int) ≤ g+2) (hq : (q.length : Int) ≤ g+2) :
    (∀ m, 2*g < m → Agree gate m p q) ↔
      drift p = drift q ∧ ∀ x, run id (tape gate p) x = run id (tape gate q) x := by
  let d := g.toNat+2
  have pd : p.length ≤ d := by unfold d; omega
  have qd : q.length ≤ d := by unfold d; omega
  have dd : 2 ≤ d := by unfold d; omega
  constructor
  · intro h
    have hn : (d : Int)+g ≤ 2*g+2 := by unfold d; omega
    have eq := same_drift fit pd qd dd hg hn (h _ (by omega)) (h _ (by omega))
    exact ⟨eq,on_line fit pd qd hn eq (h _ (by omega))⟩
  · rintro ⟨eq,line⟩ m hm x
    have each (w : Word) (hw : w.length ≤ d) : Faithful (Hit (tape gate w)) m := by
      intro u v hu hv same
      have := span fit hw dd hu hv
      have := span fit hw dd hv hu
      unfold d at *
      exact Offset.close (by omega) (by omega) same
    unfold position
    rw [eq, descend (each p pd) (each q qd) line x]

-- A larger single test also suffices. At this size the label at -d
-- stays put on both tapes and reading its final index recovers the drift.
private theorem edge (fit : Fits g gate) (hw : w.length ≤ d)
    (hn : 2*(d : Int)+g ≤ n) :
    run (wrap n) (tape gate w) ((-(d : Int))%n) = (-(d : Int))%n := by
  apply stays
  intro y hy e
  have := band fit hw hy
  obtain ⟨_,_,_⟩ := bounds w
  unfold wrap at e
  have := Offset.close (by omega) (by omega) e
  omega

theorem one_size (fit : Fits g gate) (hg : 1 ≤ g)
    (hp : p.length ≤ d) (hq : q.length ≤ d) (hd : (d : Int) ≤ g+2)
    (hn : 2*(d : Int)+g ≤ n) (above : 2*g < n) :
    (∀ m, 2*g < m → Agree gate m p q) ↔ Agree gate n p q := by
  constructor
  · exact fun h => h _ above
  · intro h
    have e := h (-(d : Int))
    unfold position at e
    rw [edge fit hp hn,edge fit hq hn] at e
    obtain ⟨_,_,_⟩ := bounds p
    obtain ⟨_,_,_⟩ := bounds q
    have := Offset.close (by omega) (by omega) e
    have eq : drift p = drift q := by omega
    exact (line_iff fit hg (p := p) (q := q) (by omega) (by omega)).mpr
      ⟨eq,on_line fit hp hq (by omega) eq h⟩

-- Connect the tape to ordinary left-to-right updates of a label's index.
def step (gate : Gate) (n : Int) (x : Int) : Op → Int
  | L => (x-1)%n
  | R => (x+1)%n
  | S => run (wrap n) gate (x%n)

private theorem run_append (t u : Gate) (x : Int) (f : Int → Int) :
    run f (t ++ u) x = run f u (run f t x) := by
  induction t generalizing x with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨a,b⟩ := e
    simp only [List.cons_append, run, ih]

private theorem run_mod (t : Gate) (x n : Int) :
    run (wrap n) t (x%n) % n = run (wrap n) t (x%n) := by
  induction t generalizing x with
  | nil => exact Int.emod_emod _ _
  | cons e t ih =>
    obtain ⟨a,b⟩ := e
    rw [run]
    unfold RingTest.flip wrap
    split
    · exact ih b
    · split
      · exact ih a
      · exact ih x

private theorem run_translate (t : Gate) (x k n : Int) :
    run (wrap n) (translate k t) ((x+k)%n) =
      (run (wrap n) t (x%n) + k)%n := by
  induction t generalizing x with
  | nil => exact (Int.emod_add_emod _ _ _).symm
  | cons e t ih =>
    obtain ⟨a,b⟩ := e
    have eq (z : Int) : (x+k)%n = (z+k)%n ↔ x%n = z%n := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero,
          show x+k-(z+k) = x-z by omega]
    simp only [translate, List.map_cons, run, RingTest.flip, wrap, eq]
    split
    · exact ih b
    · split
      · exact ih a
      · exact ih x

private theorem shifted (gate : Gate) (s : List Int) (x k n z : Int) :
    (run (wrap n) ((s.map (·+k)).flatMap fun i => translate i gate) (x%n) - (z+k))%n =
    (run (wrap n) (s.flatMap fun i => translate i gate) ((x-k)%n) - z)%n := by
  have tr : ((s.map (·+k)).flatMap fun i => translate i gate) =
      translate k (s.flatMap fun i => translate i gate) := by
    simp [translate, List.flatMap_map, List.map_flatMap, Function.comp_def, Int.add_assoc]
  rw [tr]
  have h := run_translate (s.flatMap fun i => translate i gate) (x-k) k n
  rw [show x-k+k = x by omega] at h
  rw [h, Int.emod_sub_emod, show ∀ y : Int, y+k-(z+k) = y-z by intros; omega]

theorem index_semantics (gate : Gate) (n : Int) (w : Word) (x : Int) :
    position gate n w x = w.foldl (step gate n) (x%n) := by
  induction w generalizing x with
  | nil => simp [position, tape, sites, run, drift]
  | cons op w ih =>
    cases op
    · simp only [List.foldl_cons, step, Int.sub_emod (x%n) 1 n, Int.emod_emod]
      rw [← Int.sub_emod, ← ih]
      exact shifted gate (sites w) x 1 n (drift w)
    · simp only [List.foldl_cons, step, Int.emod_add_emod]
      rw [← ih]
      simpa only [position, tape, sites, drift, Int.sub_eq_add_neg, Int.neg_neg] using
        shifted gate (sites w) x (-1) n (drift w)
    · simp only [List.foldl_cons, step]
      have h := ih (run (wrap n) gate (x%n))
      unfold position at h
      rw [run_mod] at h
      have t : translate 0 gate = gate := by simp [translate]
      simpa only [position, tape, sites, drift, List.flatMap_cons, run_append, t, Int.emod_emod] using h

-- X sends the label at 0 to 1, that at 1 to g, and that at g to 0.
def cycle (g : Int) : Gate := [(0,1),(0,g)]

theorem cycle_step (hg : 2 ≤ g) (hn : g < n) (x : Int) :
    step (cycle g) n x S =
      if x%n = 0 then 1 else if x%n = 1 then g else if x%n = g then 0 else x%n := by
  simp only [step, cycle, run, RingTest.flip, wrap, Int.zero_emod,
    Int.emod_eq_of_lt (a := 1) (by omega) (by omega : (1:Int) < n),
    Int.emod_eq_of_lt (a := g) (by omega) hn]
  grind

theorem cycle_fits (hg : 2 ≤ g) : Fits g (cycle g) := by
  intro e h
  simp [cycle] at h
  rcases h with rfl | rfl <;> simp <;> omega

#print axioms index_semantics
#print axioms two_sizes
#print axioms line_iff
#print axioms one_size
#print axioms cycle_step
#print axioms cycle_fits
end LocalGate
