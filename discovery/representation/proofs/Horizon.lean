import discovery.Cutoff

/- Generalisation of the footprint and index arguments in discovery/Cutoff.lean
   at 59d770d. S in the shared syntax denotes X here. Only the exchange
   endpoint changes. The proof for adjacent swaps is not assumed for X. -/
namespace Offset
open RingTest (Op Word sites drift wrap bounds Faithful)
open RingTest.Op

-- Follow a tile, using either integer addresses or their residues.
def run (g : Int) (f : Int → Int) : List Int → Int → Int
  | [], x => x
  | a :: t, x => run g f t (RingTest.flip (f a) (f (a+g)) x)

-- Output position of label x in the list as read from the final cursor.
def position (g : Int) (n : Int) (w : Word) (x : Int) :=
  (run g (wrap n) (sites w) (x % n) - drift w) % n

def Agree (g : Int) (n : Int) (p q : Word) := ∀ x, position g n p x = position g n q x

theorem close {n a b : Int} (l : a-b < n) (r : b-a < n)
    (h : a%n = b%n) : a = b := by
  by_cases lt : a < b
  · have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h.symm
    rw [Int.emod_eq_of_lt (by omega) r] at eq
    omega
  · have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
    rw [Int.emod_eq_of_lt (by omega) l] at eq
    omega

variable {g : Int}

private theorem normalized {n : Int} (hn : 0 < n) (s : List Int) (x : Int)
    (hx : 0 ≤ x ∧ x < n) :
    0 ≤ run g (wrap n) s x ∧ run g (wrap n) s x < n := by
  induction s generalizing x with
  | nil => exact hx
  | cons a t ih =>
    apply ih
    unfold RingTest.flip wrap
    split
    · exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn⟩
    · split
      · exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn⟩
      · exact hx

theorem unshift {n : Int} (hn : 0 < n) {p q : Word}
    (hd : drift p = drift q) (h : Agree g n p q) (x : Int) :
    run g (wrap n) (sites p) (x%n) = run g (wrap n) (sites q) (x%n) := by
  have eq := h x
  unfold position at eq
  rw [hd] at eq
  have hp := normalized (g := g) hn (sites p) (x%n)
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn⟩
  have hq := normalized (g := g) hn (sites q) (x%n)
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn⟩
  have := close (by omega) (by omega) eq
  omega

def Touched (g : Int) (s : List Int) (x : Int) := ∃ i ∈ s, x = i ∨ x = i+g

theorem stays (f : Int → Int) (s : List Int) (x : Int)
    (h : ∀ y, Touched g s y → f y ≠ x) : run g f s x = x := by
  induction s with
  | nil => rfl
  | cons i t ih =>
    have a := h i ⟨i, by simp, .inl rfl⟩
    have b := h (i+g) ⟨i, by simp, .inr rfl⟩
    rw [run, RingTest.flip, if_neg (Ne.symm a), if_neg (Ne.symm b)]
    apply ih
    rintro y ⟨j, hj, e⟩
    exact h y ⟨j, List.mem_cons_of_mem _ hj, e⟩

private theorem project {P : Int → Prop} {n : Int} (inj : Faithful P n)
    (s : List Int) (all : ∀ i, Touched g s i → P i) (x : Int) (hx : P x) :
    P (run g id s x) ∧ run g (wrap n) s (x%n) = (run g id s x)%n := by
  induction s generalizing x with
  | nil => exact ⟨hx, rfl⟩
  | cons i t ih =>
    have a := all i ⟨i, by simp, .inl rfl⟩
    have b := all (i+g) ⟨i, by simp, .inr rfl⟩
    have rest : ∀ j, Touched g t j → P j := by
      rintro j ⟨k, hk, e⟩
      exact all j ⟨k, List.mem_cons_of_mem _ hk, e⟩
    have ea : x%n = i%n ↔ x = i := ⟨inj x i hx a, by intro h; rw [h]⟩
    have eb : x%n = (i+g)%n ↔ x = i+g := ⟨inj x _ hx b, by intro h; rw [h]⟩
    simp only [run, RingTest.flip, id_eq, wrap, ea, eb]
    split
    · exact ih rest _ b
    · split
      · exact ih rest _ a
      · exact ih rest _ hx

theorem lift_eq {p q : Word} {n m : Int} {P : Int → Prop}
    (hp : ∀ x, Touched g (sites p) x → P x)
    (hq : ∀ x, Touched g (sites q) x → P x)
    (source : Faithful P n) (target : Faithful P m) (hn : n > 0)
    (hd : drift p = drift q) (h : Agree g n p q) : Agree g m p q := by
  intro x
  unfold position
  rw [hd]
  by_cases found : ∃ y, P y ∧ y%m = x%m
  · obtain ⟨y, hy, same⟩ := found
    obtain ⟨a, b⟩ := project source _ hp y hy
    obtain ⟨c, e⟩ := project source _ hq y hy
    have line := source _ _ a c (b.symm.trans ((unshift hn hd h y).trans e))
    rw [← same, (project target _ hp y hy).2, (project target _ hq y hy).2, line]
  · rw [stays (wrap m) (sites p) (x%m) (fun y t e => found ⟨y, hp y t, e⟩),
        stays (wrap m) (sites q) (x%m) (fun y t e => found ⟨y, hq y t, e⟩)]

-- The footprint fits into [1-d, d-1+g]. Leave -d free to read drift.
private theorem untouched {d : Nat} {n : Int} {p : Word}
    (hp : p.length ≤ d) (hg : 1 ≤ g) (hn : 2*(d : Int)+g ≤ n) :
    run g (wrap n) (sites p) ((-(d : Int))%n) = (-(d : Int))%n := by
  apply stays
  rintro y ⟨i, a, eq⟩ collision
  obtain ⟨l, r, bs⟩ := bounds p
  have := List.length_pos_of_mem a
  have := bs i a
  unfold wrap at collision
  have := close (by omega) (by omega) collision
  omega

theorem recover_drift {d : Nat} {n : Int} {p q : Word}
    (hp : p.length ≤ d) (hq : q.length ≤ d) (hg : 1 ≤ g) (hn : 2*(d : Int)+g ≤ n)
    (h : Agree g n p q) : drift p = drift q := by
  have eq := h (-(d : Int))
  unfold position at eq
  rw [untouched hp hg hn, untouched hq hg hn] at eq
  have bp := bounds p
  have bq := bounds q
  have := close (by omega) (by omega) eq
  omega

theorem horizon {d : Nat} {n m : Int} {p q : Word}
    (hp : p.length ≤ d) (hq : q.length ≤ d) (hg : 1 ≤ g)
    (hn : 2*(d : Int)+g ≤ n) (hm : 2*(d : Int)+g ≤ m)
    (h : Agree g n p q) : Agree g m p q := by
  let P := fun x : Int => 1-(d : Int) ≤ x ∧ x ≤ (d : Int)-1+g
  have subset (w : Word) (hw : w.length ≤ d) : ∀ x, Touched g (sites w) x → P x := by
    rintro x ⟨i, a, hx⟩
    obtain ⟨l,r,bd⟩ := bounds w
    have := List.length_pos_of_mem a
    have := bd i a
    unfold P
    omega
  have faithful (k : Int) (hk : 2*(d : Int)+g ≤ k) : Faithful P k := by
    rintro x y ⟨_,_⟩ ⟨_,_⟩ eq
    exact close (by omega) (by omega) eq
  exact lift_eq (subset p hp) (subset q hq) (faithful n hn) (faithful m hm)
    (by omega) (recover_drift hp hq hg hn h) h

-- Testing the complete finite interval is equivalent to testing all larger sizes.
theorem finite_iff {d : Nat} {n b : Int} {p q : Word}
    (hp : p.length ≤ d) (hq : q.length ≤ d) (hg : 1 ≤ g)
    (hb : 2*(d : Int)+g ≤ b) (hn : n < b) :
    (∀ m, n < m → Agree g m p q) ↔ (∀ m, n < m → m ≤ b → Agree g m p q) := by
  constructor
  · exact fun all m hm _ => all m hm
  · intro all m hm
    by_cases small : m ≤ b
    · exact all m hm small
    · exact horizon hp hq hg hb (by omega) (all b hn (by omega))

-- Relate the cursor model to the ordinary index updates at any size.
private theorem shift_run (g n k : Int) (s : List Int) (x : Int) :
    run g (wrap n) (s.map (· + k)) ((x+k)%n) =
      (run g (wrap n) s (x%n) + k)%n := by
  induction s generalizing x with
  | nil => exact (Int.emod_add_emod _ _ _).symm
  | cons a t ih =>
    have eq (b : Int) : (x+k)%n = (b+k)%n ↔ x%n = b%n := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero,
          show x+k-(b+k) = x-b by omega]
    simp only [List.map_cons, run, RingTest.flip, wrap, show a+k+g = a+g+k by omega, eq]
    split
    · exact ih (a+g)
    · split
      · exact ih a
      · exact ih x

def step (g : Int) (n : Int) (x : Int) (op : Op) : Int :=
  match op with
  | L => (x-1)%n
  | R => (x+1)%n
  | S => RingTest.flip (0%n) (g%n) (x%n)

private theorem shifted (g n k : Int) (s : List Int) (x z : Int) :
    (run g (wrap n) (s.map (· + k)) (x%n) - (z+k))%n =
    (run g (wrap n) s ((x-k)%n) - z)%n := by
  have h := shift_run g n k s (x-k)
  rw [show x-k+k = x by omega] at h
  rw [h, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  generalize run g (wrap n) s ((x-k)%n) = y
  rw [show (y+k)%n - (z+k) - (y-z) = (y+k)%n - (y+k) by omega]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod _ _)

theorem index_semantics (n : Int) (w : Word) (x : Int) :
    position g n w x = w.foldl (step g n) (x%n) := by
  induction w generalizing x with
  | nil => simp [position, sites, run, drift]
  | cons op w ih =>
    cases op
    · simp only [List.foldl_cons, step, Int.sub_emod (x%n) 1 n, Int.emod_emod]
      rw [← Int.sub_emod, ← ih]
      exact shifted g n 1 (sites w) x (drift w)
    · simp only [List.foldl_cons, step, Int.emod_add_emod]
      rw [← ih]
      simpa only [position, sites, drift, Int.sub_eq_add_neg, Int.neg_neg] using
        shifted g n (-1) (sites w) x (drift w)
    · simp only [List.foldl_cons, step]
      have modflip : (RingTest.flip (0%n) (g%n) (x%n))%n = RingTest.flip (0%n) (g%n) (x%n) := by
        unfold RingTest.flip
        split
        · exact Int.emod_emod _ _
        · split <;> exact Int.emod_emod _ _
      have h := ih (RingTest.flip (0%n) (g%n) (x%n))
      unfold position at h
      rw [modflip] at h
      simpa only [position, sites, drift, run, wrap, Int.zero_add, Int.emod_emod] using h

#print axioms index_semantics
#print axioms finite_iff
end Offset
