/-
D13. Exact one-size tests for left/right rotations and swapping the first pair.
Standalone Lean 4.24.0. No Mathlib. A ring starts with distinct labels.
All displacements and addresses are signed. Only physical positions wrap.
-/
namespace RingTest
inductive Op | L | R | S
open Op
abbrev Word := List Op

def drift : Word → Int
  | [] => 0
  | L :: w => drift w + 1
  | R :: w => drift w - 1
  | S :: w => drift w

-- Absolute cursor addresses of the exchanges, in chronological order.
def sites : Word → List Int
  | [] => []
  | L :: w => (sites w).map (· + 1)
  | R :: w => (sites w).map (· - 1)
  | S :: w => 0 :: sites w

def flip (a b x : Int) : Int :=
  if x = a then b else if x = b then a else x

-- Follow a tile, using either integer addresses or their residues.
def run (f : Int → Int) : List Int → Int → Int
  | [], x => x
  | a :: t, x => run f t (flip (f a) (f (a+1)) x)

def wrap (n x : Int) := x % n

-- Output position of label x in the list as read from the final cursor.
def position (n : Int) (w : Word) (x : Int) :=
  (run (wrap n) (sites w) (x % n) - drift w) % n

def Agree (n : Int) (p q : Word) := ∀ x, position n p x = position n q x

-- Each exchanged edge is in a narrow interval around half the displacement.
theorem bounds (w : Word) :
    -(w.length : Int) + (sites w).length ≤ drift w ∧
    drift w ≤ (w.length : Int) - (sites w).length ∧
    ∀ i ∈ sites w, -(w.length : Int) + (sites w).length + drift w ≤ 2*i ∧
                   2*i ≤ (w.length : Int) - (sites w).length + drift w := by
  induction w with
  | nil => simp [sites, drift]
  | cons op w ih =>
    obtain ⟨lo, hi, inside⟩ := ih
    cases op <;> simp only [sites, drift, List.length_cons, List.length_map]
    · refine ⟨by omega, by omega, ?_⟩
      intro i h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have := inside j hj
      omega
    · refine ⟨by omega, by omega, ?_⟩
      intro i h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have := inside j hj
      omega
    · refine ⟨by omega, by omega, ?_⟩
      intro i h
      rcases List.mem_cons.mp h with e | h
      · omega
      · have := inside i h
        omega

private theorem close {n a b : Int} (l : a-b < n) (r : b-a < n)
    (h : a%n = b%n) : a = b := by
  by_cases lt : a < b
  · have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h.symm
    rw [Int.emod_eq_of_lt (by omega) r] at eq
    omega
  · have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
    rw [Int.emod_eq_of_lt (by omega) l] at eq
    omega

private theorem normalized {n : Int} (hn : 0 < n) (s : List Int) (x : Int)
    (hx : 0 ≤ x ∧ x < n) :
    0 ≤ run (wrap n) s x ∧ run (wrap n) s x < n := by
  induction s generalizing x with
  | nil => exact hx
  | cons a t ih =>
    apply ih
    unfold flip wrap
    split
    · exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn⟩
    · split
      · exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn⟩
      · exact hx

private theorem unshift {n : Int} (hn : 0 < n) {p q : Word}
    (hd : drift p = drift q) (h : Agree n p q) (x : Int) :
    run (wrap n) (sites p) (x%n) = run (wrap n) (sites q) (x%n) := by
  have eq := h x
  unfold position at eq
  rw [hd] at eq
  have hp := normalized hn (sites p) (x%n)
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn⟩
  have hq := normalized hn (sites q) (x%n)
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn⟩
  have := close (by omega) (by omega) eq
  omega

def Touched (s : List Int) (x : Int) := ∃ i ∈ s, x = i ∨ x = i+1

private theorem stays (f : Int → Int) (s : List Int) (x : Int)
    (h : ∀ y, Touched s y → f y ≠ x) : run f s x = x := by
  induction s with
  | nil => rfl
  | cons i t ih =>
    have a := h i ⟨i, by simp, .inl rfl⟩
    have b := h (i+1) ⟨i, by simp, .inr rfl⟩
    rw [run, flip, if_neg (Ne.symm a), if_neg (Ne.symm b)]
    apply ih
    rintro y ⟨j, hj, e⟩
    exact h y ⟨j, List.mem_cons_of_mem _ hj, e⟩

-- An injective encoding of the touched sites commutes with execution.
def Faithful (P : Int → Prop) (n : Int) : Prop :=
  ∀ x y, P x → P y → x%n = y%n → x = y

private theorem project {P : Int → Prop} {n : Int} (inj : Faithful P n)
    (s : List Int) (all : ∀ i, Touched s i → P i) (x : Int) (hx : P x) :
    P (run id s x) ∧ run (wrap n) s (x%n) = (run id s x)%n := by
  induction s generalizing x with
  | nil => exact ⟨hx, rfl⟩
  | cons i t ih =>
    have a := all i ⟨i, by simp, .inl rfl⟩
    have b := all (i+1) ⟨i, by simp, .inr rfl⟩
    have rest : ∀ j, Touched t j → P j := by
      rintro j ⟨k, hk, e⟩
      exact all j ⟨k, List.mem_cons_of_mem _ hk, e⟩
    have ea : x%n = i%n ↔ x = i := ⟨inj x i hx a, by intro h; rw [h]⟩
    have eb : x%n = (i+1)%n ↔ x = i+1 := ⟨inj x _ hx b, by intro h; rw [h]⟩
    simp only [run, flip, id_eq, wrap, ea, eb]
    split
    · exact ih rest _ b
    · split
      · exact ih rest _ a
      · exact ih rest _ hx

private theorem lift_eq {p q : Word} {n m : Int} {P : Int → Prop}
    (hp : ∀ x, Touched (sites p) x → P x)
    (hq : ∀ x, Touched (sites q) x → P x)
    (source : Faithful P n) (target : Faithful P m) (hn : n > 0)
    (hd : drift p = drift q) (h : Agree n p q) : Agree m p q := by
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

private theorem spacing {p q : Word} (d : Nat) (_hd : 3 ≤ d)
    (hp : p.length ≤ d) (hq : q.length ≤ d) (he : drift p = drift q)
    (h : ¬ ((sites p).length = 1 ∧ (sites q).length = 1))
    {i j : Int} (a : i ∈ sites p) (b : j ∈ sites q) :
    i - j ≤ (d : Int) - 2 := by
  have hi := (bounds p).2.2 i a
  have hj := (bounds q).2.2 j b
  have := List.length_pos_of_mem a
  have := List.length_pos_of_mem b
  omega

private theorem internal {p : Word} (d : Nat) (hd : 3 ≤ d)
    (hp : p.length ≤ d) {i j : Int} (a : i ∈ sites p) (b : j ∈ sites p) :
    i - j ≤ (d : Int) - 2 := by
  by_cases one : (sites p).length = 1
  · obtain ⟨k, eq⟩ := List.length_eq_one_iff.mp one
    simp [eq] at a b
    omega
  · exact spacing d hd hp hp rfl (fun h => one h.1) a b

private theorem fit {p q : Word} (d : Nat) (hd : 3 ≤ d)
    (hp : p.length ≤ d) (hq : q.length ≤ d) (he : drift p = drift q)
    (h : ¬ ((sites p).length = 1 ∧ (sites q).length = 1))
    (n : Int) (hn : (d : Int) ≤ n) :
    Faithful (Touched (sites p ++ sites q)) n := by
  have sep : ∀ i ∈ sites p ++ sites q, ∀ j ∈ sites p ++ sites q,
      i-j ≤ (d : Int)-2 := by
    intro i a j b
    rcases List.mem_append.mp a with a | a <;> rcases List.mem_append.mp b with b | b
    · exact internal d hd hp a b
    · exact spacing d hd hp hq he h a b
    · exact spacing d hd hq hp he.symm (fun g => h g.symm) a b
    · exact internal d hd hq a b
  rintro x y ⟨i, hi, ex⟩ ⟨j, hj, ey⟩ eq
  have := sep i hi j hj
  have := sep j hj i hi
  exact close (by omega) (by omega) eq

-- The exceptional case can span d+1 addresses. On a ring of at least
-- three positions a single exchange uniquely identifies its first site.
private theorem same_edge {n i j : Int} (hn : 3 ≤ n)
    (e : (i+1)%n = flip (j%n) ((j+1)%n) (i%n)) : i%n = j%n := by
  unfold flip at e
  split at e
  · assumption
  · split at e
    · rename_i _ h
      have z : (i+2)%n = i%n := by
        calc
          _ = ((i+1)%n + 1)%n := by rw [Int.emod_add_emod]; congr 1; omega
          _ = (j+1)%n := by rw [e, Int.emod_add_emod]
          _ = _ := h.symm
      have := close (by omega) (by omega) z
      omega
    · have := close (by omega) (by omega) e
      omega

theorem counted_transfer {d : Nat} {n m : Int} {p q : Word}
    (hd : 3 ≤ d) (hp : p.length ≤ d) (hq : q.length ≤ d)
    (hn : (d : Int) ≤ n) (hm : (d : Int) ≤ m)
    (he : drift p = drift q) (h : Agree n p q) : Agree m p q := by
  by_cases both : (sites p).length = 1 ∧ (sites q).length = 1
  · obtain ⟨i, pi⟩ := List.length_eq_one_iff.mp both.1
    obtain ⟨j, qj⟩ := List.length_eq_one_iff.mp both.2
    have e := unshift (by omega) he h i
    rw [pi, qj] at e
    simp only [run, wrap] at e
    rw [show flip (i%n) ((i+1)%n) (i%n) = (i+1)%n by simp [flip]] at e
    have hi := (bounds p).2.2 i (by simp [pi])
    have hj := (bounds q).2.2 j (by simp [qj])
    have eq := close (by omega) (by omega) (same_edge (by omega) e)
    intro x
    unfold position
    rw [pi, qj, eq, he]
  · apply lift_eq (P := Touched (sites p ++ sites q)) _ _
      (fit d hd hp hq he both n hn) (fit d hd hp hq he both m hm) (by omega) he h
    · rintro x ⟨i, hi, e⟩
      exact ⟨i, List.mem_append.mpr (.inl hi), e⟩
    · rintro x ⟨i, hi, e⟩
      exact ⟨i, List.mem_append.mpr (.inr hi), e⟩

-- With more than 2d places, the label at -d is outside either footprint.
private theorem untouched {d : Nat} {n : Int} {p : Word}
    (hp : p.length ≤ d) (hn : 2*(d : Int) < n) :
    run (wrap n) (sites p) ((-(d : Int))%n) = (-(d : Int))%n := by
  apply stays
  rintro y ⟨i, a, eq⟩ collision
  obtain ⟨l, r, bs⟩ := bounds p
  have := List.length_pos_of_mem a
  have := bs i a
  unfold wrap at collision
  have := close (by omega) (by omega) collision
  omega

theorem recover_drift {d : Nat} {n : Int} {p q : Word}
    (hp : p.length ≤ d) (hq : q.length ≤ d) (hn : 2*(d : Int) < n)
    (h : Agree n p q) : drift p = drift q := by
  have eq := h (-(d : Int))
  unfold position at eq
  rw [untouched hp hn, untouched hq hn] at eq
  have bp := bounds p
  have bq := bounds q
  have := close (by omega) (by omega) eq
  omega

theorem plain_transfer {d : Nat} {n m : Int} {p q : Word}
    (hd : 3 ≤ d) (hp : p.length ≤ d) (hq : q.length ≤ d)
    (hn : 2*(d : Int) < n) (hm : (d : Int) ≤ m)
    (h : Agree n p q) : Agree m p q :=
  counted_transfer hd hp hq (by omega) hm (recover_drift hp hq hn h) h

-- In fact the signed counter is an exact classifier of persistent matches.
theorem stable_iff {d : Nat} {n : Int} {p q : Word}
    (hd : 3 ≤ d) (hp : p.length ≤ d) (hq : q.length ≤ d)
    (hn : (d : Int) ≤ n) (h : Agree n p q) :
    (∀ m : Int, n < m → Agree m p q) ↔ drift p = drift q := by
  constructor
  · intro all
    exact recover_drift hp hq (by omega : 2*(d : Int) < n + d + 1)
      (all (n+d+1) (by omega))
  · intro he m hm
    exact counted_transfer hd hp hq hn (by omega) he h

private theorem left_run (k : Nat) :
    drift (List.replicate k L) = (k : Int) ∧ sites (List.replicate k L) = [] := by
  induction k with
  | zero => simp [drift, sites]
  | succ k ih => simp [List.replicate_succ, drift, sites, ih.1, ih.2]

private theorem right_run (k : Nat) :
    drift (List.replicate k R) = -(k : Int) ∧ sites (List.replicate k R) = [] := by
  induction k with
  | zero => simp [drift, sites]
  | succ k ih =>
    simp [List.replicate_succ, drift, sites, ih.1, ih.2]
    omega

private theorem late_swap (k : Nat) :
    drift (List.replicate k L ++ [S]) = (k : Int) ∧
    sites (List.replicate k L ++ [S]) = [(k : Int)] := by
  induction k with
  | zero => simp [drift, sites]
  | succ k ih => simp [List.replicate_succ, drift, sites, ih.1, ih.2]

-- A single-size test is safe if it never accepts a match that later breaks.
def Safe (d : Nat) (n : Int) (extra : Word → Word → Prop) :=
  ∀ p q : Word, p.length ≤ d → q.length ≤ d → extra p q →
    Agree n p q → ∀ m : Int, n < m → Agree m p q

-- For each smaller n split a complete turn between two opposite rotations.
theorem plain_cutoff (d : Nat) (n : Int) (hd : 3 ≤ d) (hn : 2 ≤ n) :
    Safe d n (fun _ _ => True) ↔ 2*(d : Int) < n := by
  constructor
  · intro ok
    apply Classical.byContradiction
    intro small
    let a := min n.toNat d
    let b := n.toNat - a
    have sum : (a : Int) + b = n := by unfold b a; omega
    let p := List.replicate a L
    let q := List.replicate b R
    have hp : p.length ≤ d := by simp [p, a]; omega
    have hq : q.length ≤ d := by simp only [q, List.length_replicate]; unfold b a; omega
    have eq : Agree n p q := by
      intro x
      simp only [position, p, q, (left_run a).1, (left_run a).2,
        (right_run b).1, (right_run b).2, run]
      rw [show x%n - (-(b : Int)) = x%n - (a : Int) + n by omega, Int.add_emod_right]
    have same := ok p q hp hq trivial eq (2*(d : Int)+1) (by omega)
    have h := recover_drift hp hq (by omega) same
    rw [show drift p = (a : Int) from (left_run a).1,
        show drift q = -(b : Int) from (right_run b).1] at h
    omega
  · intro big p q hp hq _ e m hm
    exact plain_transfer hd hp hq big (by omega) e

-- Swapping just before or just after a full turn agrees with the same
-- counter at size n, but the addresses 0 and n separate on n+1 places.
theorem counted_cutoff (d : Nat) (n : Int) (hd : 3 ≤ d) (hn : 2 ≤ n) :
    Safe d n (fun p q => drift p = drift q) ↔ (d : Int) ≤ n := by
  constructor
  · intro ok
    apply Classical.byContradiction
    intro small
    let k := n.toNat
    have kn : (k : Int) = n := by unfold k; omega
    let p := S :: List.replicate k L
    let q := List.replicate k L ++ [S]
    have hp : p.length ≤ d := by simp [p]; omega
    have hq : q.length ≤ d := by simp [q]; omega
    have sp : sites p = [0] := by simp [p, sites, (left_run k).2]
    have sq : sites q = [n] := (late_swap k).2.trans (by rw [kn])
    have he : drift p = drift q := (left_run k).1.trans (late_swap k).1.symm
    have eq : Agree n p q := by
      intro x
      unfold position
      rw [sp, sq, he]
      simp only [run, wrap, Int.emod_self, Int.add_emod_left, Int.zero_emod, Int.zero_add]
    have h := unshift (by omega) he (ok p q hp hq he eq (n+1) (by omega)) 0
    rw [sp, sq] at h
    simp only [run, wrap, Int.zero_add, Int.zero_emod, Int.emod_self,
               Int.emod_eq_of_lt (by omega : (0 : Int) ≤ n) (by omega : n < n+1),
               Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : 1 < n+1)] at h
    simp [flip, show (0 : Int) ≠ n by omega] at h
    omega
  · intro big p q hp hq he e m hm
    exact counted_transfer hd hp hq big (by omega) he e

-- Semantic cross-check. Translate a whole exchange trace, then derive
-- ordinary array-index updates. No assumption about n depending on d.
private theorem shift_run (n k : Int) (s : List Int) (x : Int) :
    run (wrap n) (s.map (· + k)) ((x+k)%n) =
      (run (wrap n) s (x%n) + k)%n := by
  induction s generalizing x with
  | nil => exact (Int.emod_add_emod _ _ _).symm
  | cons a t ih =>
    have eq (b : Int) : (x+k)%n = (b+k)%n ↔ x%n = b%n := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero,
          show x+k-(b+k) = x-b by omega]
    simp only [List.map_cons, run, flip, wrap, show a+k+1 = a+1+k by omega, eq]
    split
    · exact ih (a+1)
    · split
      · exact ih a
      · exact ih x

def step (n : Int) (x : Int) (op : Op) : Int :=
  match op with
  | L => (x-1)%n
  | R => (x+1)%n
  | S => flip (0%n) (1%n) (x%n)

private theorem shifted (n k : Int) (s : List Int) (x z : Int) :
    (run (wrap n) (s.map (· + k)) (x%n) - (z+k))%n =
    (run (wrap n) s ((x-k)%n) - z)%n := by
  have h := shift_run n k s (x-k)
  rw [show x-k+k = x by omega] at h
  rw [h, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  generalize run (wrap n) s ((x-k)%n) = y
  rw [show (y+k)%n - (z+k) - (y-z) = (y+k)%n - (y+k) by omega]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod _ _)

theorem index_semantics (n : Int) (w : Word) (x : Int) :
    position n w x = w.foldl (step n) (x%n) := by
  induction w generalizing x with
  | nil => simp [position, sites, run, drift]
  | cons op w ih =>
    cases op
    · simp only [List.foldl_cons, step, Int.sub_emod (x%n) 1 n, Int.emod_emod]
      rw [← Int.sub_emod, ← ih]
      exact shifted n 1 (sites w) x (drift w)
    · simp only [List.foldl_cons, step, Int.emod_add_emod]
      rw [← ih]
      simpa only [position, sites, drift, Int.sub_eq_add_neg, Int.neg_neg] using
        shifted n (-1) (sites w) x (drift w)
    · simp only [List.foldl_cons, step]
      have modflip : (flip (0%n) (1%n) (x%n))%n = flip (0%n) (1%n) (x%n) := by
        unfold flip
        split
        · exact Int.emod_emod _ _
        · split <;> exact Int.emod_emod _ _
      have h := ih (flip (0%n) (1%n) (x%n))
      unfold position at h
      rw [modflip] at h
      simpa only [position, sites, drift, run, wrap, Int.zero_add, Int.emod_emod] using h

#print axioms plain_cutoff
#print axioms counted_cutoff
#print axioms stable_iff
#print axioms index_semantics
end RingTest
