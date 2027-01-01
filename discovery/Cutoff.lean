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

/- D15: what if the message retains just the sign of the count?
   First bound the cost of two swap traces that differ by a rotation.
   For a required rotation k, charge n-k for each positive step taken
   by a tile and k for each negative one. Each exchange costs n in total.
   The second trace uses the opposite prices. -/
namespace RingTest
open Op

private def total (f : Int → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

private theorem add_total (f g : Int → Int) (n : Nat) :
    total (fun x => f x + g x) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

private theorem total_lb (f : Int → Int) (n : Nat) (b : Int)
    (h : ∀ x : Int, 0 ≤ x → x < n → b ≤ f x) : (n : Int)*b ≤ total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have := ih (fun x l r => h x l (by omega))
    have := h n (by omega) (by omega)
    simp only [total, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

private def point (a c x : Int) : Int := if x = a then c else 0

private theorem point_total (a c : Int) (n : Nat) (ha : 0 ≤ a) :
    total (point a c) n = if a < n then c else 0 := by
  induction n with
  | zero => simp [total, show ¬a < 0 by omega]
  | succ n ih =>
    rw [total, ih, point]
    split <;> split <;> split <;> omega

private theorem flip_total (f : Int → Int) (n : Nat) (a b : Int)
    (ha : 0 ≤ a ∧ a < n) (hb : 0 ≤ b ∧ b < n) :
    total (fun x => f (flip a b x)) n = total f n := by
  by_cases e : a = b
  · subst b
    have triv (x : Int) : flip a a x = x := by unfold flip; split <;> simp_all
    simp only [triv]
  have form : (fun x => f (flip a b x)) =
      fun x => f x + point a (f b - f a) x + point b (f a - f b) x := by
    funext x
    by_cases u : x = a
    · subst x; simp [flip, point, e]; omega
    by_cases v : x = b
    · subst x; simp [flip, point, Ne.symm e]; omega
    simp [flip, point, u, v]
  rw [form, add_total, add_total, point_total _ _ _ ha.1, point_total _ _ _ hb.1,
      if_pos ha.2, if_pos hb.2]
  omega

private def price (n k : Int) : List Int → Int → Int
  | [], _ => 0
  | i :: s, x =>
    point (i%n) (n-k) x + point ((i+1)%n) k x +
    price n k s (flip (i%n) ((i+1)%n) x)

private theorem paid (n : Nat) (hn : 2 ≤ n) (k : Int) (s : List Int) :
    total (price n k s) n = (n : Int)*s.length := by
  induction s with
  | nil =>
    have h : price n k [] = fun _ => 0 := rfl
    have z (m : Nat) : total (fun _ => 0) m = 0 := by
      induction m <;> simp_all [total]
    simp [h, z]
  | cons i s ih =>
    have ok (x : Int) : 0 ≤ x%n ∧ x%n < n :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have form : price n k (i :: s) = fun x =>
        (point (i%n) (n-k) x + point ((i+1)%n) k x) +
        price n k s (flip (i%n) ((i+1)%n) x) := rfl
    rw [form, add_total, add_total, flip_total _ _ _ _ (ok i) (ok (i+1)),
        point_total _ _ _ (ok i).1, point_total _ _ _ (ok (i+1)).1,
        if_pos (ok i).2, if_pos (ok (i+1)).2, ih]
    simp only [List.length_cons, Int.natCast_succ, Int.mul_add, Int.mul_one]
    omega

private theorem travelled (n k : Int) (hn : 2 ≤ n) (s : List Int) (x : Int)
    (hx : 0 ≤ x ∧ x < n) :
    ∃ z : Int, run (wrap n) s x = (x+z)%n ∧
      z*(n-k) ≤ price n k s x ∧ -z*k ≤ price n k s x := by
  induction s generalizing x with
  | nil =>
    refine ⟨0, ?_⟩
    simp [run, price, Int.emod_eq_of_lt hx.1 hx.2]
  | cons i s ih =>
    have ok (v : Int) : 0 ≤ v%n ∧ v%n < n :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have ne : i%n ≠ (i+1)%n := by
      intro h
      have := close (by omega) (by omega) h
      omega
    by_cases a : x = i%n
    · subst x
      obtain ⟨z, e, u, v⟩ := ih _ (ok (i+1))
      refine ⟨z+1, ?_, ?_, ?_⟩
      · simp only [run, wrap, flip, if_true, e, Int.emod_add_emod]
        congr 1; omega
      · simp only [price, flip, point, if_true, if_neg ne, Int.add_mul, Int.one_mul]
        omega
      · simp only [price, flip, point, if_true, if_neg ne, Int.neg_mul, Int.add_mul, Int.one_mul]
        rw [Int.neg_mul] at v
        omega
    by_cases b : x = (i+1)%n
    · subst x
      obtain ⟨z, e, u, v⟩ := ih _ (ok i)
      refine ⟨z-1, ?_, ?_, ?_⟩
      · simp only [run, wrap, flip, if_neg a, if_true, e, Int.emod_add_emod]
        congr 1; omega
      · simp only [price, flip, point, if_neg a, if_true, Int.sub_mul, Int.one_mul]
        omega
      · simp only [price, flip, point, if_neg a, if_true, Int.neg_mul, Int.sub_mul, Int.one_mul]
        rw [Int.neg_mul] at v
        omega
    · obtain ⟨z, e, u, v⟩ := ih x hx
      exact ⟨z, by simp [run, wrap, flip, a, b, e],
        by simpa [price, point, flip, a, b] using u,
        by simpa [price, point, flip, a, b] using v⟩

private theorem rotation_cost {n k : Int} {p q : Word}
    (hn : 2 ≤ n) (hk : 0 < k) (lt : k < n) (e : drift p - drift q = k)
    (h : Agree n p q) :
    k*(n-k) ≤ ((sites p).length : Int) + (sites q).length := by
  let f := price n k (sites p)
  let g := price n (n-k) (sites q)
  have lower (x : Int) (a : 0 ≤ x) (b : x < n) : k*(n-k) ≤ f x + g x := by
    obtain ⟨u, ep, up, un⟩ := travelled n k hn (sites p) x ⟨a,b⟩
    obtain ⟨v, eq, vp, vn⟩ := travelled n (n-k) hn (sites q) x ⟨a,b⟩
    have same := h x
    simp only [position, Int.emod_eq_of_lt a b, ep, eq, Int.emod_sub_emod] at same
    unfold f g
    by_cases large : k ≤ u-v
    · have bound := Int.mul_le_mul_of_nonneg_right large (show 0 ≤ n-k by omega)
      rw [Int.sub_mul] at bound
      rw [Int.neg_mul] at vn
      omega
    · have far : n-k ≤ v-u := by
        apply Classical.byContradiction
        intro small
        have := close (by omega) (by omega) same
        omega
      have bound := Int.mul_le_mul_of_nonneg_right far (show 0 ≤ k by omega)
      rw [Int.sub_mul v u k, Int.mul_comm (n-k) k] at bound
      rw [Int.neg_mul] at un
      rw [show n-(n-k) = k by omega] at vp
      omega
  have z := total_lb (fun x => f x + g x) n.toNat (k*(n-k)) (fun x a b => lower x a (by omega))
  have en : (n.toNat : Int) = n := by omega
  have calc_price (a : Int) (s : List Int) :
      total (price n a s) n.toNat = n*s.length := by
    have pr := paid n.toNat (by omega) a s
    rw [en] at pr
    exact pr
  rw [en, add_total] at z
  unfold f g at z
  rw [calc_price, calc_price, ← Int.mul_add] at z
  exact Int.le_of_mul_le_mul_left z (by omega)

-- Without two well separated exchange sites, one untouched label
-- would expose any unequal displacements less than a full turn apart.
private theorem far_sites {d : Nat} {n : Int} {p q : Word} (hd : 3 ≤ d)
    (hp : p.length ≤ d) (hq : q.length ≤ d) (hn : (d : Int) < n)
    (pos : 0 < drift p - drift q) (small : drift p - drift q < n)
    (e : Agree n p q) :
    ∃ i ∈ sites p, ∃ j ∈ sites q, (d : Int)-1 ≤ i-j ∨ (d : Int)-1 ≤ j-i := by
  have covered (x : Int) :
      ∃ y, Touched (sites p ++ sites q) y ∧ y%n = x%n := by
    apply Classical.byContradiction
    intro no
    have a : ∀ y, Touched (sites p) y → wrap n y ≠ x%n := by
      rintro y ⟨i, hi, eq⟩ t
      exact no ⟨y, ⟨i, List.mem_append.mpr (.inl hi), eq⟩, t⟩
    have b : ∀ y, Touched (sites q) y → wrap n y ≠ x%n := by
      rintro y ⟨i, hi, eq⟩ t
      exact no ⟨y, ⟨i, List.mem_append.mpr (.inr hi), eq⟩, t⟩
    have h := e x
    unfold position at h
    rw [stays _ _ _ a, stays _ _ _ b] at h
    have := close (by omega) (by omega) h
    omega
  cases h : (sites p ++ sites q).min? with
  | none =>
    obtain ⟨_, ⟨_, hit, _⟩, _⟩ := covered 0
    simp [List.min?_eq_none_iff.mp h] at hit
  | some i =>
    obtain ⟨lo, least⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨y, ⟨j, hi, ey⟩, eq⟩ := covered (i-1)
    have order := least j hi
    have gap : (d : Int)-1 ≤ j-i := by
      apply Classical.byContradiction
      intro short
      have := close (by omega) (by omega) eq
      omega
    rcases List.mem_append.mp lo with a | a <;> rcases List.mem_append.mp hi with b | b
    · have := internal d hd hp b a; omega
    · exact ⟨i,a,j,b,.inr gap⟩
    · exact ⟨j,b,i,a,.inl gap⟩
    · have := internal d hd hq b a; omega

private theorem price_gap {k n : Int} (hn : 5 ≤ n) (hk : 0 < k) (small : k ≤ n-2) :
    k+2 < k*(n-k) := by
  by_cases a : k = 1
  · rw [a, Int.one_mul]; omega
  by_cases b : k = 2
  · rw [b, Int.two_mul]; omega
  have h := Int.mul_le_mul_of_nonneg_left (show 2 ≤ n-k by omega) (show 0 ≤ k by omega)
  rw [Int.mul_comm k 2, Int.two_mul] at h
  omega

def signBit (w : Word) : Bool := decide (drift w < 0)

private theorem no_gap {d : Nat} {n : Int} {p q : Word}
    (hd : 3 ≤ d) (hp : p.length ≤ d) (hq : q.length ≤ d)
    (hn : (d : Int) < n) (big : 5 ≤ n)
    (e : Agree n p q) (same : signBit p = signBit q)
    (pos : drift q < drift p) : False := by
  obtain ⟨l,r,u⟩ := bounds p
  obtain ⟨a,b,v⟩ := bounds q
  simp [signBit] at same
  have small : drift p - drift q < n := by omega
  obtain ⟨i, hi, j, hj, gap⟩ := far_sites hd hp hq hn (by omega) small e
  have := List.length_pos_of_mem hi
  have := List.length_pos_of_mem hj
  have := u i hi
  have := v j hj
  let k := drift p - drift q
  have low : 0 < k := by unfold k; omega
  have high : k ≤ n-2 := by unfold k; omega
  have upper : ((sites p).length : Int) + (sites q).length ≤ k+2 := by unfold k; omega
  have lower := rotation_cost (by omega) low small rfl e
  have := price_gap big low high
  omega

-- Only d=3,n=4 remains. Enumerate the 40 words in Lean's kernel.
private def words : Nat → List Word
  | 0 => [[]]
  | d+1 => [] :: [L,R,S].flatMap (fun op => (words d).map (op :: ·))

private theorem listed (d : Nat) (w : Word) (h : w.length ≤ d) :
    w ∈ words d := by
  induction d generalizing w with
  | zero =>
    have e : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [words, e]
  | succ d ih =>
    cases w with
    | nil => simp [words]
    | cons op w =>
      rw [words]
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨op, ?_, List.mem_map.mpr ⟨w, ih w ?_, rfl⟩⟩
      · cases op <;> simp
      · simp only [List.length_cons] at h
        omega

private def check4 (p q : Word) : Bool :=
  signBit p != signBit q || drift p == drift q ||
  position 4 p 0 != position 4 q 0 || position 4 p 1 != position 4 q 1 ||
  position 4 p 2 != position 4 q 2 || position 4 p 3 != position 4 q 3

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem tiny : (words 3).all (fun p => (words 3).all (check4 p)) = true := by
  decide +kernel

private theorem recover_sign {d : Nat} {n : Int} {p q : Word}
    (hd : 3 ≤ d) (hp : p.length ≤ d) (hq : q.length ≤ d)
    (hn : (d : Int) < n) (e : Agree n p q) (same : signBit p = signBit q) :
    drift p = drift q := by
  by_cases big : 5 ≤ n
  · by_cases a : drift q < drift p
    · exact False.elim (no_gap hd hp hq hn big e same a)
    by_cases b : drift p < drift q
    · exact False.elim (no_gap hd hq hp hn big (fun x => (e x).symm) same.symm b)
    omega
  · have four : n = 4 := by omega
    subst n
    have row := List.all_eq_true.mp tiny p (listed 3 p (by omega))
    have cell := List.all_eq_true.mp row q (listed 3 q (by omega))
    simpa [check4, same, e 0, e 1, e 2, e 3] using cell

-- This lower bound applies to *any* deterministic, one-bit annotation of
-- each word. At n ≤ d, the empty word, L^n and R^n all look the same.
theorem bit_necessary {d : Nat} {n : Int} (hn : 2 ≤ n) (tag : Word → Bool)
    (safe : Safe d n (fun p q => tag p = tag q)) : (d : Int) < n := by
  apply Classical.byContradiction
  intro small
  let k := n.toNat
  have kn : (k : Int) = n := by unfold k; omega
  let p := List.replicate k L
  let q := List.replicate k R
  have hp : p.length ≤ d := by simp [p]; omega
  have hq : q.length ≤ d := by simp [q]; omega
  have hz : ([] : Word).length ≤ d := by simp
  have left : drift p = n := (left_run k).1.trans kn
  have right : drift q = -n := (right_run k).1.trans (by rw [kn])
  have zero : drift [] = 0 := rfl
  have ap : Agree n p [] := by
    intro x
    simp only [position, left, zero, show sites p = [] from (left_run k).2, sites, run,
      Int.sub_emod_right, Int.sub_zero]
  have aq : Agree n q [] := by
    intro x
    simp only [position, right, zero, show sites q = [] from (right_run k).2, sites, run,
      show x%n - -n = x%n + n by omega, Int.add_emod_right, Int.sub_zero]
  have distinguish (a b : Word) (ha : a.length ≤ d) (hb : b.length ≤ d)
      (ab : Agree n a b) (ne : drift a ≠ drift b) : tag a ≠ tag b := by
    intro t
    exact ne (recover_drift ha hb (by omega : 2*(d : Int) < 2*d+1)
      (safe a b ha hb t ab _ (by omega)))
  have l := distinguish p [] hp hz ap (by omega)
  have r := distinguish q [] hq hz aq (by omega)
  have both := distinguish p q hp hq (fun x => (ap x).trans (aq x).symm) (by omega)
  cases a : tag p <;> cases b : tag q <;> cases c : tag [] <;> simp_all

theorem sign_cutoff (d : Nat) (n : Int) (hd : 3 ≤ d) (hn : 2 ≤ n) :
    Safe d n (fun p q => signBit p = signBit q) ↔ (d : Int) < n := by
  refine ⟨bit_necessary hn signBit, ?_⟩
  intro large p q hp hq same e m hm
  exact counted_transfer hd hp hq (by omega) (by omega)
    (recover_sign hd hp hq large e same) e

theorem best_bit (d : Nat) (n : Int) (hd : 3 ≤ d) (hn : 2 ≤ n) :
    (∃ tag : Word → Bool, Safe d n (fun p q => tag p = tag q)) ↔ (d : Int) < n := by
  constructor
  · rintro ⟨tag, ok⟩
    exact bit_necessary hn tag ok
  · exact fun h => ⟨signBit, (sign_cutoff d n hd hn).mpr h⟩

#print axioms sign_cutoff
#print axioms best_bit
end RingTest
