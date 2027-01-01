import discovery.representation.proofs.Opposite

/- At size 2g, each site toggles one opposite pair. Matching outputs
   with the same drift determine the parity of every periodic predicate. -/
namespace Repair
open RingTest (Word Op sites drift wrap bounds)
open Offset

variable {g : Int} {p q : Word}

def parity (f : Int → Bool) : List Int → Bool
  | [] => false
  | i :: l => f i ^^ parity f l

theorem parity_congr {f h : Int → Bool} {l : List Int}
    (eq : ∀ i ∈ l, f i = h i) : parity f l = parity h l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [parity, parity, eq i (by simp), ih (fun j mem => eq j (by simp [mem]))]

theorem parity_sum (f h : Int → Bool) (l : List Int) :
    parity (fun i => f i ^^ h i) l = (parity f l ^^ parity h l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [parity, ih]
    cases f i <;> cases h i <;> cases parity f l <;> cases parity h l <;> rfl

private theorem ends (hg : 0 < g) (i : Int) :
    (i%(2*g) = i%g ∧ (i+g)%(2*g) = i%g+g) ∨
    (i%(2*g) = i%g+g ∧ (i+g)%(2*g) = i%g) := by
  have hi := Int.emod_nonneg i (by omega : 2*g ≠ 0)
  have lo := Int.emod_nonneg i (by omega : g ≠ 0)
  have top := Int.emod_lt_of_pos i (by omega : 0 < 2*g)
  have lt := Int.emod_lt_of_pos i hg
  have eq : i%(2*g)%g = i%g := Int.emod_emod_of_dvd _ ⟨2, by omega⟩
  by_cases small : i%(2*g) < g
  · rw [Int.emod_eq_of_lt hi small] at eq
    refine .inl ⟨eq, ?_⟩
    rw [← Int.emod_add_emod, eq, Int.emod_eq_of_lt (by omega) (by omega)]
  · have sub := Int.sub_emod_right (i%(2*g)) g
    rw [Int.emod_eq_of_lt (by omega) (by omega), eq] at sub
    refine .inr ⟨by omega, ?_⟩
    rw [← Int.emod_add_emod, show i%(2*g)+g = i%g+2*g by omega,
      Int.add_emod_right, Int.emod_eq_of_lt lo (by omega)]

private def idx (r g : Int) (b : Bool) := if b then r+g else r

private theorem toggle (hg : 0 < g) {r : Int} (lo : 0 ≤ r) (hi : r < g)
    (i : Int) (b : Bool) :
    RingTest.flip (wrap (2*g) i) (wrap (2*g) (i+g)) (idx r g b) =
      idx r g (b ^^ decide (i%g = r)) := by
  have := Int.emod_nonneg i (by omega : g ≠ 0)
  have := Int.emod_lt_of_pos i hg
  rcases ends hg i with h | h <;> cases b <;> by_cases eq : i%g = r <;>
    simp [RingTest.flip, wrap, h.1, h.2, idx, eq] <;> split <;> omega

private theorem at_pair (hg : 0 < g) {r : Int} (lo : 0 ≤ r) (hi : r < g)
    (l : List Int) (b : Bool) :
    run g (wrap (2*g)) l (idx r g b) =
      idx r g (b ^^ parity (fun i => decide (i%g = r)) l) := by
  induction l generalizing b with
  | nil => simp [run, parity]
  | cons i l ih =>
    rw [run, toggle hg lo hi, ih, parity, Bool.xor_assoc]

theorem residue_parity (hg : 0 < g) (hd : drift p = drift q)
    (h : Agree g (2*g) p q) {r : Int} (lo : 0 ≤ r) (hi : r < g) :
    parity (fun i => decide (i%g = r)) (sites p) =
      parity (fun i => decide (i%g = r)) (sites q) := by
  have eq := unshift (by omega) hd h r
  rw [Int.emod_eq_of_lt lo (by omega : r < 2*g)] at eq
  change run g _ _ (idx r g false) = run g _ _ (idx r g false) at eq
  rw [at_pair hg lo hi, at_pair hg lo hi, Bool.false_xor, Bool.false_xor] at eq
  have inject (a b : Bool) (e : idx r g a = idx r g b) : a = b := by
    cases a <;> cases b <;> simp [idx] at e ⊢ <;> omega
  exact inject _ _ eq

theorem periodic (hg : 0 < g) (hd : drift p = drift q)
    (h : Agree g (2*g) p q) (f : Int → Bool) :
    parity (fun i => f (i%g)) (sites p) = parity (fun i => f (i%g)) (sites q) := by
  let take (n : Nat) := fun i : Int => if i%g < n then f (i%g) else false
  have start (l : List Int) : parity (take 0) l = false := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      have le := Int.emod_nonneg j (by omega : g ≠ 0)
      rw [parity, ih]
      simp [take, Int.not_lt.mpr le]
  have tally (n : Nat) (bound : (n : Int) ≤ g) :
      parity (take n) (sites p) = parity (take n) (sites q) := by
    induction n with
    | zero => rw [start, start]
    | succ n ih =>
      have prev := ih (by omega)
      by_cases yes : f n = true
      · have expand : take (n+1) = fun i => take n i ^^ decide (i%g = (n : Int)) := by
          funext i
          by_cases a : i%g = (n : Int)
          · simp [take, a, yes]
            omega
          · have e : i%g < ((n+1 : Nat) : Int) ↔ i%g < n := by omega
            simp only [take, e, a, decide_false, Bool.xor_false]
        rw [expand, parity_sum, parity_sum, prev,
          residue_parity hg hd h (by omega : 0 ≤ (n : Int)) (by omega)]
      · have eq : take (n+1) = take n := by
          funext i
          by_cases a : i%g = (n : Int)
          · simp [take, a, Bool.eq_false_iff.mpr yes]
          · have e : i%g < ((n+1 : Nat) : Int) ↔ i%g < n := by omega
            simp only [take, e]
        rw [eq, prev]
  have full : take g.toNat = fun i => f (i%g) := by
    funext i
    have := Int.emod_lt_of_pos i hg
    exact if_pos (by omega)
  have eq := tally g.toNat (by omega)
  rwa [full] at eq

-- The selected third bit counts exchanges strictly beyond half of
-- the final signed displacement. It is also defined for negative drift.
def above (a i : Int) : Bool := decide (a < 2*i)

def bit (w : Word) := parity (above (drift w)) (sites w)

def outer (g a i : Int) : Bool := decide (g ≤ 2*i-a ∨ 2*i-a < -g)

def flag (g : Int) (w : Word) := parity (outer g (drift w)) (sites w)

private def cyclic (g a i : Int) : Bool :=
  let x := (2*i-a)%(2*g)
  decide (0 < x ∧ x < g)

private theorem decomposition {a i : Int} (hg : 3 ≤ g)
    (lo : -g-1 ≤ 2*i-a) (hi : 2*i-a ≤ g+1) :
    above a i = (outer g a i ^^ cyclic g a (i%g)) := by
  have eq : (2*(i%g)-a)%(2*g) = (2*i-a)%(2*g) := by
    rw [← Int.mul_emod_mul_of_pos i g (by decide : (0 : Int) < 2), Int.emod_sub_emod]
  have bx (u v : Bool) : (u ^^ v) = true ↔ (u = true ∧ v = false) ∨ (u = false ∧ v = true) := by cases u <;> cases v <;> decide
  simp only [above, outer, cyclic, eq]
  by_cases nonneg : 0 ≤ 2*i-a
  · rw [Int.emod_eq_of_lt nonneg (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [bx, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [bx, decide_eq_true_eq, decide_eq_false_iff_not]
    omega

private theorem split_bit (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+2) :
    bit p = (flag g p ^^ parity (fun i => cyclic g (drift p) (i%g)) (sites p)) := by
  unfold bit flag
  rw [← parity_sum]
  apply parity_congr
  intro i mem
  have := (bounds p).2.2 i mem
  have := List.length_pos_of_mem mem
  exact decomposition hg (by omega) (by omega)

theorem flag_iff (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (hq : (q.length : Int) ≤ g+2) (hd : drift p = drift q) (h : Agree g (2*g) p q) :
    bit p = bit q ↔ flag g p = flag g q := by
  rw [split_bit hg hp, split_bit hg hq, hd, periodic (by omega) hd h, Bool.xor_left_inj]

#print axioms flag_iff
end Repair
