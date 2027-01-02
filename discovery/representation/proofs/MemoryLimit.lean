import discovery.representation.proofs.AffineLimit
import discovery.representation.proofs.Anonymity

/- A uniform collision for the inherited counters, followed by a
   stronger obstruction when two additional suffix moves are allowed. -/
namespace MemoryLimit
open RingTest (Word Op sites drift wrap)
open RingTest.Op
open Offset
open AffineLimit (Register read act select)
open AffineLimit.Slope

def turns (k : Nat) (w : Word) := List.replicate k L ++ w

def early (k : Nat) : Word := S :: turns k (S :: turns k [])
def late (k : Nat) : Word := turns k (S :: turns k [S])

theorem lengths (k : Nat) :
    (early k).length = 2*k+2 ∧ (late k).length = 2*k+2 := by
  simp [early, late, turns]
  omega

private theorem translate (k : Nat) (w : Word) :
    drift (turns k w) = drift w + k ∧ sites (turns k w) = (sites w).map (· + (k : Int)) := by
  induction k with
  | zero => simp [turns]
  | succ k ih =>
    rw [show turns (k+1) w = L :: turns k w by simp [turns,List.replicate_succ]]
    simp only [drift, sites, ih.1, ih.2, List.map_map, Function.comp_def]
    refine ⟨by omega, ?_⟩
    congr 1
    funext i
    omega

private theorem shape (k : Nat) :
    drift (early k) = 2*(k : Int) ∧ drift (late k) = 2*(k : Int) ∧
    sites (early k) = [0,(k : Int)] ∧ sites (late k) = [(k : Int),2*(k : Int)] := by
  simp [early, late, drift, sites, (translate _ _).1, (translate _ _).2]
  omega

private theorem exchange (a b c d x : Int)
    (ab : a < b) (bc : b < c) (cd : c < d) :
    RingTest.flip b d (RingTest.flip a c x) = RingTest.flip c a (RingTest.flip b d x) := by
  unfold RingTest.flip
  grind

theorem start (k : Nat) (hk : 0 < k) :
    Agree (2*k : Int) (4*k) (early k) (late k) := by
  obtain ⟨a,b,c,d⟩ := shape k
  intro x
  have reduce (y : Int) (h : 0 ≤ y ∧ y < 4*(k : Int)) :
      y%(4*(k : Int)) = y := Int.emod_eq_of_lt h.1 h.2
  simp only [position, a,b,c,d,run,wrap, Int.zero_add, Int.zero_emod,
    show 2*(k : Int)+2*k = 4*k by omega, Int.emod_self,
    reduce k (by omega), reduce (2*k) (by omega), reduce (k+2*k) (by omega)]
  rw [exchange _ _ _ _ _ (by omega) (by omega) (by omega)]

theorem split_next (k : Nat) (hk : 0 < k) :
    ¬ Agree (2*k : Int) (4*k+1) (early k) (late k) := by
  obtain ⟨a,b,c,d⟩ := shape k
  intro h
  have eq := unshift (by omega) (a.trans b.symm) h 0
  have reduce (y : Int) (h : 0 ≤ y ∧ y < 4*(k : Int)+1) :
      y%(4*(k : Int)+1) = y := Int.emod_eq_of_lt h.1 h.2
  simp only [c,d,run,wrap,Int.zero_add,Int.zero_emod,
    reduce k (by omega),reduce (2*k) (by omega),reduce (k+2*k) (by omega),
    reduce (2*k+2*k) (by omega), RingTest.flip] at eq
  grind

private theorem inherited (k : Nat) (w : Word) (b : Int) :
    Anonymity.count false (turns k w) b = Anonymity.count false w (b+k) := by
  induction k generalizing b with
  | zero => simp [turns]
  | succ k ih =>
    rw [show turns (k+1) w = L :: turns k w by simp [turns,List.replicate_succ]]
    change Anonymity.count false (turns k w) (b+1) = _
    rw [ih,show b+1+k = b+((k+1 : Nat) : Int) by omega]

-- Even a perfect replacement for the R04 readout cannot help at even gaps.
theorem even_gap (k : Nat) (hk : 2 ≤ k) :
    ∃ p q : Word, p.length = 2*k+2 ∧ q.length = 2*k+2 ∧
      Agree (2*k : Int) (4*k) p q ∧ drift p = drift q ∧
      Anonymity.count false p 0 = Anonymity.count false q 0 ∧
      ¬ Agree (2*k : Int) (4*k+1) p q := by
  obtain ⟨a,b,_⟩ := shape k
  refine ⟨early k,late k,(lengths k).1,(lengths k).2,start k (by omega),
    a.trans b.symm,?_,split_next k (by omega)⟩
  have stepS (w : Word) (x : Int) :
      Anonymity.count false (S :: w) x = Anonymity.count false w (0-x) := rfl
  simp only [early, late, stepS, inherited]
  change (0 : Int) - (0-0+k) + k = 0 - (0-(0+k)+k)
  omega

-- Append the same two moves. They are bijections for every ring size.
def finish (w : Word) := w ++ [L,S]

private theorem position_finish (g n : Int) (w : Word) (x : Int) :
    position g n (finish w) x =
     RingTest.flip (0%n) (g%n) ((position g n w x-1)%n) := by
  simp only [finish, index_semantics, List.foldl_append, List.foldl_cons,
    List.foldl_nil, step, Int.emod_emod]

theorem same_finish (g n : Int) (p q : Word) :
    Agree g n (finish p) (finish q) ↔ Agree g n p q := by
  have involution (x : Int) : RingTest.flip (0%n) (g%n)
      (RingTest.flip (0%n) (g%n) x) = x := by
    unfold RingTest.flip
    grind
  constructor
  · intro h x
    have e := h x
    rw [position_finish, position_finish] at e
    have f := congrArg (RingTest.flip (0%n) (g%n)) e
    rw [involution, involution, Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show position g n p x-1-(position g n q x-1) =
        position g n p x - position g n q x by omega,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero] at f
    simpa only [position,Int.emod_emod] using f
  · intro h x
    rw [position_finish, position_finish, h x]

private def rotate (r : Register) (k : Nat) (x : Int) :=
  (List.replicate k L).foldl (AffineLimit.step r) x

private theorem twice (r : Register) (hl : select r.slopes L ≠ zero) (k : Nat) :
    ∃ t, ∀ x, rotate r (2*k) x = x+t := by
  induction k with
  | zero => exact ⟨0,fun x => by simp [rotate]⟩
  | succ k ih =>
    obtain ⟨t,prev⟩ := ih
    have advance (x : Int) : rotate r (2*(k+1)) x =
        rotate r (2*k) (AffineLimit.step r (AffineLimit.step r x L) L) := by
      simp only [rotate,show 2*(k+1) = 2*k+1+1 by omega,List.replicate_succ,List.foldl_cons]
    cases s : select r.slopes L with
    | zero => exact False.elim (hl s)
    | neg =>
      refine ⟨t,?_⟩
      intro x
      rw [advance,prev]
      simp only [AffineLimit.step,s,act]
      omega
    | pos =>
      refine ⟨t+2*r.offset L,?_⟩
      intro x
      rw [advance,prev]
      simp only [AffineLimit.step,s,act]
      omega

private theorem read_finish (r : Register) (w : Word) :
    read r (finish w) = AffineLimit.step r (AffineLimit.step r (read r w) L) S := by
  simp only [AffineLimit.read,finish,List.foldl_append,List.foldl_cons,List.foldl_nil]

-- If a register can reset, the common suffix overwrites it. Otherwise
-- an even run of turns is a translation, and the two expressions coincide.
theorem erased (r : Register) (k : Nat) :
    read r (finish (early (2*k))) = read r (finish (late (2*k))) := by
  rw [read_finish, read_finish]
  by_cases resetL : select r.slopes L = zero
  · simp only [AffineLimit.step, resetL, act]
  by_cases resetS : select r.slopes S = zero
  · simp only [AffineLimit.step, resetS, act]
  obtain ⟨t,eq⟩ := twice r resetL k
  suffices h : read r (early (2*k)) = read r (late (2*k)) by rw [h]
  simp only [early,late,turns,AffineLimit.read,List.foldl_append,List.foldl_cons,List.foldl_nil]
  unfold rotate at eq
  rw [eq,eq,eq,eq]
  unfold AffineLimit.step
  cases s : select r.slopes S with
  | zero => exact False.elim (resetS s)
  | neg => simp only [act]; omega
  | pos => simp only [act]; omega

-- Any family of independent registers, with arbitrary integer offsets
-- and initial values, and any final readout. The words have length g+4.
theorem arbitrary_family {ι α : Type} (registers : ι → Register) (f : (ι → Int) → α)
    (k : Nat) (hk : 1 ≤ k) :
    ∃ p q : Word, p.length = 4*k+4 ∧ q.length = 4*k+4 ∧
      Agree (4*k : Int) (8*k) p q ∧
      f (fun i => read (registers i) p) = f (fun i => read (registers i) q) ∧
      ¬ Agree (4*k : Int) (8*k+1) p q := by
  refine ⟨finish (early (2*k)), finish (late (2*k)),?_,?_,?_,?_,?_⟩
  · simp [finish, (lengths _).1]
    omega
  · simp [finish, (lengths _).2]
    omega
  · rw [same_finish]
    have a := start (2*k) (by omega)
    rw [show 2*((2*k : Nat) : Int) = 4*k by omega,
        show 4*((2*k : Nat) : Int) = 8*k by omega] at a
    exact a
  · exact congrArg f (funext fun i => erased (registers i) k)
  · rw [same_finish]
    have a := split_next (2*k) (by omega)
    rw [show 2*((2*k : Nat) : Int) = 4*k by omega,
        show 4*((2*k : Nat) : Int) = 8*k by omega] at a
    exact a

#print axioms even_gap
#print axioms arbitrary_family
end MemoryLimit
