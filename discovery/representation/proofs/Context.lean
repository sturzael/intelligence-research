import discovery.representation.proofs.Readout

/- A limit on what can be computed from the fixed two registers. Equal
   pairs of readings sometimes require opposite decisions in different tasks. -/
namespace Context
open RingTest (Word Op drift sites wrap)
open RingTest.Op
open Six (reflected)
open Offset
open Readout (fold)

private theorem append (p q : Word) :
    drift (p ++ q) = drift p + drift q ∧
    sites (p ++ q) = sites p ++ (sites q).map (· + drift p) := by
  induction p with
  | nil => simp [drift, sites]
  | cons op p ih =>
    cases op <;> simp only [List.cons_append, drift, sites, ih.1, ih.2,
      List.map_append, List.map_map, Function.comp_def]
    · exact ⟨by omega, by congr 2; funext x; omega⟩
    · exact ⟨by omega, by congr 2; funext x; omega⟩
    · simp

def left (k : Nat) : Word := List.replicate k L ++ S :: List.replicate k R
def right (k : Nat) : Word := List.replicate k R ++ S :: List.replicate k L

private theorem shape (k : Nat) :
    drift (left k) = 0 ∧ drift (right k) = 0 ∧
    sites (left k) = [(k : Int)] ∧ sites (right k) = [-(k : Int)] := by
  have turns : drift (List.replicate k L) = k ∧ drift (List.replicate k R) = -(k : Int) ∧
      sites (List.replicate k L) = [] ∧ sites (List.replicate k R) = [] := by
    induction k with
    | zero => simp [sites, drift]
    | succ k ih =>
      simp [List.replicate_succ, sites, drift, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
      omega
  simp [left, right, (append _ _).1, (append _ _).2, sites, drift,
    turns.1, turns.2.1, turns.2.2.1, turns.2.2.2]
  omega

private theorem readings (k : Nat) :
    reflected (left k) = 2*(k : Int) ∧ reflected (right k) = -(2*(k : Int)) := by
  obtain ⟨a,b,c,d⟩ := shape k
  change fold _ 0 = _ ∧ fold _ 0 = _
  rw [Readout.one_swap _ c, Readout.one_swap _ d, a, b]
  omega

private theorem small (k : Nat) (hk : 2 ≤ k) :
    Agree (2*k : Int) (2*(2*k : Int)) (left k) (right k) := by
  intro x
  obtain ⟨a,b,c,d⟩ := shape k
  have neg : -(k : Int)%(2*(2*k)) = k + 2*(k : Int) := by
    have eq := Int.add_emod_right (a := -(k : Int)) (b := 2*(2*k))
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at eq
    omega
  simp only [position, a, b, c, d, run, wrap, neg,
    show -(k : Int) + 2*k = k by omega,
    Int.emod_eq_of_lt (by omega : 0 ≤ (k : Int) + 2*k) (by omega : (k : Int)+2*k < 2*(2*k))]
  unfold RingTest.flip
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ (k : Int)) (by omega : (k : Int) < 2*(2*k))]
  split <;> split <;> try omega
  all_goals split <;> omega

-- At a larger gap the two exchanges have disjoint endpoints.
private theorem large (k : Nat) (h : Int) (hk : 2 ≤ k) (hh : 2*(k : Int) < h) :
    Agree h (2*h) (S :: left k) (left k ++ [S]) := by
  intro x
  obtain ⟨a,_,c,_⟩ := shape k
  simp only [position, (append _ _).1, (append _ _).2, sites, drift, c, a,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, Int.add_zero,
    run, wrap, Int.zero_emod, Int.zero_add,
    Int.emod_eq_of_lt (by omega : 0 ≤ (k : Int)) (by omega : (k : Int) < 2*h),
    Int.emod_eq_of_lt (by omega : 0 ≤ h) (by omega : h < 2*h),
    Int.emod_eq_of_lt (by omega : 0 ≤ (k : Int)+h) (by omega : (k : Int)+h < 2*h)]
  unfold RingTest.flip
  repeat
    first | omega | split

-- The readout sees only the context code and the two integers. Its output
-- may be arbitrarily large. Exact means both no false merges and no false splits.
def Exact {α β : Type} (code : Int → α) (read : α → Int → Int → β) : Prop :=
  ∀ (g : Int), 3 ≤ g → ∀ p q : Word, (p.length : Int) ≤ g+1 → (q.length : Int) ≤ g+1 →
    Agree g (2*g) p q →
    (read (code g) (drift p) (reflected p) = read (code g) (drift q) (reflected q) ↔
      ∀ m, 2*g < m → Agree g m p q)

theorem distinct_context {α β : Type} {code : Int → α} {read : α → Int → Int → β}
    (ok : Exact code read) (k : Nat) (h : Int) (hk : 2 ≤ k) (hh : 2*(k : Int) < h) :
    code (2*k) ≠ code h := by
  intro collision
  have len : (left k).length = 2*k+1 ∧ (right k).length = 2*k+1 := by
    simp [left, right]
    omega
  obtain ⟨a,b,c,_⟩ := shape k
  obtain ⟨r,s⟩ := readings k
  have lo := ok (2*k) (by omega) (left k) (right k) (by omega) (by omega) (small k hk)
  rw [← Readout.exact_tag (by omega) (by omega) (by omega) (small k hk),
    collision, Readout.tag, Readout.tag, Readout.bit, Readout.bit, a,b,r,s] at lo
  have hi := ok h (by omega) (S :: left k) (left k ++ [S])
    (by simp only [List.length_cons, len.1]; omega)
    (by simp only [List.length_append, len.1, List.length_cons, List.length_nil]; omega)
    (large k h hk hh)
  rw [← Readout.exact_tag (by omega)
    (by simp only [List.length_cons, len.1]; omega)
    (by simp only [List.length_append, len.1, List.length_cons, List.length_nil]; omega)
    (large k h hk hh)] at hi
  have x : reflected (S :: left k) = 2*(k : Int) := by
    simpa only [reflected, List.foldl_cons, Int.neg_zero] using r
  have y : reflected (left k ++ [S]) = -(2*(k : Int)) := by
    simp only [reflected, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact congrArg Neg.neg r
  simp only [Readout.tag, Readout.bit, (append _ _).1, drift, a, Int.add_zero, x, y,
    Prod.mk.injEq, decide_eq_decide] at hi
  simp only [Prod.mk.injEq, decide_eq_decide] at lo
  have equal := hi.mpr ⟨trivial, by omega⟩
  have impossible := (lo.mp equal).2.mpr (.inr ⟨by omega, by omega⟩)
  omega

#print axioms distinct_context
end Context
