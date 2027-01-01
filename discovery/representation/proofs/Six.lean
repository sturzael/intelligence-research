import discovery.representation.proofs.Horizon

/- S in the shared syntax is X, the exchange of positions zero and two.
   The formulas and the seven-state table below are transcribed from the
   frozen fits. Equality at every larger size is proved for each tag. -/
namespace Six
open RingTest (Op Word drift)
open RingTest.Op
open Offset

def machine (w : Word) : Nat :=
  w.foldl (fun state op => match op with
    | L => [1,2,0,4,3,6,5].getD state 0
    | R => [2,0,1,4,3,6,5].getD state 0
    | S => [0,3,5,1,4,2,6].getD state 0) 0

def reflected (w : Word) : Int :=
  w.foldl (fun x op => match op with
    | L => x-1
    | R => x+1
    | S => -x) 0

-- The other two fitted bits are drift > 0 and drift < 0.
-- Their joint value is ternary, so the full tag has at most six values.
def tag (w : Word) : Bool × Fin 3 :=
  (decide (reflected w < 0), if drift w > 0 then 1 else if drift w < 0 then 2 else 0)

def same (n : Nat) (p q : Word) : Bool :=
  (List.range n).all (fun x => position 2 n p x == position 2 n q x)

theorem same_iff {n : Nat} (hn : 0 < n) (p q : Word) :
    same n p q = true ↔ Agree 2 n p q := by
  simp only [same, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h x
    have hx := Int.emod_nonneg x (by omega : (n : Int) ≠ 0)
    have lt := Int.emod_lt_of_pos x (by omega : 0 < (n : Int))
    have e := h (x%n).toNat (by omega)
    unfold position at *
    rw [Int.toNat_of_nonneg hx, Int.emod_emod] at e
    exact e
  · exact fun h x _ => h x

def words : Nat → List Word
  | 0 => [[]]
  | d+1 => [] :: [L,R,S].flatMap (fun op => (words d).map (op :: ·))

theorem listed (d : Nat) (w : Word) (h : w.length ≤ d) : w ∈ words d := by
  induction d generalizing w with
  | zero => simp [words, List.eq_nil_of_length_eq_zero (by omega : w.length = 0)]
  | succ d ih =>
    cases w with
    | nil => simp [words]
    | cons op w =>
      rw [words]
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨op, ?_, List.mem_map.mpr ⟨w, ih w ?_, rfl⟩⟩
      · cases op <;> simp
      · simpa using h

def check (p q : Word) : Bool :=
  if same 4 p q then
    let stable := same 5 p q && same 6 p q && same 7 p q && same 8 p q
    ((tag p == tag q) == stable) && ((machine p == machine q) == stable)
  else true

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem grid : (words 3).all (fun p => (words 3).all (check p)) = true := by
  decide +kernel

-- Completeness as well as safety, conditional on the four-tile match.
theorem exact_tags {p q : Word} (hp : p.length ≤ 3) (hq : q.length ≤ 3)
    (h : Agree 2 4 p q) :
    (tag p = tag q ↔ ∀ m, 4 < m → Agree 2 m p q) ∧
    (machine p = machine q ↔ ∀ m, 4 < m → Agree 2 m p q) := by
  have row := List.all_eq_true.mp grid p (listed 3 p hp)
  have cell := List.all_eq_true.mp row q (listed 3 q hq)
  have finite : (same 5 p q && same 6 p q && same 7 p q && same 8 p q) = true ↔
      ∀ m, 4 < m → Agree 2 m p q := by
    rw [finite_iff (b := 8) hp hq (by decide) (by decide) (by decide)]
    simp only [Bool.and_eq_true, same_iff (by decide : 0 < 5), same_iff (by decide : 0 < 6),
      same_iff (by decide : 0 < 7), same_iff (by decide : 0 < 8)]
    constructor
    · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩ m lo hi
      have cases : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases cases with rfl | rfl | rfl | rfl <;> assumption
    · exact fun all => ⟨⟨⟨all 5 (by decide) (by decide), all 6 (by decide) (by decide)⟩,
        all 7 (by decide) (by decide)⟩, all 8 (by decide) (by decide)⟩
  have eq4 := (same_iff (by decide : 0 < 4) p q).mpr h
  simp only [check, eq4, if_true, Bool.and_eq_true, beq_iff_eq] at cell
  rw [← finite]
  constructor
  · rw [← cell.1, beq_iff_eq]
  · rw [← cell.2, beq_iff_eq]

def witnesses : List Word :=
  [[L,L,S], [L,S,R], [R,R,S], [R,S,L], [S,L,L], [S,R,R]]

private theorem separate : witnesses.Pairwise (fun p q =>
    p.length ≤ 3 ∧ q.length ≤ 3 ∧ same 4 p q = true ∧ same 5 p q = false) := by
  decide +kernel

-- Every safe tag, regardless of implementation, needs six distinct outputs.
theorem six_necessary {α : Type} (f : Word → α)
    (safe : ∀ p q : Word, p.length ≤ 3 → q.length ≤ 3 → Agree 2 4 p q →
      f p = f q → ∀ m, 4 < m → Agree 2 m p q) :
    (witnesses.map f).length = 6 ∧ (witnesses.map f).Nodup := by
  refine ⟨by rw [List.length_map]; decide, List.pairwise_map.mpr (separate.imp ?_)⟩
  intro p q facts eq
  obtain ⟨hp,hq,s4,s5⟩ := facts
  have h := safe p q hp hq ((same_iff (by decide : 0 < 4) p q).mp s4) eq 5 (by decide)
  have e := (same_iff (by decide : 0 < 5) p q).mpr h
  simp [s5] at e

-- No function of token counts alone can be safe, even with unbounded output.
theorem order_matters {α : Type} (f : Word → α)
    (blind : f [L,L,S] = f [S,L,L]) :
    ∃ p q : Word, p.length ≤ 3 ∧ q.length ≤ 3 ∧ Agree 2 4 p q ∧
      f p = f q ∧ ¬ Agree 2 5 p q := by
  exact ⟨[L,L,S], [S,L,L], by decide, by decide,
    (same_iff (by decide : 0 < 4) _ _).mp (by decide), blind,
    fun h => absurd ((same_iff (by decide : 0 < 5) _ _).mpr h) (by decide)⟩

#print axioms exact_tags
#print axioms six_necessary
#print axioms order_matters
end Six
