import discovery.representation.proofs.Repair
import discovery.representation.proofs.Six

/- The first two R05 training cells with more than four futures.
   The five-symbol compressor is a post hoc finite proof certificate.
   It uses the starting order, as permitted for separately computed tags. -/
namespace Small
open RingTest (Word Op drift)
open RingTest.Op
open Offset
open Repair (bit)

def six (w : Word) : Nat :=
  (if 2 ≤ drift w then 4 else if -1 ≤ drift w then 2 else 0) + (bit w).toNat

theorem six_lt (w : Word) : six w < 6 := by
  cases e : bit w <;> simp [six,e] <;> grind

theorem six_iff (p q : Word) : six p = six q ↔ Repair.tag p = Repair.tag q := by
  cases a : bit p <;> cases b : bit q <;>
    simp only [six, Repair.tag, Prod.mk.injEq, decide_eq_decide, a, b,
      Bool.toNat_true, Bool.toNat_false] <;> grind

def sixTag (w : Word) : Fin 6 := ⟨six w,six_lt w⟩

theorem six_exact {g : Int} {p q : Word} (hg : 3 ≤ g)
    (hp : (p.length : Int) ≤ g+2) (hq : (q.length : Int) ≤ g+2)
    (h : Agree g (2*g) p q) :
    sixTag p = sixTag q ↔ ∀ m, 2*g < m → Agree g m p q := by
  rw [← Repair.exact_tag hg hp hq h, ← six_iff]
  exact Fin.ext_iff

def three : List Word :=
  [[L,L,S],[L,S,R,S,R],[R,R,R,R,S],[R,S,L,L,L],[R,S,R,R,R],[S,R,R,S,L]]

def four : List Word :=
  [[L,L,L,S,L,S],[L,L,S,R,S,R],[R,S,R,R,R,S],[S,L,L,L,S,L],[S,R,S,R,R,R]]

def test (g n : Nat) (p q : Word) : Bool :=
  (List.range n).all fun x => position g n p x == position g n q x

theorem test_iff {g n : Nat} (hn : 0 < n) (p q : Word) :
    test g n p q = true ↔ Agree g n p q := by
  simp only [test, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h x
    have hx := Int.emod_nonneg x (by omega : (n : Int) ≠ 0)
    have lt := Int.emod_lt_of_pos x (by omega : 0 < (n : Int))
    have e := h (x%n).toNat (by omega)
    unfold position at *
    rw [Int.toNat_of_nonneg hx, Int.emod_emod] at e
    exact e
  · exact fun h x _ => h x

def Safe {α : Type} (g : Nat) (f : Word → α) : Prop :=
  ∀ p q : Word, p.length ≤ g+2 → q.length ≤ g+2 → Agree g (2*g) p q →
    f p = f q → ∀ m, 2*(g : Int) < m → Agree g m p q

private def apart (g : Nat) (p q : Word) : Prop :=
  p.length ≤ g+2 ∧ q.length ≤ g+2 ∧ test g (2*g) p q = true ∧
    test g (2*g+1) p q = false

private instance (g : Nat) (p q : Word) : Decidable (apart g p q) := by
  unfold apart
  infer_instance

private theorem lower {α : Type} {g : Nat} (hg : 0 < g) (f : Word → α) (safe : Safe g f)
    (ws : List Word) (check : ws.Pairwise (apart g)) : (ws.map f).Nodup := by
  apply List.pairwise_map.mpr
  apply check.imp
  intro p q facts eq
  obtain ⟨hp,hq,small,big⟩ := facts
  have a := (test_iff (by omega : 0 < 2*g) p q).mp small
  have h := safe p q hp hq (by simpa using a) eq (2*g+1 : Nat) (by omega)
  have b := (test_iff (by omega : 0 < 2*g+1) p q).mpr h
  simp [big] at b

set_option maxHeartbeats 3000000 in
theorem six_necessary {α : Type} (f : Word → α) (safe : Safe 3 f) :
    (three.map f).length = 6 ∧ (three.map f).Nodup := by
  exact ⟨by rw [List.length_map]; decide, lower (by decide) f safe three (by decide +kernel)⟩

set_option maxHeartbeats 3000000 in
theorem five_necessary {α : Type} (f : Word → α) (safe : Safe 4 f) :
    (four.map f).length = 5 ∧ (four.map f).Nodup := by
  exact ⟨by rw [List.length_map]; decide, lower (by decide) f safe four (by decide +kernel)⟩

-- Index by the position of label one, and which half contains labels
-- two and three. Each entry gives a code absent in that starting cell.
def missingAt (x y z : Int) : Nat :=
  let key := 4*x.toNat + (if 4 ≤ y then 2 else 0) + (if 4 ≤ z then 1 else 0)
  [0,4,4,2, 0,1,0,3, 0,0,1,0, 2,2,2,2,
   2,2,3,2, 0,2,3,2, 0,0,2,2, 1,2,2,2].getD key 0

def missing (w : Word) : Nat :=
  missingAt (position 4 8 w 1) (position 4 8 w 2) (position 4 8 w 3)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 25000000 in
private theorem checked : (Six.words 6).all (fun w =>
    decide (missing w < 5 ∧ six w ≠ missing w)) = true := by
  decide +kernel

private theorem valid {w : Word} (hw : w.length ≤ 6) :
    missing w < 5 ∧ six w ≠ missing w :=
  of_decide_eq_true (List.all_eq_true.mp checked w (Six.listed 6 w hw))

def five (w : Word) : Fin 5 :=
  ⟨(if six w = 5 then missing w else six w)%5, Nat.mod_lt _ (by decide)⟩

theorem five_exact {p q : Word} (hp : p.length ≤ 6) (hq : q.length ≤ 6)
    (h : Agree 4 8 p q) :
    five p = five q ↔ ∀ m, 8 < m → Agree 4 m p q := by
  have eq : missing p = missing q := by simp only [missing, h 1, h 2, h 3]
  have bridge : six p = six q ↔ ∀ m, 8 < m → Agree 4 m p q := by
    rw [six_iff]
    exact Repair.exact_tag (g := 4) (by decide) (by omega) (by omega) h
  rw [← bridge, Fin.ext_iff]
  have := valid hp
  have := valid hq
  have := six_lt p
  have := six_lt q
  simp only [five]
  split <;> split <;> omega

#print axioms six_necessary
#print axioms five_necessary
#print axioms five_exact
#print axioms six_exact
end Small
