import discovery.representation.proofs.Six
import discovery.representation.proofs.Opposite

/- The first expression pair in R03/fit.jsonl, frozen before transfer.
   It reads exactly the two R02 registers and the supplied gap. -/
namespace Readout
open RingTest (Word Op drift sites bounds wrap)
open RingTest.Op
open Six (reflected)
open Offset
open Opposite (mark)

def bit (g : Int) (w : Word) : Bool :=
  decide (drift w = reflected w ∨ (drift w < g ∧ reflected w < g))

def tag (g : Int) (w : Word) := (decide (drift w < 0), bit g w)

-- Describe the second R02 register with an arbitrary starting value.
def fold (w : Word) (b : Int) : Int :=
  w.foldl (fun x op => match op with
    | L => x-1
    | R => x+1
    | S => -x) b

theorem no_swap (w : Word) (h : sites w = []) (b : Int) :
    fold w b = b - drift w := by
  induction w generalizing b with
  | nil => simp [fold, drift]
  | cons op w ih =>
    cases op <;> simp [sites] at h
    · change fold w (b-1) = _
      rw [ih h, drift]
      omega
    · change fold w (b+1) = _
      rw [ih h, drift]
      omega

theorem one_swap (w : Word) {i : Int} (h : sites w = [i]) (b : Int) :
    fold w b = 2*i - drift w - b := by
  induction w generalizing b i with
  | nil => simp [sites] at h
  | cons op w ih =>
    cases op
    · change fold w (b-1) = _
      rw [sites] at h
      obtain ⟨j,hj,rfl⟩ := List.map_eq_singleton_iff.mp h
      rw [ih hj, drift]
      omega
    · change fold w (b+1) = _
      rw [sites] at h
      obtain ⟨j,hj,rfl⟩ := List.map_eq_singleton_iff.mp h
      rw [ih hj, drift]
      omega
    · change fold w (-b) = _
      simp only [sites, List.cons.injEq] at h
      rw [no_swap w h.2, drift]
      omega

private theorem bound (w : Word) (b : Int) :
    let r := (w.length : Int) - (sites w).length
    (fold w b ≤ r+b ∨ fold w b ≤ r-b) ∧
    (-r+b ≤ fold w b ∨ -r-b ≤ fold w b) := by
  induction w generalizing b with
  | nil => simp [sites, fold]
  | cons op w ih =>
    cases op
    · simp only [List.length_cons, sites, List.length_map]
      have h := ih (b-1)
      rw [show fold (L :: w) b = fold w (b-1) by rfl]
      omega
    · simp only [List.length_cons, sites, List.length_map]
      have h := ih (b+1)
      rw [show fold (R :: w) b = fold w (b+1) by rfl]
      omega
    · simp only [List.length_cons, sites]
      have h := ih (-b)
      rw [show fold (S :: w) b = fold w (-b) by rfl]
      omega

variable {g : Int} {p q : Word}

-- Usually the learned bit complements the earlier analytic mark.
-- They coincide on certain large rotations and two special swap addresses.
private def Boundary (g : Int) (w : Word) : Prop :=
  (g ≤ drift w ∨ drift w ≤ -g) ∧
  ∀ i ∈ sites w, drift w = g ∧ (i = 0 ∨ i = g)

private theorem polarity (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+1) :
    bit g p = mark g p ↔ Boundary g p := by
  have bp := bounds p
  have fb := bound p 0
  change decide (drift p = fold p 0 ∨ (drift p < g ∧ fold p 0 < g)) = _ ↔ _
  by_cases none : (sites p).length = 0
  · have nil := List.eq_nil_of_length_eq_zero none
    rw [no_swap p nil]
    simp only [mark, nil, List.any_nil, decide_eq_false_iff_not, Boundary,
      List.not_mem_nil, false_implies, implies_true, and_true]
    omega
  by_cases single : (sites p).length = 1
  · obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp single
    have := bp.2.2 i (by simp [hi])
    rw [one_swap p hi]
    simp only [mark, hi, List.any_cons, List.any_nil, Bool.or_false, decide_eq_decide,
      Boundary, List.mem_singleton, forall_eq]
    omega
  · have off : mark g p = false := by
      apply List.any_eq_false.mpr
      intro i mem e
      have := bp.2.2 i mem
      have := of_decide_eq_true e
      omega
    rw [off, decide_eq_false_iff_not]
    unfold Boundary
    omega

-- A matching order and sign cannot cross the boundary. A different drift
-- would require the other trace to visit both -1 and 1 with two rotations.
private theorem preserve (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+1)
    (hq : (q.length : Int) ≤ g+1) (h : Agree g (2*g) p q)
    (sign : drift p < 0 ↔ drift q < 0) (edge : Boundary g p) : Boundary g q := by
  have bp := bounds p
  have bq := bounds q
  obtain ⟨large, addresses⟩ := edge
  have hd : drift p = drift q := by
    apply Classical.byContradiction
    intro ne
    have gap : g ≤ drift p - drift q ∨ g ≤ drift q - drift p := by
      apply Classical.byContradiction
      intro small
      exact ne (close (by omega) (by omega) (Opposite.congruent h))
    have cost : g ≤ ((sites p).length : Int) + (sites q).length := by
      by_cases lt : drift q < drift p
      · exact Opposite.budget hg h lt (by omega)
      · have := Opposite.budget (p := q) (q := p) hg (fun x => (h x).symm)
          (by omega) (by omega)
        omega
    have cover (x : Int) : ∃ i ∈ sites p ++ sites q, i%g = x%g := by
      by_cases lt : drift q < drift p
      · exact Opposite.cover h lt (by omega) x
      · obtain ⟨i,hi,e⟩ := Opposite.cover (p := q) (q := p) (fun y => (h y).symm)
          (by omega) (by omega) x
        exact ⟨i, by simpa only [List.mem_append, or_comm] using hi, e⟩
    have hit (x : Int) (hx : x = 1 ∨ x = -1) : x ∈ sites q := by
      obtain ⟨i,hi,e⟩ := cover x
      rcases List.mem_append.mp hi with a | b
      · have : i%g = 0%g := by
          rcases (addresses i a).2 with rfl | rfl <;> simp
        have := close (by omega) (by omega) (this.symm.trans e)
        omega
      · have := bq.2.2 i b
        have eq := close (by omega) (by omega) e
        exact eq ▸ b
    have l := hit 1 (.inl rfl)
    have r := hit (-1) (.inr rfl)
    have := bq.2.2 _ l
    have := bq.2.2 _ r
    exact Opposite.narrow q (by omega) (by omega) ⟨l,r⟩
  refine ⟨by omega, ?_⟩
  intro i mem
  have bi := bq.2.2 i mem
  have := List.length_pos_of_mem mem
  obtain ⟨j, e⟩ := List.length_eq_one_iff.mp (show (sites q).length = 1 by omega)
  simp only [e, List.mem_singleton] at mem
  subst j
  apply Classical.byContradiction
  intro bad
  have fixed : run g (wrap (2*g)) (sites p) (i%(2*g)) = i%(2*g) := by
    apply stays
    rintro y ⟨u, hu, hxy⟩ eq
    have where_u := addresses u hu
    have inside : 0 < i ∧ i < g := by omega
    unfold wrap at eq
    have := close (by omega) (by omega) eq
    omega
  have eq := unshift (by omega) hd h i
  rw [fixed, e] at eq
  simp only [run, RingTest.flip, wrap, if_true] at eq
  have := close (by omega) (by omega) eq
  omega

-- The two bits need not equal the previous construction pointwise.
-- Conditional on the starting order, their partitions coincide.
theorem exact_tag (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+1)
    (hq : (q.length : Int) ≤ g+1) (h : Agree g (2*g) p q) :
    tag g p = tag g q ↔ ∀ m, 2*g < m → Agree g m p q := by
  rw [← Opposite.exact_tag hg hp hq h]
  simp only [tag, Opposite.tag, Prod.mk.injEq, decide_eq_decide]
  apply and_congr_right
  intro sign
  have sync : Boundary g p ↔ Boundary g q :=
    ⟨preserve hg hp hq h sign, preserve hg hq hp (fun x => (h x).symm) sign.symm⟩
  rw [← polarity hg hp, ← polarity hg hq] at sync
  cases a : bit g p <;> cases b : bit g q <;>
    cases c : mark g p <;> cases d : mark g q <;> simp_all

#print axioms exact_tag
end Readout
