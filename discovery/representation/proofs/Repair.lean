import discovery.representation.proofs.Edge

/- The exact expression selected in both expanded-language R05 arms. -/
namespace Repair
open RingTest (Word Op sites drift bounds)
open RingTest.Op
open Offset

variable {g : Int} {p q : Word}

def tag (w : Word) : Bool × Bool × Bool :=
  (decide (2 ≤ drift w), decide (-1 ≤ drift w), bit w)

-- An extreme drift differing by g from another in the same bucket
-- leaves the shorter displacement exactly two turns to visit every residue.
private theorem short_walk (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (d : drift p = 2 ∨ drift p = -2)
    (count : g ≤ ((sites p).length : Int))
    (cover : ∀ x, ∃ i ∈ sites p, i%g = x%g) : bit p = true := by
  have bp := bounds p
  have hit (x : Int) (hx : 0 ≤ x ∧ 2*x ≤ drift p+2 ∨
      x ≤ 0 ∧ drift p-2 ≤ 2*x) : x ∈ sites p := by
    obtain ⟨i,mem,eq⟩ := cover x
    have := bp.2.2 i mem
    have e := close (by omega) (by omega) eq
    exact e ▸ mem
  have endgap : g = 3 := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨i,mem,eq⟩ := cover (if drift p = 2 then 3 else -3)
    have := bp.2.2 i mem
    split at eq <;> have := close (by omega) (by omega) eq <;> omega
  have len : (sites p).length = 3 := by omega
  have zero := hit 0 (by omega)
  have mid := hit (if drift p = 2 then 1 else -1) (by split <;> omega)
  have last := hit (drift p) (by omega)
  obtain ⟨x,y,z,e⟩ : ∃ x y z, sites p = [x,y,z] := by
    cases t : sites p with
    | nil => simp [t] at len
    | cons x xs =>
      cases xs with
      | nil => simp [t] at len
      | cons y ys =>
        rw [t,List.length_cons,List.length_cons] at len
        obtain ⟨z, ez⟩ := List.length_eq_one_iff.mp (show ys.length = 1 by omega)
        exact ⟨x,y,z,by rw [ez]⟩
  simp only [e, List.mem_cons, List.not_mem_nil, or_false] at zero mid last
  rcases d with d|d <;> simp [d] at mid last <;>
    simp only [bit, e, parity, above, d, Bool.xor_false] <;>
    rcases zero with h|h|h <;> rcases mid with a|a|a <;> rcases last with b|b|b <;>
    first | omega | (subst_vars; decide)

private theorem no_gap (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (hq : (q.length : Int) ≤ g+2) (h : Agree g (2*g) p q)
    (same : tag p = tag q) (lt : drift q < drift p) : False := by
  have bp := bounds p
  have bq := bounds q
  simp only [tag, Prod.mk.injEq, decide_eq_decide] at same
  have lower : g ≤ drift p-drift q := by
    apply Classical.byContradiction
    intro small
    have := close (by omega) (by omega) (Opposite.congruent h)
    omega
  have upper : drift p-drift q < 2*g := by omega
  have cost := Opposite.budget hg h lt upper
  have all := Opposite.cover h lt upper
  by_cases pos : drift p ≥ 2
  · have e := List.eq_nil_of_length_eq_zero (show (sites p).length = 0 by omega)
    simp only [e, List.nil_append] at all
    have yes := short_walk hg hq (by omega) (by omega) all
    have no : bit p = false := by simp [bit, e, parity]
    rw [no, yes] at same
    simp at same
  · have e := List.eq_nil_of_length_eq_zero (show (sites q).length = 0 by omega)
    simp only [e, List.append_nil] at all
    have yes := short_walk hg hp (by omega) (by omega) all
    have no : bit q = false := by simp [bit, e, parity]
    rw [no, yes] at same
    simp at same

theorem stable_drift (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (hq : (q.length : Int) ≤ g+2) (stable : ∀ m, 2*g < m → Agree g m p q) :
    drift p = drift q := by
  let m := 2*((g+2).toNat : Int) + g
  have hm : 2*g < m := by unfold m; omega
  exact recover_drift (d := (g+2).toNat) (by omega : p.length ≤ _)
    (by omega : q.length ≤ _) (by omega) (by unfold m; omega) (stable m hm)

theorem exact_tag (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (hq : (q.length : Int) ≤ g+2) (h : Agree g (2*g) p q) :
    tag p = tag q ↔ ∀ m, 2*g < m → Agree g m p q := by
  constructor
  · intro eq
    have hd : drift p = drift q := by
      rcases Int.lt_trichotomy (drift p) (drift q) with lt | e | gt
      · exact False.elim (no_gap hg hq hp (fun x => (h x).symm) eq.symm lt)
      · exact e
      · exact False.elim (no_gap hg hp hq h eq gt)
    exact (fixed_drift hg hp hq hd h).mp (congrArg (fun v => v.2.2) eq)
  · intro stable
    have hd := stable_drift hg hp hq stable
    have f := (fixed_drift hg hp hq hd h).mpr stable
    simp only [tag, hd, f]

#print axioms exact_tag
end Repair
