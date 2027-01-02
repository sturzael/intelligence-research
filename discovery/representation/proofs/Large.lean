import discovery.representation.proofs.Repair

/- A post hoc two-bit compression for g ≥ 5, d ≤ g+2.
   Flip the parity bit only at zero displacement. -/
namespace Large
open RingTest (Word Op drift sites bounds)
open RingTest.Op
open Offset
open Repair (parity bit above)

def tag (w : Word) : Bool × Bool :=
  (decide (drift w < 0), bit w ^^ decide (drift w = 0))

variable {g : Int} {p q : Word}

-- A walk visiting i and j must traverse the distance between them.
-- Returning towards its origin consumes additional turns.
private theorem span (w : Word) {i j : Int} (x : i ∈ sites w) (y : j ∈ sites w) :
    let r := (w.length : Int) - (sites w).length
    2*(i-j) ≤ r + drift w ∨ 2*(i-j) ≤ r - drift w := by
  induction w generalizing i j with
  | nil => simp [sites] at x
  | cons op w ih =>
    cases op
    · simp only [sites, List.mem_map] at x y
      obtain ⟨a,ha,rfl⟩ := x
      obtain ⟨b,hb,rfl⟩ := y
      have := ih ha hb
      simp only [drift, sites, List.length_cons, List.length_map]
      omega
    · simp only [sites, List.mem_map] at x y
      obtain ⟨a,ha,rfl⟩ := x
      obtain ⟨b,hb,rfl⟩ := y
      have := ih ha hb
      simp only [drift, sites, List.length_cons, List.length_map]
      omega
    · simp only [sites, List.mem_cons] at x y
      have b := bounds w
      simp only [drift, sites, List.length_cons]
      rcases x with rfl | a <;> rcases y with rfl | c
      · omega
      · have := b.2.2 _ c
        omega
      · have := b.2.2 _ a
        omega
      · have := ih a c
        omega

-- With at most two exchanges on the other trace, the short walk has
-- to reach every remaining residue. Its sites fit in three consecutive slots.
private theorem block (hq : (q.length : Int) ≤ g+2) (n : Nat)
    (cost : g ≤ n + ((sites q).length : Int))
    (dl : (n : Int)-2 ≤ drift q) (dh : drift q ≤ 2-(n : Int)) :
    ∃ l : Int, -2 ≤ l ∧ l ≤ 0 ∧ ∀ i ∈ sites q, l ≤ i ∧ i ≤ l+2 := by
  have bq := bounds q
  by_cases l : (-2 : Int) ∈ sites q
  · refine ⟨-2,by decide,by decide,?_⟩
    intro i hi
    have := bq.2.2 i hi
    have := span q hi l
    omega
  by_cases r : (2 : Int) ∈ sites q
  · refine ⟨0,by decide,by decide,?_⟩
    intro i hi
    have := bq.2.2 i hi
    have := span q r hi
    omega
  refine ⟨-1,by decide,by decide,?_⟩
  intro i hi
  have := bq.2.2 i hi
  have a : i ≠ -2 := fun e => l (e ▸ hi)
  have c : i ≠ 2 := fun e => r (e ▸ hi)
  omega

private theorem pair_of_two {l : List Int} {i j : Int} (x : i ∈ l)
    (y : j ∈ l) (ne : i ≠ j) (few : l.length ≤ 2) : l = [i,j] ∨ l = [j,i] := by
  match l with
  | [] => contradiction
  | [a] => simp_all
  | [a,b] =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at x y
    grind
  | a::b::c::t => simp at few

-- Two distinct residues just past the short walk must both be hit
-- by the long walk. There is no room for a third.
private theorem force (hg : 5 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (hq : (q.length : Int) ≤ g+2)
    (large : g ≤ drift p ∨ drift p ≤ -g-1)
    (near : drift p-drift q = g ∨ drift q-drift p = g)
    (cost : g ≤ ((sites p).length : Int) + (sites q).length)
    (all : ∀ x, ∃ i ∈ sites p ++ sites q, i%g = x%g) :
    g = 5 ∧ drift p = 5 ∧ drift q = 0 ∧
    ∃ l : Int, -2 ≤ l ∧ l ≤ 0 ∧
      (sites p = [l+3,l+4] ∨ sites p = [l+4,l+3]) ∧
      (∀ i ∈ sites q, l ≤ i ∧ i ≤ l+2) := by
  have bp := bounds p
  have bq := bounds q
  obtain ⟨l,lo,hi,inside⟩ := block hq (sites p).length cost (by omega) (by omega)
  have hit (x : Int) (hx : l+3 ≤ x ∧ x < l+g) : ∃ i ∈ sites p, i%g = x%g := by
    obtain ⟨i,mem,e⟩ := all x
    rcases List.mem_append.mp mem with a | b
    · exact ⟨i,a,e⟩
    · have := inside i b
      have := close (by omega) (by omega) e
      omega
  obtain ⟨i,mi,ei⟩ := hit (l+3) (by omega)
  obtain ⟨j,mj,ej⟩ := hit (l+4) (by omega)
  have diff : i%g ≠ j%g := by
    intro e
    have := close (by omega) (by omega) (ei.symm.trans (e.trans ej))
    omega
  have two := pair_of_two mi mj (fun e => diff (by rw [e])) (by omega)
  have len : (sites p).length = 2 := by rcases two with e|e <;> simp [e]
  have five : g = 5 := by
    apply Classical.byContradiction
    intro other
    obtain ⟨k,mk,ek⟩ := hit (l+5) (by omega)
    have neq (x : Int) (h : x = l+3 ∨ x = l+4) (eq : k%g = x%g) : False := by
      have := close (by omega) (by omega) (ek.symm.trans eq)
      omega
    rcases two with e|e <;> simp only [e,List.mem_cons,List.not_mem_nil,or_false] at mk <;>
      rcases mk with rfl|rfl <;> first | exact neq _ (.inl rfl) ei | exact neq _ (.inr rfl) ej
  have := bp.2.2 i mi
  have := bp.2.2 j mj
  have xi := close (by omega) (by omega) ei
  have xj := close (by omega) (by omega) ej
  exact ⟨five,by omega,by omega,l,lo,hi,by rw [← xi,← xj]; exact two,inside⟩

private theorem permutes (f : Int → Bool) {s t : List Int} (e : s.Perm t) :
    parity f s = parity f t := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [parity, ih]
  | swap x y l =>
    simp only [parity, ← Bool.xor_assoc]
    rw [Bool.xor_comm (f y)]
  | trans _ _ ih jh => exact ih.trans jh

private theorem five (hq : (q.length : Int) ≤ g+2)
    (all : ∀ x, ∃ i ∈ sites p ++ sites q, i%g = x%g)
    (hg : g = 5) (dp : drift p = 5) (dq : drift q = 0)
    (block : ∃ l : Int, -2 ≤ l ∧ l ≤ 0 ∧
      (sites p = [l+3,l+4] ∨ sites p = [l+4,l+3]) ∧
      (∀ i ∈ sites q, l ≤ i ∧ i ≤ l+2)) :
    bit p = bit q := by
  obtain ⟨l,lo,hi,e,r⟩ := block
  have fill (x : Int) (hx : l ≤ x ∧ x ≤ l+2) : x ∈ sites q := by
    obtain ⟨i,mem,eq⟩ := all x
    rcases List.mem_append.mp mem with a | b
    · have bad : l+3 ≤ i ∧ i ≤ l+4 := by
        rcases e with t|t <;> simp [t] at a <;> omega
      have := close (by omega) (by omega) eq
      omega
    · have := r i b
      have j := close (by omega) (by omega) eq
      exact j ▸ b
  have a := fill l (by omega)
  have b := fill (l+1) (by omega)
  have c := fill (l+2) (by omega)
  have := span q c a
  have len : ((sites q).erase l).length ≤ 2 := by
    rw [List.length_erase_of_mem a]
    omega
  have rest := pair_of_two
    ((List.mem_erase_of_ne (by omega : l+1 ≠ l)).mpr b)
    ((List.mem_erase_of_ne (by omega : l+2 ≠ l)).mpr c) (by omega) len
  have perm := permutes (above 0) (List.perm_cons_erase a)
  unfold bit
  rw [dq,dp,perm]
  have cases : l = -2 ∨ l = -1 ∨ l = 0 := by omega
  rcases e with t|t <;> rcases rest with u|u <;> rw [t,u] <;>
    rcases cases with rfl|rfl|rfl <;> decide

private theorem clear (w : Word) (range : ∀ i ∈ sites w, -g ≤ 2*i-drift w ∧ 2*i-drift w < g) :
    Repair.flag g w = false := by
  have go (l : List Int) (all : ∀ i ∈ l, -g ≤ 2*i-drift w ∧ 2*i-drift w < g) :
      parity (Repair.outer g (drift w)) l = false := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hi := all i (by simp)
      have no : Repair.outer g (drift w) i = false := decide_eq_false (by omega)
      rw [parity, no, ih (fun j m => all j (List.mem_cons_of_mem _ m))]
      rfl
  exact go _ range

theorem exceptional (hg : 5 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (hq : (q.length : Int) ≤ g+2) (h : Agree g (2*g) p q)
    (sign : drift p < 0 ↔ drift q < 0) (lt : drift q < drift p) :
    g = 5 ∧ drift p = 5 ∧ drift q = 0 ∧ bit p = bit q ∧
      Repair.flag g p = Repair.flag g q := by
  have bp := bounds p
  have bq := bounds q
  have gap : drift p - drift q = g := by
    by_cases low : drift p - drift q < g
    · have := close low (by omega) (Opposite.congruent h)
      omega
    · have e : drift p % g = (drift q+g)%g := by
        rw [Int.add_emod_right, Opposite.congruent h]
      have := close (by omega) (by omega) e
      omega
  have all := Opposite.cover h lt (by omega)
  have cost := Opposite.budget (by omega) h lt (by omega)
  by_cases pos : 0 ≤ drift q
  · obtain ⟨e,dp,dq,b⟩ := force hg hp hq (by omega) (.inl gap) cost all
    refine ⟨e,dp,dq,five hq all e dp dq b,?_⟩
    obtain ⟨l,lo,hi,sh,inside⟩ := b
    have left : Repair.flag g p = false := by
      apply clear
      intro i mem
      rcases sh with t|t <;> simp [t] at mem <;> omega
    have right : Repair.flag g q = false := by
      apply clear
      intro i mem
      have := inside i mem
      omega
    rw [left,right]
  · have all' (x : Int) : ∃ i ∈ sites q ++ sites p, i%g = x%g := by
      obtain ⟨i,mem,e⟩ := all x
      exact ⟨i,by simpa only [List.mem_append,or_comm] using mem,e⟩
    obtain ⟨_,_,_,_⟩ := force hg hq hp (by omega) (.inr gap) (by omega) all'
    omega

private theorem same_drift (hg : 5 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (hq : (q.length : Int) ≤ g+2) (h : Agree g (2*g) p q) (eq : tag p = tag q)
    (lt : drift q < drift p) : False := by
  have sign : drift p < 0 ↔ drift q < 0 := by
    have e := congrArg Prod.fst eq
    simpa only [tag, decide_eq_decide] using e
  obtain ⟨_,dp,dq,same,_⟩ := exceptional hg hp hq h sign lt
  have f := congrArg Prod.snd eq
  simp [tag, dp, dq, same] at f

theorem exact_tag (hg : 5 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (hq : (q.length : Int) ≤ g+2) (h : Agree g (2*g) p q) :
    tag p = tag q ↔ ∀ m, 2*g < m → Agree g m p q := by
  constructor
  · intro t
    have hd : drift p = drift q := by
      rcases Int.lt_trichotomy (drift p) (drift q) with lt | e | gt
      · exact False.elim (same_drift hg hq hp (fun x => (h x).symm) t.symm lt)
      · exact e
      · exact False.elim (same_drift hg hp hq h t gt)
    apply (Repair.fixed_drift (by omega) hp hq hd h).mp
    have a := congrArg Prod.snd t
    simpa only [tag, hd, Bool.xor_left_inj] using a
  · intro stable
    have hd := Repair.stable_drift (by omega) hp hq stable
    have eq := (Repair.fixed_drift (by omega) hp hq hd h).mpr stable
    simp only [tag, hd, eq]

-- The four old witnesses still fit under the new length bound.
theorem four_necessary {α : Type} (k : Nat) (hk : 5 ≤ (k : Int)) (f : Word → α)
    (safe : ∀ a b : Word, (a.length : Int) ≤ (k : Int)+2 → (b.length : Int) ≤ (k : Int)+2 →
      Agree k (2*k) a b → f a = f b → ∀ m, 2*(k : Int) < m → Agree k m a b) :
    ((Opposite.witnesses k).map f).length = 4 ∧ ((Opposite.witnesses k).map f).Nodup :=
  Opposite.four_necessary k (by omega) f (fun a b ha hb => safe a b (by omega) (by omega))

#print axioms exact_tag
#print axioms four_necessary
end Large
