import discovery.representation.proofs.Readout

/- Decoded R04 fits. The guided search found two orientations of the
   same rule. One random run selected a different reflection, 1-x. -/
namespace Anonymity
open RingTest (Op Word drift sites bounds wrap)
open RingTest.Op
open Offset
open Opposite (mark)

variable {g : Int} {p q : Word}

-- The first register is drift. Both registers now increment on L.
def count (alt : Bool) (w : Word) (b : Int) : Int :=
  w.foldl (fun x op => match op with
    | L => x+1
    | R => x-1
    | S => (if alt then 1 else 0) - x) b

def bit (alt : Bool) (g : Int) (w : Word) : Bool :=
  let a := drift w
  let b := count alt w 0
  decide ((if alt then b < 0 else a = b) ∨ (a < g ∧ b < g))

def tag (alt : Bool) (g : Int) (w : Word) := (decide (drift w < 0), bit alt g w)

private theorem straight (alt : Bool) (w : Word) (h : sites w = []) (b : Int) :
    count alt w b = b + drift w := by
  induction w generalizing b with
  | nil => simp [count, drift]
  | cons op w ih =>
    cases op <;> simp [sites] at h
    · change count alt w (b+1) = _
      rw [ih h, drift]
      omega
    · change count alt w (b-1) = _
      rw [ih h, drift]
      omega

private theorem single (alt : Bool) (w : Word) {i : Int} (h : sites w = [i]) (b : Int) :
    count alt w b = (if alt then 1 else 0) - b + drift w - 2*i := by
  induction w generalizing b i with
  | nil => simp [sites] at h
  | cons op w ih =>
    cases op
    · change count alt w (b+1) = _
      rw [sites] at h
      obtain ⟨j,hj,rfl⟩ := List.map_eq_singleton_iff.mp h
      rw [ih hj, drift]
      omega
    · change count alt w (b-1) = _
      rw [sites] at h
      obtain ⟨j,hj,rfl⟩ := List.map_eq_singleton_iff.mp h
      rw [ih hj, drift]
      omega
    · change count alt w ((if alt then 1 else 0)-b) = _
      simp only [sites, List.cons.injEq] at h
      rw [straight alt w h.2, drift]
      omega

private theorem upper (alt : Bool) (w : Word) (b : Int) :
    let r := (w.length : Int) - (sites w).length
    let c : Int := if alt then 1 else 0
    ((sites w).length % 2 = 0 → count alt w b ≤ r+b) ∧
    ((sites w).length % 2 = 1 → count alt w b ≤ r+c-b) := by
  induction w generalizing b with
  | nil => simp [sites, count]
  | cons op w ih =>
    cases op
    · simp only [List.length_cons, sites, List.length_map]
      have h := ih (b+1)
      rw [show count alt (L :: w) b = count alt w (b+1) by rfl]
      omega
    · simp only [List.length_cons, sites, List.length_map]
      have h := ih (b-1)
      rw [show count alt (R :: w) b = count alt w (b-1) by rfl]
      omega
    · simp only [List.length_cons, sites]
      have h := ih ((if alt then 1 else 0)-b)
      rw [show count alt (S :: w) b = count alt w ((if alt then 1 else 0)-b) by rfl]
      omega

-- The bit usually complements Opposite.mark. These are exactly the
-- exceptional traces where the two bits have the same polarity.
private def EdgeAt (alt : Bool) (g d i : Int) : Prop :=
  if alt then
    (d = g ∧ (i = 0 ∨ g+1 < 2*i)) ∨ (d < g ∧ (2*i-d = g ∨ 2*i-d ≤ 1-g))
  else d < g ∧ (2*i-d = g ∨ 2*i-d = -g)

private def Edge (alt : Bool) (g : Int) (w : Word) : Prop :=
  (sites w = [] ∧ alt = true ∧ g ≤ drift w) ∨
    ∃ i, sites w = [i] ∧ EdgeAt alt g (drift w) i

private theorem polarity (alt : Bool) (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+1) :
    bit alt g p = mark g p ↔ Edge alt g p := by
  have bp := bounds p
  by_cases none : (sites p).length = 0
  · have nil := List.eq_nil_of_length_eq_zero none
    cases alt <;> simp [bit, straight _ _ nil, mark, nil, Edge] <;> omega
  by_cases one : (sites p).length = 1
  · obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp one
    have := bp.2.2 i (by simp [hi])
    simp only [bit, single _ _ hi, mark, hi, List.any_cons, List.any_nil, Bool.or_false,
      decide_eq_decide, Edge, List.cons_ne_nil, false_and, false_or,
      List.cons.injEq, and_true]
    cases alt <;> simp [EdgeAt] <;> omega
  · have off : mark g p = false := by
      apply List.any_eq_false.mpr
      intro i mem e
      have := bp.2.2 i mem
      have := of_decide_eq_true e
      omega
    have low : count alt p 0 < g := by
      have h := upper alt p 0
      split at h <;> omega
    have t : bit alt g p = true :=
      decide_eq_true (.inr ⟨by omega, low⟩)
    rw [t, off]
    have nil : sites p ≠ [] := fun e => none (by simp [e])
    have many (i : Int) : sites p ≠ [i] := fun e => one (by simp [e])
    simp [Edge, nil, many]

-- An edge trace has at most one exchange. If drifts differ, the
-- other walk must cover almost all residues with at most two rotations.
private theorem same_drift {alt : Bool} (hg : 3 ≤ g)
    (hp : (p.length : Int) ≤ g+1) (hq : (q.length : Int) ≤ g+1)
    (h : Agree g (2*g) p q) (sign : drift p < 0 ↔ drift q < 0)
    (edge : Edge alt g p) : drift p = drift q := by
  have bp := bounds p
  have bq := bounds q
  have few : (sites p).length ≤ 1 := by
    rcases edge with ⟨e,_⟩ | ⟨i,e,_⟩ <;> simp [e]
  have small : -g ≤ drift p := by
    rcases edge with ⟨_,_,_⟩ | ⟨i,e,_⟩
    · omega
    · rw [e, List.length_singleton] at bp
      omega
  apply Classical.byContradiction
  intro ne
  have gap : g ≤ drift p - drift q ∨ g ≤ drift q - drift p := by
    apply Classical.byContradiction
    intro shorter
    exact ne (close (by omega) (by omega) (Opposite.congruent h))
  have cost : g ≤ ((sites p).length : Int) + (sites q).length := by
    by_cases lt : drift q < drift p
    · exact Opposite.budget hg h lt (by omega)
    · have := Opposite.budget (p := q) (q := p) hg (fun x => (h x).symm)
        (by omega) (by omega)
      omega
  have cover := Opposite.cover h (by omega) (by omega)
  have zero (i : Int) (mem : i ∈ sites p) : i%g = 0%g := by
    have bi := bp.2.2 i mem
    rcases edge with ⟨e,_⟩ | ⟨j,e,at_j⟩
    · simp [e] at mem
    simp only [e, List.mem_singleton] at mem
    subst j
    have len : (sites p).length = 1 := by simp [e]
    have late : i = 0 ∨ g+1 < 2*i := by
      unfold EdgeAt at at_j
      split at at_j <;> omega
    by_cases endpt : i = 0 ∨ i = g
    · rcases endpt with rfl | rfl <;> simp
    -- An interior late site forces g ≥ 4 and misses residue two.
    obtain ⟨j,memj,eq⟩ := cover 2
    rcases List.mem_append.mp memj with a | b
    · simp only [e, List.mem_singleton] at a
      have := close (by omega) (by omega) eq
      omega
    · have := bq.2.2 j b
      have := close (by omega) (by omega) eq
      omega
  have hit (x : Int) (hx : x = 1 ∨ x = -1) : x ∈ sites q := by
    obtain ⟨i,mem,eq⟩ := cover x
    rcases List.mem_append.mp mem with a | b
    · have := close (by omega) (by omega) ((zero i a).symm.trans eq)
      omega
    · have := bq.2.2 i b
      have e := close (by omega) (by omega) eq
      exact e ▸ b
  have l := hit 1 (.inl rfl)
  have r := hit (-1) (.inr rfl)
  have := bq.2.2 _ l
  have := bq.2.2 _ r
  exact Opposite.narrow q (by omega) (by omega) ⟨l,r⟩

-- A single transposition cannot be the product of two transpositions.
private theorem no_two (a b c d e f : Int) (ab : a ≠ b) (cd : c ≠ d) (ef : e ≠ f)
    (h : ∀ x ∈ [a,b,c,d,e,f], RingTest.flip a b x =
       RingTest.flip e f (RingTest.flip c d x)) : False := by
  have ha := h a (by simp)
  have hb := h b (by simp)
  have hc := h c (by simp)
  have hd := h d (by simp)
  have he := h e (by simp)
  have hf := h f (by simp)
  clear h
  unfold RingTest.flip at *
  grind

private theorem apart (hg : 3 ≤ g) (i : Int) : i%(2*g) ≠ (i+g)%(2*g) := by
  intro e
  have := close (by omega) (by omega) e
  omega

private theorem single_hit {i : Int} (hg : 3 ≤ g) (hd : drift p = drift q)
    (h : Agree g (2*g) p q) (e : sites p = [i]) :
    ∃ j ∈ sites q, j%g = i%g := by
  apply Classical.byContradiction
  intro missed
  have fixed : run g (wrap (2*g)) (sites q) (i%(2*g)) = i%(2*g) := by
    apply stays
    rintro y ⟨j,hj,hy⟩ eq
    apply missed
    refine ⟨j,hj,?_⟩
    have emod (x : Int) : x%(2*g)%g = x%g := Int.emod_emod_of_dvd _ ⟨2, by omega⟩
    have r := congrArg (· % g) eq
    simp only [wrap, emod] at r
    rcases hy with rfl | rfl
    · exact r
    · rwa [Int.add_emod_right] at r
  have eq := unshift (by omega) hd h i
  rw [fixed, e] at eq
  simp only [run, RingTest.flip, wrap, if_true] at eq
  exact apart hg i eq.symm

private theorem single_match {i : Int} (hg : 3 ≤ g) (hd : drift p = drift q)
    (h : Agree g (2*g) p q) (e : sites p = [i]) (few : (sites q).length ≤ 2) :
    (sites q).length = 1 := by
  obtain ⟨j,hj,_⟩ := single_hit hg hd h e
  have := List.length_pos_of_mem hj
  apply Classical.byContradiction
  intro bad
  obtain ⟨u,v,eq⟩ : ∃ u v, sites q = [u,v] := by
    have len : (sites q).length = 2 := by omega
    cases shape : sites q with
    | nil => simp_all
    | cons u t =>
      rw [shape, List.length_cons] at len
      obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp (show t.length = 1 by omega)
      exact ⟨u,v,by rw [hv]⟩
  apply no_two _ _ _ _ _ _ (apart hg i) (apart hg u) (apart hg v)
  intro x mem
  have modded : x%(2*g) = x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> apply Int.emod_emod
  have r := unshift (by omega) hd h x
  rw [modded,e,eq] at r
  exact r

-- Starting outputs fix the polarity change, once the sign agrees.
private theorem preserve {alt : Bool} (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+1)
    (hq : (q.length : Int) ≤ g+1) (h : Agree g (2*g) p q)
    (sign : drift p < 0 ↔ drift q < 0) (edge : Edge alt g p) :
    Edge alt g q := by
  have bp := bounds p
  have bq := bounds q
  have hd := same_drift hg hp hq h sign edge
  rcases edge with ⟨e,yes,large⟩ | ⟨i,e,key⟩
  · refine .inl ⟨?_, yes, by omega⟩
    by_cases empty : (sites q).length = 0
    · exact List.eq_nil_of_length_eq_zero empty
    obtain ⟨j,eq⟩ := List.length_eq_one_iff.mp (show (sites q).length = 1 by omega)
    obtain ⟨k,hk,_⟩ := single_hit hg hd.symm (p := q) (q := p) (fun x => (h x).symm) eq
    simp [e] at hk
  have bi := bp.2.2 i (by simp [e])
  have len : (sites p).length = 1 := by simp [e]
  obtain ⟨j,hj,cong⟩ := single_hit hg hd h e
  have bj := bq.2.2 j hj
  have pos := List.length_pos_of_mem hj
  have shift : j = i ∨ j = i+g ∨ j = i-g := by
    by_cases center : j-i < g ∧ i-j < g
    · exact .inl (close center.1 center.2 cong)
    by_cases high : g ≤ j-i
    · exact .inr (.inl (close (n := g) (by omega) (by omega) (by rwa [Int.add_emod_right])))
    · exact .inr (.inr (close (n := g) (by omega) (by omega) (by rwa [Int.sub_emod_right])))
  have few : (sites q).length ≤ 2 := by
    unfold EdgeAt at key
    split at key <;> omega
  obtain ⟨k,ek⟩ := List.length_eq_one_iff.mp (single_match hg hd h e few)
  simp only [ek, List.mem_singleton] at hj
  subst k
  refine .inr ⟨j,ek,?_⟩
  unfold EdgeAt at key ⊢
  cases alt <;> simp only [Bool.false_eq_true, if_false, if_true] at key ⊢ <;> omega

theorem exact_tag (alt : Bool) (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+1)
    (hq : (q.length : Int) ≤ g+1) (h : Agree g (2*g) p q) :
    tag alt g p = tag alt g q ↔ ∀ m, 2*g < m → Agree g m p q := by
  rw [← Opposite.exact_tag hg hp hq h]
  simp only [tag, Opposite.tag, Prod.mk.injEq, decide_eq_decide]
  apply and_congr_right
  intro sign
  have sync : Edge alt g p ↔ Edge alt g q :=
    ⟨preserve hg hp hq h sign, preserve hg hq hp (fun x => (h x).symm) sign.symm⟩
  rw [← polarity alt hg hp, ← polarity alt hg hq] at sync
  cases a : bit alt g p <;> cases b : bit alt g q <;>
    cases c : mark g p <;> cases d : mark g q <;> simp_all

-- Swapping L and R is a symmetry on every target, even when the
-- exchange no longer joins opposite tiles. Reflect x about g/2.
def mirrorOp : Op → Op
  | L => R
  | R => L
  | S => S

def mirror (w : Word) := w.map mirrorOp

private theorem twice (w : Word) : mirror (mirror w) = w := by
  induction w with
  | nil => rfl
  | cons op w ih =>
    change mirrorOp (mirrorOp op) :: mirror (mirror w) = _
    cases op <;> rw [ih] <;> rfl

private def reflIndex (g n x : Int) := (g-x)%n

private theorem refl_step (g n x : Int) (op : Op) :
    step g n (reflIndex g n x) (mirrorOp op) = reflIndex g n (step g n x op) := by
  cases op
  · simp only [step, mirrorOp, reflIndex, Int.emod_add_emod, Int.sub_emod_emod]
    congr 1
    omega
  · simp only [step, mirrorOp, reflIndex, Int.emod_sub_emod, Int.sub_emod_emod]
    congr 1
    omega
  · have back (y : Int) : (g-(g-y)%n)%n = y%n := by
      rw [Int.sub_emod_emod, show g-(g-y) = y by omega]
    have zero : (g-0%n)%n = g%n := by simp
    have other : (g-g%n)%n = 0%n := by rw [Int.sub_emod_emod, Int.sub_self]
    have eq0 : (g-x)%n = 0%n ↔ x%n = g%n := by
      constructor
      · intro e
        rw [← back x, e, zero]
      · intro e
        rw [← Int.sub_emod_emod, e, other]
    have eqg : (g-x)%n = g%n ↔ x%n = 0%n := by
      constructor
      · intro e
        rw [← back x, e, other]
      · intro e
        rw [← Int.sub_emod_emod, e, zero]
    simp only [step, mirrorOp, reflIndex, RingTest.flip, Int.emod_emod, eq0, eqg]
    split <;> split <;> simp_all only [Int.sub_emod_emod]

private theorem refl_word (g n : Int) (w : Word) (x : Int) :
    (mirror w).foldl (step g n) (reflIndex g n x) =
      reflIndex g n (w.foldl (step g n) x) := by
  induction w generalizing x with
  | nil => rfl
  | cons op w ih =>
    simp only [mirror, List.map_cons, List.foldl_cons, refl_step]
    exact ih _

private theorem refl_position (g n : Int) (w : Word) (x : Int) :
    position g n (mirror w) x = reflIndex g n (position g n w (g-x)) := by
  rw [index_semantics, index_semantics, ← refl_word]
  simp only [reflIndex, Int.sub_emod_emod, show g-(g-x) = x by omega]

private theorem mirrored {n : Int} (h : Agree g n p q) : Agree g n (mirror p) (mirror q) := by
  intro x
  rw [refl_position, refl_position, h]

-- false selects the guided rule. true selects the other random fit.
-- Swapping the meanings of the rotations selects the other orientation.
def decoded (reverse alt : Bool) (g : Int) (w : Word) :=
  tag alt g (if reverse then mirror w else w)

theorem exact_decoded (reverse alt : Bool) (hg : 3 ≤ g)
    (hp : (p.length : Int) ≤ g+1) (hq : (q.length : Int) ≤ g+1)
    (h : Agree g (2*g) p q) :
    decoded reverse alt g p = decoded reverse alt g q ↔
      ∀ m, 2*g < m → Agree g m p q := by
  cases reverse
  · exact exact_tag alt hg hp hq h
  · have lp : (List.length (mirror p) : Int) ≤ g+1 := by simpa [mirror] using hp
    have lq : (List.length (mirror q) : Int) ≤ g+1 := by simpa [mirror] using hq
    simp only [decoded, if_true]
    rw [exact_tag alt hg lp lq (mirrored h)]
    constructor
    · intro eq m hm
      simpa only [twice] using mirrored (eq m hm)
    · intro eq m hm
      exact mirrored (eq m hm)

#print axioms exact_decoded

-- The additive failure has a stronger explanation. Whatever state and
-- output types are used, a safe streaming tag must distinguish a change
-- of order on a reachable state for each of the two rotations.
section Order
variable {α β : Type} (update : α → Op → α) (initial : α) (read : α → β)

def Sensitive (k : Nat) (turn : Op) : Prop :=
  ∃ j < k, let x := (List.replicate j turn).foldl update initial
           update (update x S) turn ≠ update (update x turn) S

private theorem slide (k : Nat) (turn : Op) (h : ¬ Sensitive update initial k turn) :
    (S :: List.replicate k turn).foldl update initial =
      (List.replicate k turn ++ [S]).foldl update initial := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have prev : ¬ Sensitive update initial k turn := by
      rintro ⟨j,hj,ne⟩
      exact h ⟨j,by omega,ne⟩
    have last : let x := (List.replicate k turn).foldl update initial
                update (update x S) turn = update (update x turn) S :=
      Classical.byContradiction (fun ne => h ⟨k,by omega,ne⟩)
    rw [List.replicate_succ', ← List.cons_append, List.foldl_append, ih prev]
    simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using last

def stream (w : Word) := read (w.foldl update initial)

theorem order_required (k : Nat) (hk : 3 ≤ (k : Int))
    (safe : ∀ a b : Word, (a.length : Int) ≤ (k : Int)+1 → (b.length : Int) ≤ (k : Int)+1 →
      Agree k (2*k) a b → stream update initial read a = stream update initial read b →
      ∀ m, 2*(k : Int) < m → Agree k m a b) :
    Sensitive update initial k L ∧ Sensitive update initial k R := by
  have nd := (Opposite.four_necessary k hk (stream update initial read) safe).2
  simp only [Opposite.witnesses, List.map_cons, List.map_nil, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, stream] at nd
  constructor
  · exact Classical.byContradiction fun h =>
      nd.1 (.inl (congrArg read (slide update initial k L h)))
  · exact Classical.byContradiction fun h =>
      nd.2.2.1 (congrArg read (slide update initial k R h))

#print axioms order_required
end Order
end Anonymity
