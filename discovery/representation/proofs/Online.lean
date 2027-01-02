import discovery.representation.proofs.Small
import discovery.representation.proofs.Large

/- One left-to-right scan, no order oracle and no future queries.
   The tag still has to be compared alongside the initial output.
   Store at most two exchange addresses when g ≥ 5, six otherwise. -/
namespace Online
open RingTest (Word Op sites drift bounds)
open RingTest.Op
open Offset
open Repair (flag parity outer)

variable {g : Int} {p q : Word}

def compact (g : Int) (w : Word) : Bool × Bool :=
  (decide (drift w < 0), flag g w ^^ decide (drift w = 0))

private theorem same (hg : 5 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (hq : (q.length : Int) ≤ g+2) (h : Agree g (2*g) p q)
    (eq : compact g p = compact g q) (lt : drift q < drift p) : False := by
  have sign : drift p < 0 ↔ drift q < 0 := by
    have e := congrArg Prod.fst eq
    simpa only [compact, decide_eq_decide] using e
  obtain ⟨_,dp,dq,_,matchFlag⟩ := Large.exceptional hg hp hq h sign lt
  have f := congrArg Prod.snd eq
  simp [compact, dp, dq, matchFlag] at f

theorem compact_exact (hg : 5 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (hq : (q.length : Int) ≤ g+2) (h : Agree g (2*g) p q) :
    compact g p = compact g q ↔ ∀ m, 2*g < m → Agree g m p q := by
  constructor
  · intro t
    have hd : drift p = drift q := by
      rcases Int.lt_trichotomy (drift p) (drift q) with lt | e | gt
      · exact False.elim (same hg hq hp (fun x => (h x).symm) t.symm lt)
      · exact e
      · exact False.elim (same hg hp hq h t gt)
    rw [← Repair.fixed_drift (by omega) hp hq hd h, Repair.flag_iff (by omega) hp hq hd h]
    have a := congrArg Prod.snd t
    simpa only [compact, hd, Bool.xor_left_inj] using a
  · intro stable
    have hd := Repair.stable_drift (by omega) hp hq stable
    have eq := (Repair.flag_iff (by omega) hp hq hd h).mp
      ((Repair.fixed_drift (by omega) hp hq hd h).mpr stable)
    simp only [compact, hd, eq]

-- none denotes overflow. No trace is kept once the capacity is exceeded.
def cap (g : Int) : Nat := if 5 ≤ g then 2 else 6

def clip (k : Nat) (s : List Int) : Option (List Int) :=
  if s.length ≤ k then some s else none

def push (k : Nat) (s : Option (List Int)) (i : Int) : Option (List Int) :=
  s.bind fun t => clip k (t ++ [i])

private theorem update (k : Nat) (s : List Int) (i : Int) :
    push k (clip k s) i = clip k (s ++ [i]) := by
  by_cases le : s.length ≤ k
  · simp only [push, clip, if_pos le]
    rfl
  · simp [push,clip,le]
    omega

abbrev Cursor := Int × Option (List Int)

def move (k : Nat) (v : Cursor) : Op → Cursor
  | L => (v.1+1, v.2)
  | R => (v.1-1, v.2)
  | S => (v.1, push k v.2 v.1)

private theorem trace (w : Word) (k : Nat) (x : Int) (s : List Int) :
    w.foldl (move k) (x, clip k s) =
      (x+drift w, clip k (s ++ (sites w).map (x + ·))) := by
  induction w generalizing x s with
  | nil => simp [sites, drift]
  | cons op w ih =>
    cases op
    · simp only [List.foldl_cons, move, ih, drift, sites, List.map_map, Function.comp_def]
      rw [show x+1 + drift w = x + (drift w+1) by omega]
      rw [show (fun i : Int => x+1+i) = fun i => x+(i+1) by funext i; omega]
    · simp only [List.foldl_cons, move, ih, drift, sites, List.map_map, Function.comp_def]
      rw [show x-1 + drift w = x + (drift w-1) by omega]
      rw [show (fun i : Int => x-1+i) = fun i => x+(i-1) by funext i; omega]
    · simp only [List.foldl_cons, move, update, ih, drift, sites, List.map_cons,
        Int.add_zero, List.append_assoc, List.cons_append, List.nil_append]

-- Only the eight-tile compressor uses the three label positions.
abbrev Markers := Int × Int × Int
abbrev Memory := Cursor × Markers

def initial : Memory := ((0,some []),1,2,3)

def advance (g : Int) (state : Memory) (c : Op) : Memory :=
  let (v,i,j,k) := state
  (move (cap g) v c, if g = 4 then (step 4 8 i c,step 4 8 j c,step 4 8 k c) else (i,j,k))

def scan (g : Int) (w : Word) := w.foldl (advance g) initial

theorem cursor (g : Int) (w : Word) :
    (scan g w).1 = (drift w,clip (cap g) (sites w)) := by
  have go (v : Memory) : (w.foldl (advance g) v).1 = w.foldl (move (cap g)) v.1 := by
    induction w generalizing v with
    | nil => rfl
    | cons c t ih =>
      simp only [List.foldl_cons, ih, advance]
  unfold scan
  rw [go]
  have e := trace w (cap g) 0 []
  simpa [initial, clip] using e

theorem bounded (g : Int) (w : Word) (s : List Int)
    (stored : (scan g w).1.2 = some s) : s.length ≤ cap g := by
  rw [cursor] at stored
  simp only [clip] at stored
  split at stored
  · simp only [Option.some.injEq] at stored
    subst s
    assumption
  · contradiction

private theorem labels (w : Word) :
    (scan 4 w).2 = (position 4 8 w 1,position 4 8 w 2,position 4 8 w 3) := by
  have go (v : Memory) : (w.foldl (advance 4) v).2 =
      (w.foldl (step 4 8) v.2.1,w.foldl (step 4 8) v.2.2.1,w.foldl (step 4 8) v.2.2.2) := by
    induction w generalizing v with
    | nil => rfl
    | cons c t ih =>
      simp only [List.foldl_cons, ih, advance, if_true]
  rw [scan, go, index_semantics, index_semantics, index_semantics]
  rfl

def encode (v : Bool × Bool) : Nat := 2*v.1.toNat + v.2.toNat

private theorem inject (u v : Bool × Bool) : encode u = encode v ↔ u = v := by
  obtain ⟨a,b⟩ := u
  obtain ⟨c,d⟩ := v
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- Compute the final tag from bounded memory alone.
def finish (g : Int) (z : Memory) : Nat :=
  let a := z.1.1
  let stored := z.1.2.getD []
  if 5 ≤ g then
    encode (decide (a < 0), parity (outer g a) stored ^^ decide (a = 0))
  else
    let code := (if 2 ≤ a then 4 else if -1 ≤ a then 2 else 0) +
      (parity (Repair.above a) stored).toNat
    if g = 4 then
      (if code = 5 then Small.missingAt z.2.1 z.2.2.1 z.2.2.2 else code)%5
    else code

def tag (g : Int) (w : Word) := finish g (scan g w)

private theorem long_clear (hp : (p.length : Int) ≤ g+2)
    (many : 2 < (sites p).length) : flag g p = false := by
  have zero (l : List Int) (sub : ∀ i ∈ l, i ∈ sites p) :
      parity (outer g (drift p)) l = false := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have := (bounds p).2.2 i (sub i (by simp))
      have off : outer g (drift p) i = false := decide_eq_false (by omega)
      rw [parity, off, ih (fun j m => sub j (List.mem_cons_of_mem _ m))]
      rfl
  exact zero _ (fun _ h => h)

private theorem to_large (hg : 5 ≤ g) (hp : (p.length : Int) ≤ g+2) :
    tag g p = encode (compact g p) := by
  simp only [tag, finish, cursor, cap, if_pos hg, compact, clip]
  split
  · rfl
  · rename_i long
    rw [long_clear hp (by omega)]
    rfl

private theorem to_three (hp : p.length ≤ 5) : tag 3 p = (Small.sixTag p).val := by
  have := bounds p
  have hs : (sites p).length ≤ 6 := by omega
  simp only [tag, finish, cursor, cap, show ¬(5 : Int) ≤ 3 by decide, if_false, clip,
    if_pos hs, show (3 : Int) ≠ 4 by decide]
  rfl

private theorem to_four (hp : p.length ≤ 6) : tag 4 p = (Small.five p).val := by
  have := bounds p
  have hs : (sites p).length ≤ 6 := by omega
  simp only [tag, finish, cursor, cap, show ¬(5 : Int) ≤ 4 by decide, if_false, clip,
    if_pos hs, if_true, labels]
  rfl

def capacity (g : Int) := if g = 3 then 6 else if g = 4 then 5 else 4

theorem range (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+2) :
    tag g p < capacity g := by
  by_cases h : 5 ≤ g
  · rw [to_large h hp]
    simp only [capacity, show g ≠ 3 by omega, show g ≠ 4 by omega, if_false]
    obtain ⟨a,b⟩ := compact g p
    cases a <;> cases b <;> decide
  · have c : g = 3 ∨ g = 4 := by omega
    rcases c with rfl|rfl
    · rw [to_three (by omega)]
      exact (Small.sixTag p).isLt
    · rw [to_four (by omega)]
      exact (Small.five p).isLt

theorem exact_tag (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (hq : (q.length : Int) ≤ g+2) (h : Agree g (2*g) p q) :
    tag g p = tag g q ↔ ∀ m, 2*g < m → Agree g m p q := by
  by_cases high : 5 ≤ g
  · rw [to_large high hp, to_large high hq, inject]
    exact compact_exact high hp hq h
  · have cases : g = 3 ∨ g = 4 := by omega
    rcases cases with rfl|rfl
    · rw [to_three (by omega), to_three (by omega), ← Fin.ext_iff]
      exact Small.six_exact hg hp hq h
    · rw [to_four (by omega), to_four (by omega), ← Fin.ext_iff]
      exact Small.five_exact (by omega) (by omega) h

#print axioms bounded
#print axioms range
#print axioms exact_tag
end Online
