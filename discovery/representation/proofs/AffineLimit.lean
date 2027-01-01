import discovery.representation.proofs.Small

/- Eight pairs extracted from R05 training. The offsets and the starting
   values below are unbounded integers. The only finite parameters are
   the three multipliers per register. -/
namespace AffineLimit
open RingTest (Word Op)
open RingTest.Op
open Offset
open Small (test)

def pairs : List (Word × Word) :=
  [([L,L,L,L,S,L], [R,R,R,R,S,L]),
   ([L,S,L,S,R,S], [S,R,S,R,R,S]),
   ([L,L,L,L,S,S], [S,L,L,L,L,S]),
   ([R,R,S,R,R,S], [S,R,R,S,R,R]),
   ([L,L,L,L,S,L], [S,L,L,L,L,L]),
   ([R,R,R,R,S,R], [S,R,R,R,R,R]),
   ([R,R,R,R,S,S], [S,R,R,R,R,S]),
   ([L,R,L,S,L,S], [S,R,L,R,S,R])]

inductive Slope | neg | zero | pos
open Slope
abbrev Slopes := Slope × Slope × Slope

def act (m : Slope) (x : Int) : Int :=
  match m with
  | neg => -x
  | zero => 0
  | pos => x

def select (s : Slopes) : Op → Slope
  | L => s.1
  | R => s.2.1
  | S => s.2.2

structure Register where
  slopes : Slopes
  initial : Int
  offset : Op → Int

def step (r : Register) (x : Int) (c : Op) : Int :=
  act (select r.slopes c) x + r.offset c

def read (r : Register) (w : Word) := w.foldl (step r) r.initial

-- An executable symbolic interpreter. The four coefficients multiply
-- the initial value and the three offsets, respectively.
abbrev Form := Int × Int × Int × Int

def advance (s : Slopes) (v : Form) (c : Op) : Form :=
  let f := act (select s c)
  let (i,l,r,x) := v
  match c with
  | L => (f i, f l+1, f r, f x)
  | R => (f i, f l, f r+1, f x)
  | S => (f i, f l, f r, f x+1)

def value (r : Register) (v : Form) : Int :=
  v.1*r.initial + v.2.1*r.offset L + v.2.2.1*r.offset R + v.2.2.2*r.offset S

private theorem commutes (r : Register) (c : Op) (v : Form) :
    value r (advance r.slopes v c) = step r (value r v) c := by
  obtain ⟨i,l,j,s⟩ := v
  cases c <;> simp only [advance, step, select, value]
  · cases r.slopes.1 <;> simp [act, Int.add_mul, Int.neg_mul] <;> omega
  · cases r.slopes.2.1 <;> simp [act, Int.add_mul, Int.neg_mul] <;> omega
  · cases r.slopes.2.2 <;> simp [act, Int.add_mul, Int.neg_mul] <;> omega

def form (s : Slopes) (w : Word) : Form := w.foldl (advance s) (1,0,0,0)

theorem symbolic (r : Register) (w : Word) : read r w = value r (form r.slopes w) := by
  have go (u : Word) (v : Form) : u.foldl (step r) (value r v) =
      value r (u.foldl (advance r.slopes) v) := by
    induction u generalizing v with
    | nil => rfl
    | cons c u ih => rw [List.foldl_cons, List.foldl_cons, ← commutes, ih]
  simpa only [value, Int.one_mul, Int.zero_mul, Int.add_zero] using go w (1,0,0,0)

def slopes : List Slopes :=
  let choices := [neg, zero, pos]
  choices.flatMap fun i => choices.flatMap fun j => choices.map fun k => (i,j,k)

private theorem listed (s : Slopes) : s ∈ slopes := by
  obtain ⟨a,b,c⟩ := s
  cases a <;> cases b <;> cases c <;> simp [slopes]

set_option maxHeartbeats 3000000 in
private theorem labels : pairs.all (fun e =>
    decide (e.1.length = 6 ∧ e.2.length = 6) && test 4 8 e.1 e.2 &&
      !test 4 9 e.1 e.2) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 50000000 in
private theorem exhaustive : slopes.all (fun u => slopes.all (fun v =>
    pairs.any (fun e => decide (form u e.1 = form u e.2 ∧ form v e.1 = form v e.2)))) = true := by
  decide +kernel

theorem collision (a b : Register) :
    ∃ p q : Word, (p,q) ∈ pairs ∧ p.length = 6 ∧ q.length = 6 ∧
      Agree 4 8 p q ∧ read a p = read a q ∧ read b p = read b q ∧ ¬ Agree 4 9 p q := by
  have row := List.all_eq_true.mp exhaustive a.slopes (listed _)
  obtain ⟨⟨p,q⟩,mem,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp row b.slopes (listed _))
  have lab := List.all_eq_true.mp labels (p,q) mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at lab h
  refine ⟨p,q,mem,lab.1.1.1,lab.1.1.2,?_,?_,?_,?_⟩
  · exact (Small.test_iff (by decide : 0 < 8) _ _).mp lab.1.2
  · rw [symbolic, symbolic, h.1]
  · rw [symbolic, symbolic, h.2]
  · intro eq
    have y := (Small.test_iff (g := 4) (by decide : 0 < 9) p q).mpr eq
    simp [lab.2] at y

theorem impossible {α : Type} (a b : Register) (f : Int → Int → α) :
    ¬ Small.Safe 4 (fun w => f (read a w) (read b w)) := by
  intro safe
  obtain ⟨p,q,_,lp,lq,start,x,y,ne⟩ := collision a b
  exact ne (safe p q (by omega) (by omega) start (by simp only [x,y]) 9 (by decide))

#print axioms symbolic
#print axioms impossible
end AffineLimit
