-- Lean 4.24.0, no Mathlib required. Run with lean HiddenLaw.lean.
-- Observations (1,0) -> (0,-1), (0,1) -> (1,3), (1,1) -> (1,2).
-- Search within homogeneous quadratic forms over the integers.
def form (a b c x y : Int) := a*x*x + b*x*y + c*y*y

-- The first two observations already determine the coefficients up to scale.
theorem identify (a b c : Int)
    (h₁ : form a b c 1 0 = form a b c 0 (-1))
    (h₂ : form a b c 0 1 = form a b c 1 3) :
    a = c ∧ b = -3*c := by
  unfold form at *
  omega

-- Independently supplied simulator rule (x,y) ↦ (y,k*y-x).
-- The fitted law for k=3 extends to every integer k.
def law (k x y : Int) := x*x - k*x*y + y*y

theorem conserved (k x y : Int) :
    law k y (k*y-x) = law k x y := by
  unfold law
  grind

def after (k : Int) : Nat → Int → Int → Int × Int
  | 0, x, y => (x,y)
  | n+1, x, y => after k n y (k*y-x)

theorem always (k x y : Int) (n : Nat) :
    law k (after k n x y).1 (after k n x y).2 = law k x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [after]
    exact (ih y (k*y-x)).trans (conserved k x y)

-- A different rule agrees on the three samples but violates the law elsewhere.
def altered (x y : Int) := 3*y-x+x*(x-1)
example : altered 1 0 = -1 ∧ altered 0 1 = 3 ∧ altered 1 1 = 2 := by decide
example : law 3 0 (altered 2 0) ≠ law 3 2 0 := by decide

#print axioms identify
#print axioms conserved
#print axioms always
