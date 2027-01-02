-- A single query x=2, y=0 identifies the extra coefficient.
theorem separates (a b : Int)
    (h : -2 + a*2*(2-1) = -2 + b*2*(2-1)) : a = b := by omega

def encode (s x y : Int) := x+s*y*y

theorem reversible (s x y : Int) : encode s x y - s*y*y = x := by
  unfold encode
  grind

theorem simplified (s x y : Int) :
    encode s (x+y-s*(2*y+1)) (y+1) = encode s x y + y := by
  unfold encode
  grind

theorem preservesCoverage (xs ys : List Int) (h : xs.Perm ys) (x : Int) :
    x ∈ xs ↔ x ∈ ys := h.mem_iff

#print axioms separates
#print axioms reversible
#print axioms simplified
#print axioms preservesCoverage
