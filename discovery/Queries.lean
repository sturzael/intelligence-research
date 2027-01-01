-- D07. The oracle supplies honest equality answers and low bits first.
def decode (y : Nat) := y%2 + 2*((y/2)%2) + 4*((y/4)%2)

theorem fallback_exact (y : Nat) (h : y < 8) : decode y = y := by
  unfold decode
  omega

theorem checked_guess (y g : Nat) (h : y < 8) :
    (if y = g then g else decode y) = y := by
  split
  · omega
  · exact fallback_exact y h

-- Each successful guess saves two queries. Each miss costs one extra.
theorem cheaper (hits misses abstentions : Nat) :
    hits + 4*misses + 3*abstentions < 3*(hits + misses + abstentions)
    ↔ misses < 2*hits := by omega

#print axioms fallback_exact
#print axioms checked_guess
#print axioms cheaper
