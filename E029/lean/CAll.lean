import BenOr
/-! Prints what the main theorems for the full language rest on. Only Lean's three standard axioms may appear. -/
open Machines
#print axioms coinSolves_iff
#print axioms led_decision_was_input
#print axioms coin_run_exists
#print axioms coin_agreement_cutoff
#print axioms coin_waiting_cutoff
#print axioms coin_validity_cutoff
#print axioms coin_cutoff
#print axioms benOr_legal
#print axioms ben_or
#print axioms non_triviality_is_not_free
#check @coin_cutoff
#check @ben_or
