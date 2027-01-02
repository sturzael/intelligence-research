import Extra
import Edges
import Termination
import Published
/-! Prints what each main theorem rests on. Only Lean's three standard axioms may appear: `propext`, `Classical.choice` and `Quot.sound`. -/
open Machines
#print axioms agreement_cutoff
#print axioms waiting_cutoff
#print axioms cutoff
#print axioms cutoff_not_empty
#print axioms one_share_never_solves
#print axioms one_fewer_is_not_enough
#print axioms termination_alone_needs_more
#print axioms strict_exactly
#print axioms cycle_exactly
#print axioms cycle_disagrees
#print axioms cycle_breaks_RT
#print axioms strict_rules
#print axioms cycle_rules
#print axioms run_exists
#print axioms decision_was_input
#print axioms hangs_iff
#print axioms hangs_alike
#print axioms termination_cutoff
#print axioms one_third_rule
#print axioms uniform_voting
