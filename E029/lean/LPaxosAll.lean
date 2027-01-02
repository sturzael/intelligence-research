import LLimits
/-! Prints what the theorems about Paxos and about the limits rest on. Only Lean's three standard axioms may appear. -/
open Machines
#check @paxos_all
#check @paxos4_all
#check @hasty_exactly
#check @covered_exactly
#print axioms paxos_all
#print axioms paxos4_all
#print axioms paxos_agrees
#print axioms paxos4_agrees
#print axioms paxos_iff
#print axioms paxos_decides
#print axioms paxos_open
#print axioms one_vote_breaks
#print axioms no_times_break
#print axioms led_run_exists
#print axioms led_decision_was_input
#print axioms led_strict_exactly
#print axioms hasty_exactly
#print axioms led_one_fewer_is_not_enough
#print axioms small_exactly
#print axioms one_covered
#print axioms covered_exactly
