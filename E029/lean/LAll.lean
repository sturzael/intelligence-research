import LCutoff
/-! Prints what the main theorem for leaders and timestamps rests on. Only Lean's three standard axioms may appear. -/
open Machines
#print axioms led_agreement_cutoff
#print axioms led_waiting_cutoff
#print axioms led_cutoff
#check @led_cutoff
