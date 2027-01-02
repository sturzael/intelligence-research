import Model
/-!
Three finer rules of the paper. Cutoff.lean needs none of them. Termination.lean needs the second. Examples.lean shows which of them the two examples obey.
Lean 4.24.0, no Mathlib.
-/
namespace Machines

/-- The authors' proofs use that a field is sent in only one round of a phase. So two ends may part only inside a round that fills two fields. -/
def Phase.once : Phase → Prop
  | .stem _ _ rest => rest.once
  | .fork .. => True
  | .apart i c => i = none ∨ c = none

/-- Their rule RT: no round uses `min` and `all` together. They need it only for termination with inputs other than yes and no. -/
def Phase.noMinAll : Phase → Prop
  | .stem _ _ rest => rest.noMinAll
  | .fork _ G H _ _ => ¬ (G.pred = .min ∧ H.pred = .all) ∧ ¬ (G.pred = .all ∧ H.pred = .min)
  | .apart .. => True

def Path.nets : Path → List Net
  | .last w _ => [w]
  | .more w _ rest => w :: rest.nets
def Phase.nets : Phase → List Net
  | .stem w _ rest => w :: rest.nets
  | .fork w _ _ i c => w :: ((i.map Path.nets).getD [] ++ (c.map Path.nets).getD [])
  | .apart i c => (i.map Path.nets).getD [] ++ (c.map Path.nets).getD []
/-- Every share that the network promises is the share of some guard. -/
def SharesUsed (A : Nat → Phase) : Prop := ∀ t w c, w ∈ (A t).nets → w.hear = some c → ∃ s G, G ∈ (A s).guards ∧ G.need = c

end Machines
