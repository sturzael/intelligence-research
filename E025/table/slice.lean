import Prover
open Lean Meta Elab Tactic
set_option maxHeartbeats 0
set_option Elab.async false  -- otherwise Lean checks proofs later, in the background, and only prints a complaint
/- PICKED: list of theorems. OUT: where to append one line per theorem: name, milliseconds, every step tried. -/
def setting (s : String) : IO String := do return (← IO.getEnv s).getD ""
run_elab do
  let outp : System.FilePath := ⟨← setting "OUT"⟩; let rows := (← IO.FS.lines ⟨← setting "PICKED"⟩).map (·.splitOn "\t"); let env0 ← getEnv
  let mut cur := 1000000
  for r in rows do
    let [k, _, n, _] := r | continue
    if k.toNat! != cur then setEnv env0; cur := k.toNat!; setSimp cur
    let t0 ← IO.monoMsNow
    let out ← tryCatchRuntimeEx (withEnableInfoTree false <| withoutModifyingEnv <| tryTheorem n.toName) (fun e => do pure #[s!"error {(← e.toMessageData.toString).take 60}"])
    let h ← IO.FS.Handle.mk outp .append; h.putStrLn s!"{n}\t{(← IO.monoMsNow) - t0}\t{" ".intercalate out.toList}"; h.flush
