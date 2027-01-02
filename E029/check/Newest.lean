import Export.Parse
import Lean.Replay
/-! Reads a proof written by lean4export and sends every declaration in it, in order, to the kernel of whichever newer Lean runs this file. Usage: `lean --run Newest.lean EXPORT`. -/
open Lean

/-- Same statement and same body, and for constructors and case rules the same in every part. -/
def same : ConstantInfo → ConstantInfo → Bool
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b => a == b
  | a, b => a.levelParams == b.levelParams && a.type == b.type && a.value? (allowOpaque := true) == b.value? (allowOpaque := true) && a.isAxiom == b.isAxiom

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw <| .userError "usage: EXPORT"
  let file ← Export.parseStream (.ofHandle (← IO.FS.Handle.mk path .read))
  let look (n : Name) : IO ConstantInfo := do
    let some c := file.constMap[n]? | throw <| .userError s!"{n} is missing"
    return c
  for n in [`Machines.led_cutoff, `Machines.paxos_all, `Machines.hasty_exactly, `Machines.covered_exactly] do
    unless file.constMap.contains n do IO.println s!"REFUSED: {n} is not in the file"; return 1
  let mut env := (← mkEmptyEnvironment).toKernelEnv
  let mut calls := 0
  let mut axioms : Array Name := #[]
  for n in file.constOrder do
    let c ← look n
    if (env.find? n).isNone then
      let d ← match c with
        | .axiomInfo v => pure (.axiomDecl v)
        | .defnInfo v => pure (.defnDecl v)
        | .thmInfo v => pure (.thmDecl v)
        | .opaqueInfo v => pure (.opaqueDecl v)
        | .quotInfo _ => pure .quotDecl
        | .inductInfo v => do
          let types ← v.all.mapM fun t => do
            let t ← look t
            let ctors ← t.inductiveVal!.ctors.mapM fun k => return { name := k, type := (← look k).type : Constructor }
            return { name := t.name, type := t.type, ctors : InductiveType }
          pure (.inductDecl v.levelParams v.numParams types false)
        | _ => throw <| .userError s!"{n} came before its type"
      match env.addDeclCore 0 0 d none with
      | .ok e => env := e; calls := calls + 1
      | .error e => IO.println s!"REFUSED {n}: {← (e.toMessageData {}).toString}"; return 1
    unless (env.find? n).any (same c) do IO.println s!"REFUSED {n}: not what the kernel makes of it"; return 1
    if c.isAxiom then axioms := axioms.push n
  IO.println s!"Lean {Lean.versionString}: {calls} calls of the kernel, {file.constOrder.size} declarations compared, axioms {axioms}"
  if axioms.any (![``propext, ``Classical.choice, ``Quot.sound].contains ·) then IO.println "REFUSED: an axiom that is not allowed"; return 1
  IO.println "ACCEPTED"; return 0
