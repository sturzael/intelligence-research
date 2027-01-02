import Export
/-! Writes every safe declaration of the given modules, private helpers included, with all that they rest on, in the format of lean4export. -/
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (args.toArray.map fun m => { module := m.toName }) {}
  M.run env do
    let _ ← initState env
    dumpMetadata
    for m in env.header.moduleNames, d in env.header.moduleData do
      if args.contains m.toString then for n in d.constNames do
        if !(env.find? n).any (·.isPartial) then
          modify fun s => { s with noMDataExprs := {} }
          dumpConstant n
