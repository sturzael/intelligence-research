import Lean
/-! Two looks at the compiled files: names that hide a name of Lean's core library, and the shape of every type. Usage: `lean --run Names.lean MOD...`. -/
open Lean

/-- Names a reader would see, not the ones Lean makes up for itself. -/
def byHand (n : Name) : Bool := !n.isInternal && !n.hasMacroScopes && !(n.toString.splitOn "._").length > 1

def main (mods : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
  let ours := env.constants.map₁.toList.filter fun (n, _) => match env.getModuleIdxFor? n with
    | some i => mods.contains (env.header.moduleNames[i]!).toString
    | none => false
  IO.println s!"{ours.length} names in {mods.length} files"
  -- `Machines.X` hides `X` inside the namespace, if `X` exists in the core library.
  for (n, _) in ours do
    if (`Machines).isPrefixOf n && byHand n then
      let short := n.replacePrefix `Machines .anonymous
      if short != .anonymous && env.contains short then IO.println s!"hides a core name: {n}"
  -- Also names that open up through dot notation, such as `Nat.X` or `List.X`, must not be declared by us.
  for (n, _) in ours do
    unless (`Machines).isPrefixOf (privateToUserName n) do IO.println s!"outside the namespace: {n}"
  for (n, c) in ours do
    if let .inductInfo v := c then
      IO.println s!"type {n}: {v.all.length} in its block, nested {v.numNested}, recursive {v.isRec}, indices {v.numIndices}, {v.ctors.length} constructors, reflexive {v.isReflexive}, unsafe {v.isUnsafe}"
  let universes := ours.filter fun (_, c) => !c.levelParams.isEmpty && !(c matches .recInfo _)
  IO.println s!"declarations with universe variables: {universes.map (·.1)}"
