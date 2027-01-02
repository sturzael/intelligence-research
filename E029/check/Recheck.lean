import Lean.Replay
/-!
Reads compiled Lean files and sends every declaration in them through Lean's kernel a second time. The files may only use each other and Lean's core library `Init`.
* `lean --run Recheck.lean replay DIR MOD...`: Lean's own `Environment.replay`, file by file, each on top of the files it imports.
* `lean --run Recheck.lean fresh DIR MOD...`: into one empty kernel, together with all that the files use from `Init`.
-/
open Lean

/-- The only axioms that may be used. -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

/-- What is never used in a proof: Lean's kernel refuses it there, and `Environment.replay` skips it. -/
def noLogic (c : ConstantInfo) : Bool := c.isUnsafe || c.isPartial

/-- Same kind, same statement, same body. -/
def same (a b : ConstantInfo) : Bool :=
  kind a == kind b && a.levelParams == b.levelParams && a.type == b.type && a.value? (allowOpaque := true) == b.value? (allowOpaque := true) &&
  match a, b with
  | .inductInfo a, .inductInfo b => a.ctors == b.ctors && a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b => a == b
  | _, _ => true

structure Kernel where
  env : Lean.Kernel.Environment
  done : NameHashSet := {}
  counts : Std.TreeMap String Nat := {}
abbrev M := ReaderT (Name → Option ConstantInfo) (StateRefT Kernel IO)

/-- One call of the kernel. -/
def submit (d : Declaration) : M Unit := do
  match (← get).env.addDeclCore 0 d none with
  | .ok env => modify ({ · with env })
  | .error e =>
    let n := match d with | .axiomDecl v => v.name | .defnDecl v => v.name | .thmDecl v => v.name | .opaqueDecl v => v.name | .inductDecl _ _ (t :: _) _ => t.name | _ => `Quot
    throw <| .userError s!"the kernel refused {n}: {← (e.toMessageData {}).toString}"

/-- Sends the declaration `n` to the kernel, after all that it mentions, and compares what arrives. -/
partial def send (n : Name) : M Unit := do
  if (← get).done.contains n then return
  modify fun s => { s with done := s.done.insert n }
  let look (n : Name) : M ConstantInfo := do
    let some c := (← read) n | throw <| .userError s!"{n} is used but defined nowhere"
    return c
  let sendAll (e : Expr) : M Unit := do
    for m in e.getUsedConstants do send m
    if (e.find? fun | .lit (.natVal _) => true | _ => false).isSome then send ``Nat
    if (e.find? fun | .lit (.strVal _) => true | _ => false).isSome then for m in [``String.mk, ``Char.ofNat] do send m
  let c ← look n
  if noLogic c then throw <| .userError s!"{n} is unsafe or partial, but something rests on it"
  sendAll c.type
  match c with
  | .axiomInfo v => submit (.axiomDecl v)
  | .defnInfo v => sendAll v.value; submit (.defnDecl v)
  | .thmInfo v => sendAll v.value; submit (.thmDecl v)
  | .opaqueInfo v => sendAll v.value; submit (.opaqueDecl v)
  | .quotInfo _ => send ``Eq; unless (← get).env.find? n |>.isSome do submit .quotDecl
  | .ctorInfo v => send v.induct
  | .recInfo v => v.all.forM send; for r in v.rules do sendAll r.rhs
  | .inductInfo v =>
    unless (← get).env.find? n |>.isSome do
      let types ← v.all.mapM fun t => do
        let .inductInfo t ← look t | throw <| .userError s!"{t} is not an inductive type"
        modify fun s => { s with done := s.done.insert t.name }
        sendAll t.type
        let ctors ← t.ctors.mapM fun k => return { name := k, type := (← look k).type : Constructor }
        return { name := t.name, type := t.type, ctors : InductiveType }
      for t in types do for k in t.ctors do sendAll k.type
      submit (.inductDecl v.levelParams v.numParams types false)
      for t in v.all do
        if t != n then modify fun s => { s with done := s.done.erase t }; send t
  let some c' := (← get).env.find? n | throw <| .userError s!"{n} did not arrive"
  unless same c c' do throw <| .userError s!"{n} is not what the kernel makes of it"
  modify fun s => { s with counts := s.counts.alter (kind c) fun k => some (k.getD 0 + 1) }

/-- The axioms that `start` rests on. -/
def axiomsOf (find : Name → Option ConstantInfo) (start : Array Name) : Array Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut todo := start
  let mut found := #[]
  while h : 0 < todo.size do
    let n := todo[todo.size - 1]
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      if let some c := find n then
        if c matches .axiomInfo _ then found := found.push n
        todo := todo ++ c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++ match c with
          | .recInfo r => r.rules.toArray.flatMap (·.rhs.getUsedConstants) ++ r.all
          | .inductInfo i => i.ctors.toArray
          | _ => #[]
  return found

def main (args : List String) : IO UInt32 := do
  let mode :: dir :: mods := args | throw <| .userError "usage: replay|fresh DIR MOD..."
  initSearchPath (← findSysroot) [dir]
  let files ← mods.toArray.mapM fun m => return (m, (← readModuleData (System.FilePath.mk dir / s!"{m}.olean")).1)
  let core ← importModules #[{ module := `Init }] {}
  let mut ours : Std.HashMap Name ConstantInfo := {}
  let mut copies : Array Name := #[]
  for (m, data) in files do
    for i in data.imports do
      unless i.module == `Init || mods.contains i.module.toString do throw <| .userError s!"{m} imports {i.module}"
    unless data.constNames == data.constants.map (·.name) do throw <| .userError s!"{m}: names and declarations differ"
    for c in data.constants do
      if (core.find? c.name).isSome then throw <| .userError s!"{m} replaces {c.name} of Lean's core library"
      let some c' := ours[c.name]? | ours := ours.insert c.name c
      -- Lean writes some helper theorems, such as `f.eq_1`, into every file that uses them. Each copy is checked, under a name of its own.
      match c, c' with
      | .thmInfo t, .thmInfo t' =>
        unless t.type == t'.type && t.levelParams == t'.levelParams do throw <| .userError s!"{c.name} is declared twice with different statements"
        let name := .num (.str c.name "copy") copies.size
        ours := ours.insert name (.thmInfo { t with name, all := [name] })
        copies := copies.push c.name
      | _, _ => throw <| .userError s!"{c.name} is declared twice"
  let mine := ours.toArray.filter (!noLogic ·.2) |>.map (·.1)
  if mode == "replay" then
    for (m, data) in files do
      let env ← importModules data.imports {}
      let env ← env.replay (.ofList (data.constants.toList.map fun c => (c.name, c)))
      for c in data.constants do
        unless noLogic c || (env.toKernelEnv.find? c.name).any (same c) do throw <| .userError s!"{c.name} did not arrive"
      IO.println s!"{m}: {(data.constants.filter (!noLogic ·)).size} declarations accepted"
  else
    let find n := ours[n]? <|> core.find? n
    let (_, k) ← (mine.forM send |>.run find).run { env := (← mkEmptyEnvironment).toKernelEnv }
    IO.println s!"accepted into an empty kernel: {k.done.size} declarations, {k.counts.toList}"
  IO.println s!"{mods.length} files, {mine.size} declarations of their own, {copies.size} of them second copies of a helper theorem"
  IO.println s!"left out as unsafe or partial: {ours.toArray.filter (noLogic ·.2) |>.map (·.1)}"
  let used := axiomsOf (fun n => ours[n]? <|> core.find? n) mine
  IO.println s!"axioms used by anything in the files: {used}"
  if used.any (!allowed.contains ·) then IO.println "REFUSED: an axiom that is not allowed"; return 1
  IO.println "ACCEPTED"; return 0
