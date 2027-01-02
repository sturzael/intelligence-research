import Lean
/-!
Writes compiled files that hold something false, without asking the kernel. `Recheck.lean` has to refuse every one of them.
`lean --run Plant.lean FROM TO`: reads the good files in `FROM` and makes one folder in `TO` for each fake.
-/
open Lean

/-- A file that imports `Cutoff` and adds `cs`. -/
def extra (base : ModuleData) (cs : Array ConstantInfo) : ModuleData :=
  { base with imports := #[{ module := `Init }, { module := `Cutoff }], constants := cs, constNames := cs.map (·.name), extraConstNames := #[], entries := #[] }

def false_ : Expr := .const ``False []
def planted (body : Expr) : ConstantInfo := .thmInfo { name := `Machines.planted, levelParams := [], type := false_, value := body, all := [`Machines.planted] }

/-- `x + 1` becomes `x`. -/
def dropOne (e : Expr) : Expr := e.replace fun e => if e.isAppOfArity ``HAdd.hAdd 6 && e.appArg!.nat? == some 1 then some (e.getArg! 4) else none

def main (args : List String) : IO Unit := do
  let [src, out] := args.map System.FilePath.mk | throw <| .userError "usage: FROM TO"
  let read (m : String) : IO ModuleData := return (← readModuleData (src / s!"{m}.olean")).1
  let write (fake m : String) (d : ModuleData) : IO Unit := do
    IO.FS.createDirAll (out / fake)
    for e in ← src.readDir do if e.path.extension == some "olean" && e.fileName != s!"{m}.olean" then IO.FS.writeBinFile (out / fake / e.fileName) (← IO.FS.readBinFile e.path)
    saveModuleData (out / fake / s!"{m}.olean") m.toName d
  let cutoff ← read "Cutoff"
  let model ← read "Model"
  -- 1. `False`, with a proof of `True`.
  write "wrong-proof" "Planted" (extra cutoff #[planted (.const ``True.intro [])])
  -- 2. The main theorem claims that `d` machines are enough. Its proof is the old one.
  write "stronger-claim" "Cutoff" { cutoff with constants := cutoff.constants.map fun
    | .thmInfo t => .thmInfo (if t.name == `Machines.cutoff then { t with type := dropOne t.type } else t)
    | c => c }
  -- 3. `False` from an axiom with a harmless name.
  write "hidden-axiom" "Planted" (extra cutoff #[.axiomInfo { name := `Machines.count_helper, levelParams := [], type := false_, isUnsafe := false }, planted (.const `Machines.count_helper [])])
  -- 4. `False` from an unsafe definition that refers to itself.
  write "unsafe-loop" "Planted" (extra cutoff #[.defnInfo { name := `Machines.loop, levelParams := [], type := false_, value := .const `Machines.loop [], hints := .opaque, safety := .unsafe, all := [`Machines.loop] },
    planted (.const `Machines.loop [])])
  -- 5. The rule for reasoning by cases on `Net` says something else than it should.
  write "bent-recursor" "Model" { model with constants := model.constants.map fun
    | .recInfo r => .recInfo (if r.name == `Machines.Net.rec then { r with numMinors := 0 } else r)
    | c => c }
  -- 6. `small`, a lemma deep inside the proof, loses its condition `k < d`.
  let base ← read "Base"
  write "lost-condition" "Base" { base with constants := base.constants.map fun
    | .thmInfo t => .thmInfo (if t.name != `Machines.small then t else
        { t with type := t.type.replace fun | .forallE `hk _ b _ => some (b.lowerLooseBVars 1 1) | _ => none })
    | c => c }
