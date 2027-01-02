import Lean
/-!
Writes compiled files that hold something false, without asking the kernel. `Recheck.lean` has to refuse every one of them.
`lean --run Plant.lean FROM TO`: reads the good files in `FROM` and makes one folder in `TO` for each fake.
-/
open Lean

/-- A file that imports `LCutoff` and adds `cs`. -/
def extra (base : ModuleData) (cs : Array ConstantInfo) : ModuleData :=
  { base with imports := #[{ module := `Init }, { module := `LCutoff }], constants := cs, constNames := cs.map (·.name), extraConstNames := #[], entries := #[] }

def false_ : Expr := .const ``False []
def planted (body : Expr) : ConstantInfo := .thmInfo { name := `Machines.planted, levelParams := [], type := false_, value := body, all := [`Machines.planted] }

/-- `x + 1` becomes `x`. -/
def dropOne (e : Expr) : Expr := e.replace fun e => if e.isAppOfArity ``HAdd.hAdd 6 && e.appArg!.nat? == some 1 then some (e.getArg! 4) else none

/-- The hypothesis `big` is left out. -/
def dropBig (e : Expr) : Expr := e.replace fun | .forallE `big _ b _ => some (b.lowerLooseBVars 1 1) | _ => none

def main (args : List String) : IO Unit := do
  let [src, out] := args.map System.FilePath.mk | throw <| .userError "usage: FROM TO"
  let read (m : String) : IO ModuleData := return (← readModuleData (src / s!"{m}.olean")).1
  let write (fake m : String) (d : ModuleData) : IO Unit := do
    IO.FS.createDirAll (out / fake)
    for e in ← src.readDir do if e.path.extension == some "olean" && e.fileName != s!"{m}.olean" then IO.FS.writeBinFile (out / fake / e.fileName) (← IO.FS.readBinFile e.path)
    saveModuleData (out / fake / s!"{m}.olean") m.toName d
  let change (fake m : String) (n : Name) (f : ConstantInfo → ConstantInfo) : IO Unit := do
    let d ← read m
    unless d.constNames.contains n do throw <| .userError s!"{n} is not in {m}"
    let d' := { d with constants := d.constants.map fun c => if c.name == n then f c else c }
    if d'.constants.all fun c => c.name != n || (d.constants.any fun c' => c'.name == n && c'.type == c.type && c'.value? true == c.value? true && !(c matches .recInfo _)) then throw <| .userError s!"{fake} changed nothing"
    write fake m d'
  let type (f : Expr → Expr) : ConstantInfo → ConstantInfo | .thmInfo t => .thmInfo { t with type := f t.type } | c => c
  let cutoff ← read "LCutoff"
  -- 1. `False`, with a proof of `True`.
  write "wrong-proof" "Planted" (extra cutoff #[planted (.const ``True.intro [])])
  -- 2. The main theorem claims that `d` machines are enough. Its proof is the old one.
  change "stronger-claim" "LCutoff" `Machines.led_cutoff (type dropOne)
  -- 3. The main theorem without its side condition.
  change "no-side-condition" "LCutoff" `Machines.led_cutoff (type dropBig)
  -- 4. `False` from an axiom with a harmless name.
  write "hidden-axiom" "Planted" (extra cutoff #[.axiomInfo { name := `Machines.count_helper, levelParams := [], type := false_, isUnsafe := false }, planted (.const `Machines.count_helper [])])
  -- 5. `False` from an unsafe definition that refers to itself.
  write "unsafe-loop" "Planted" (extra cutoff #[.defnInfo { name := `Machines.loop, levelParams := [], type := false_, value := .const `Machines.loop [], hints := .opaque, safety := .unsafe, all := [`Machines.loop] },
    planted (.const `Machines.loop [])])
  -- 6. The rule for reasoning by cases on `Link` says something else than it should.
  change "bent-recursor" "Leaders" `Machines.Link.rec fun | .recInfo r => .recInfo { r with numMinors := 0 } | c => c
  -- 7. `small`, a lemma deep inside the proof, loses its condition `k < d`.
  change "lost-condition" "Base" `Machines.small (type fun e => e.replace fun | .forallE `hk _ b _ => some (b.lowerLooseBVars 1 1) | _ => none)
  -- 8. Paxos itself is changed: one vote is enough to decide. All theorems about it stay as they were.
  change "one-vote-paxos" "Paxos" `Machines.paxosOn fun
    | .defnInfo t => .defnInfo { t with value := t.value.replace fun e => if e.isAppOfArity `Machines.ballot 3 then some (mkApp3 e.getAppFn (e.getArg! 0) (mkNatLit 0) e.appArg!) else none }
    | c => c
