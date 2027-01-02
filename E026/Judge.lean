import Prover
open Lean Meta Elab Tactic

/-! The judge. Runs proof tools written by someone else on real theorems. A tool is the text of a Lean tactic. -/

/-- Words that would let a tool run its own code or skip the proof. -/
def banned : List String := ["sorry", "admit", "native", "run_tac", "run_meta", "run_elab", "run_cmd", "by_elab", "unsafe", "implemented_by", "extern", "IO", "stop", "set_option", "axiom", "csimp", "ofReduceBool"]

def readTool (env : Environment) (s : String) : Except String Syntax := do
  for w in banned do if (s.splitOn w).length > 1 then throw s!"uses the banned word {w}"
  if s.length > 1500 then throw "longer than 1500 characters"
  Parser.runParserCategory env `tactic ("(\n  " ++ s.replace "\n" "\n  " ++ "\n)") |>.mapError fun e => (e.splitOn "\n").headD e

def line (n : Name) : MetaM (Option Nat) := return (← findDeclarationRanges? n).map (·.range.pos.line)

/-- Is `c` a library theorem stated after the theorem being proved? Automation's own lemmas (the `Lean` namespace) are allowed. Helpers made during the proof are opened up. -/
partial def later (m ln : Nat) (c : Name) : StateT (Std.HashSet Name) MetaM (Option Name) := do
  if (← get).contains c then return none
  modify (·.insert c); let env ← getEnv
  let some info := env.find? c | return none
  match env.getModuleIdxFor? c with
  | none => for d in info.type.getUsedConstants ++ (info.value? (allowOpaque := true) |>.map (·.getUsedConstants) |>.getD #[]) do if let some b ← later m ln d then return some b
            return none
  | some i =>
    if !(info matches .thmInfo _) || c.getRoot == `Lean || i.toNat < m then return none
    if i.toNat > m then return some c
    let own := c.components.takeWhile (fun x => !x.isInternal); let c' := own.foldl (· ++ ·) .anonymous
    match ← line c' with | some l => return if l ≥ ln then some c else none | none => return none

/-- "proved", or why not. -/
def judge (t : Name) (m : Nat) (stx : Syntax) (beats : Nat) : TermElabM String := do
  let env ← getEnv; let some info := env.find? t | return "no such theorem"
  let some ln ← line t | return "no line"
  tryCatchRuntimeEx (do
    let root ← mkFreshExprMVar info.type; let h ← IO.getNumHeartbeats
    let left ← withTheReader Core.Context (fun c => { c with maxHeartbeats := beats * 1000, initHeartbeats := h, maxRecDepth := 1000 }) (Tactic.run root.mvarId! (do evalTactic stx))
    if !left.isEmpty then return "goals left"
    Term.synthesizeSyntheticMVarsNoPostponing; let p ← instantiateMVars root
    if p.hasExprMVar || p.hasSorry then return "unfinished"
    addDecl (.thmDecl { name := `checked_proof, levelParams := info.levelParams, type := info.type, value := p })
    let bad ← (later m ln `checked_proof).run' {}
    let axs := (← collectAxioms `checked_proof).filter (fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a))
    setEnv env
    if !axs.isEmpty then return s!"axiom {axs[0]!}"
    if let some b := bad then return s!"uses {b}, stated later"
    return "proved") (fun e => do setEnv env; return "failed: " ++ ((← e.toMessageData.toString).replace "\n" " ").take 160)
