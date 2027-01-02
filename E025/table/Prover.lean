import Lean
import Std
open Lean Meta Elab Tactic

/-- Names that are machine-made rather than stated by a person. -/
def autoName (n : Name) : Bool :=
  n.isInternal || n.isInternalDetail || match n with
  | .str _ s => s ∈ ["injEq", "inj", "sizeOf_spec", "eq_def", "congr_simp", "noConfusion", "ext_iff", "hinj", "induct", "fun_cases", "induct_unfolding", "fun_cases_unfolding"] || s.startsWith "eq_" && (s.drop 3).all Char.isDigit || s.startsWith "instLawful" || s.startsWith "_"
  | _ => true

/-- Data variables we can split or do induction on, in order. -/
def dataVars (g : MVarId) : MetaM (Array LocalDecl) := g.withContext do
  let mut r := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.binderInfo.isInstImplicit then continue
    let t ← whnfR d.type
    if (← isProp t) || (← isClass? t).isSome then continue
    if let .const c _ := t.getAppFn then
      if let some (.inductInfo i) := (← getEnv).find? c then
        if i.ctors.length > 1 || i.isRec then r := r.push d
  return r

def hypToSplit (g : MVarId) : MetaM (Option LocalDecl) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← whnfR d.type
    if !(← isProp t) then continue
    if [``And, ``Or, ``Exists, ``False, ``Iff].any (t.isAppOf ·) then return some d
  return none

/-- Definitions in the goal that could be opened. -/
def defsIn (g : MVarId) : MetaM (Array Name) := g.withContext do
  let e ← instantiateMVars (← g.getType); let env ← getEnv; let mut r := #[]
  for c in e.getUsedConstants do
    if let some (.defnInfo _) := env.find? c then
      if !(← isInstance c) && !(← isReducible c) && !env.isProjectionFn c && !(isClass env c) && !c.isInternal then r := r.push c
  return r

def atoms : Array String := #["simp", "simp_all", "simp_defs", "omega", "rfl", "decide", "grind", "cases_var", "cases_hyp", "induct_first", "induct_last", "ext", "split", "constructor", "unfold"]

def onVar (g : MVarId) (d : LocalDecl) (ind : Bool) : TacticM Unit := g.withContext do
  let n := Name.mkSimple "xx_"; let g ← g.rename d.fvarId n; replaceMainGoal [g]
  let id := mkIdent n
  if ind then evalTactic (← `(tactic| induction $id:ident)) else evalTactic (← `(tactic| cases $id:ident))

def runAtom (self : Name) (k : Nat) : TacticM Unit := do
  let g ← getMainGoal
  match atoms[k]! with
  | "simp" => evalTactic (← `(tactic| simp))
  | "simp_all" => evalTactic (← `(tactic| simp_all))
  | "simp_defs" =>
    let ds ← defsIn g; if ds.isEmpty then throwError "none"
    let ls ← ds.mapM fun d => `(Parser.Tactic.simpLemma| $(mkIdent (`_root_ ++ d)):term)
    evalTactic (← `(tactic| simp [$ls,*]))
  | "omega" => evalTactic (← `(tactic| omega))
  | "rfl" => evalTactic (← `(tactic| rfl))
  | "decide" => evalTactic (← `(tactic| decide))
  | "grind" => evalTactic (← `(tactic| grind only))
  | "cases_var" => let v ← dataVars g; if h : v.size > 0 then onVar g v[0] false else throwError "none"
  | "cases_hyp" => match ← hypToSplit g with | some d => onVar g d false | none => throwError "none"
  | "induct_first" => let v ← dataVars g; if h : v.size > 0 then onVar g v[0] true else throwError "none"
  | "induct_last" => let v ← dataVars g; if h : v.size > 1 then onVar g v[v.size-1] true else throwError "none"
  | "ext" => evalTactic (← `(tactic| ext))
  | "split" => evalTactic (← `(tactic| split))
  | "constructor" => evalTactic (← `(tactic| constructor))
  | "unfold" =>
    let ds ← defsIn g; if h : ds.size > 0 then replaceMainGoal [← (do let r ← g.deltaTarget (· == ds[0]); if r == g then throwError "none" else pure r)] else throwError "none"
  | _ => throwError "unknown"

structure St where
  goals : List MVarId
  saved : Term.SavedState

def BEATS := 2000  -- thousand small allocations per step; repeatable, unlike seconds
def limited (x : TermElabM α) : TermElabM α := do
  let h ← IO.getNumHeartbeats
  withTheReader Core.Context (fun c => { c with maxHeartbeats := BEATS * 1000, initHeartbeats := h, maxRecDepth := 400 }) x

/-- One step on every open goal. Goals it can't move stay as they are. none = nothing changed. -/
def step (self : Name) (s : St) (k : Nat) : TermElabM (Option St × Nat) := do
  s.saved.restore; let h0 ← IO.getNumHeartbeats; let mut out := []; let mut moved := false
  for g in s.goals do
    if ← g.isAssigned then moved := true; continue
    let b ← Term.saveState
    let r ← tryCatchRuntimeEx (do let gs ← limited (Tactic.run g (runAtom self k)); if gs == [g] then pure none else pure (some gs)) (fun _ => pure none)
    match r with
    | some gs => out := out ++ gs; moved := true
    | none => b.restore; out := out ++ [g]
    if out.length > 24 then return (none, (← IO.getNumHeartbeats) - h0)
  let used := (← IO.getNumHeartbeats) - h0
  let left ← out.filterM fun g => return !(← g.isAssigned)
  if moved then return (some ⟨left, ← Term.saveState⟩, used) else return (none, used)

/-- Does a constant lean on `t`, directly or through others? Only modules that come after t's module can.
Helper lemmas made during the proof (omega and grind make these) belong to no module, so we look inside them too. -/
partial def leans (t : Name) (m : Nat) (c : Name) : StateT (Std.HashMap Name Bool) MetaM Bool := do
  if c == t || c == ``sorryAx || c == ``Lean.ofReduceBool || c == ``Lean.ofReduceNat || c == ``Lean.trustCompiler then return true
  if let some b := (← get)[c]? then return b
  let env ← getEnv
  if let some i := env.getModuleIdxFor? c then if i.toNat < m then return false
  modify (·.insert c false)
  let some info := env.find? c | return true  -- a name nobody knows: refuse
  if info matches .axiomInfo _ then if !(c ∈ [``propext, ``Classical.choice, ``Quot.sound]) then return true  -- a helper lemma the kernel refused is kept as an axiom
  let cs := info.type.getUsedConstants ++ (info.value? (allowOpaque := true) |>.map (·.getUsedConstants) |>.getD #[]) ++ (match info with | .inductInfo i => i.ctors.toArray | _ => #[])
  for d in cs do if ← leans t m d then modify (·.insert c true); return true
  return false

/-- Accept only if the finished proof passes Lean's kernel, uses no gaps, and does not lean on the theorem itself. -/
def accept (t : Name) (m : Nat) (info : ConstantInfo) (root : Expr) (s : St) : TermElabM Bool := do
  s.saved.restore
  let p ← instantiateMVars root
  if p.hasExprMVar || p.hasSorry then return false
  let env ← getEnv
  let ok ← tryCatchRuntimeEx (do addDecl (.thmDecl { name := `checked_proof, levelParams := info.levelParams, type := info.type, value := p }); pure true) (fun _ => pure false)
  let env' ← getEnv; setEnv env
  if !ok then return false
  let cs := (env'.find? `checked_proof |>.bind (·.value? (allowOpaque := true)) |>.map (·.getUsedConstants) |>.getD #[])
  if cs.any (fun c => c == ``sorryAx || c == ``Lean.ofReduceBool || c == ``Lean.trustCompiler) then return false
  let (bad, _) ← (cs.anyM (leans t m)).run {}
  return !bad

def setSimp (m : Nat) : CoreM Unit := do
  let env ← getEnv; let s := simpExtension.getState env
  let late := s.lemmaNames.fold (init := #[]) fun a o => match env.getModuleIdxFor? o.key with | some i => if i.toNat ≥ m then a.push o else a | none => a
  modifyEnv fun e => simpExtension.modifyState e fun s => { s with erased := late.foldl (fun x o => x.insert o) s.erased }

def DEPTH := 3
/-- Explore every script of up to DEPTH steps. Returns one line per step tried: path, outcome (0 nothing, 1 moved, 2 proved), cost. -/
partial def explore (t : Name) (m : Nat) (info : ConstantInfo) (root : Expr) (s : St) (path : String) (d : Nat) (out : IO.Ref (Array String)) : TermElabM Unit := do
  for k in [0:atoms.size] do
    let (r, c) ← step t s k; let p := path ++ String.singleton (Char.ofNat (97 + k))
    match r with
    | none => out.modify (·.push s!"{p}0{c / 1000}")
    | some s' =>
      if s'.goals.isEmpty then
        let ok ← accept t m info root s'
        out.modify (·.push s!"{p}{if ok then 2 else 0}{"/"}{c / 1000}")
      else
        out.modify (·.push s!"{p}1/{c / 1000}")
        if d + 1 < DEPTH then explore t m info root s' p (d + 1) out

def tryTheorem (t : Name) : TermElabM (Array String) := do
  let env ← getEnv; let some info := env.find? t | return #[]
  let some i := env.getModuleIdxFor? t | return #[]
  let root ← mkFreshExprMVar info.type
  let (_, g) ← root.mvarId!.intros
  let out ← IO.mkRef #[]
  explore t i.toNat info root ⟨[g], ← Term.saveState⟩ "" 0 out
  out.get
