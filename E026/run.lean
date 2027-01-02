import Judge
open Lean Meta Elab Tactic
set_option maxHeartbeats 0
/- THEOREMS: module number, module, theorem, family, by tabs. TOOLS: a JSON list of texts. OUT: one JSON line for each theorem and tool. -/
run_elab do
  let get (s : String) : IO String := do return (← IO.getEnv s).getD ""
  let rows := (← IO.FS.lines ⟨← get "THEOREMS"⟩).map (·.splitOn "\t"); let env0 ← getEnv; let beats := ((← get "BEATS").toNat?).getD 20000
  let some tools := (Json.parse (← IO.FS.readFile ⟨← get "TOOLS"⟩)).toOption.bind (·.getArr?.toOption) | throwError "bad tools"
  let h ← IO.FS.Handle.mk ⟨← get "OUT"⟩ .append; let mut cur := 1000000; let mut parsed := #[]
  for j in tools do parsed := parsed.push (readTool env0 (j.getStr?.toOption.getD ""))
  for r in rows do
    let [k, _, n, _] := r | continue
    if k.toNat! != cur then setEnv env0; cur := k.toNat!; setSimp cur
    for p in parsed, i in [0:parsed.size] do
      let t0 ← IO.monoMsNow
      let v ← match p with
        | .error e => pure s!"does not parse: {e}"
        | .ok stx => withEnableInfoTree false <| withoutModifyingEnv <| judge n.toName cur stx beats
      h.putStrLn (Json.mkObj [("theorem", n), ("tool", i), ("verdict", v), ("ms", (← IO.monoMsNow) - t0)]).compress
  h.flush
