import Prover
open Lean Meta
run_meta do
  let env ← getEnv; let mut a := #[]
  for (n, c) in env.constants.map₁.toList do
    if let .thmInfo i := c then
      if autoName n then continue
      let some k := env.getModuleIdxFor? n | continue
      let md := env.header.moduleNames[k.toNat]!
      unless md.getRoot == `Init || md.getRoot == `Std do continue
      if (toString n).any (fun c => c == '«' || c == ' ' || c == '\t') then continue
      unless (toString n).toName == n do continue
      a := a.push (toString md, k.toNat, toString n, (← isProp i.type), i.type.approxDepth.toNat)
  for (m, k, n, p, d) in a.qsort (fun x y => x.2.1 < y.2.1 || x.2.1 == y.2.1 && x.2.2.1 < y.2.2.1) do IO.println s!"{k}\t{m}\t{n}\t{p}\t{d}"
