import Std.Data.HashSet
import CCutoff
import Table
/-! Evaluates one phase of the model, for test/model_test.py. Every machine, every heard set, every leader. Guards, counting of messages, and the toss are those of the model. -/
open Machines
def sets (n : Nat) : List (Fin n → Bool) := each [false, true] n
def dedup [BEq α] [Hashable α] (l : List α) : List α := (Std.HashSet.ofList l).toList
def may (d n : Nat) (l : Fin n) (k : Link) (G H : Guard) (x : Sent n) (S : Fin n → Bool) (p : Fin n) : List (Vote × Vote) :=
  (pairs votes votes).filter fun u => if k.way = .conv ∧ p ≠ l then u.1 = none ∧ u.2 = none else G.gives d n (x (k.counts l S)) u.1 ∧ H.gives d n (x (k.counts l S)) u.2
def okFor (d n : Nat) (l : Fin n) (k : Link) (S : Fin n → Bool) (p : Fin n) : Bool := (k.net.hear.all fun c => (k.way == .conv && p != l) || c * n < d * count S) && (!k.lead || S l)
def prod : (n : Nat) → (Fin n → List α) → List (List α)
  | 0, _ => [[]]
  | n + 1, f => (f 0).flatMap fun a => (prod n fun p => f p.succ).map (a :: ·)
def fld (n : Nat) (l : List Vote) : Fin n → Vote := fun p => l[p.val]?.getD none
def r2 (d n : Nat) (l : Fin n) (k : Link) (G H : Guard) (x : Sent n) : List (List Vote × List Vote) :=
  let all := if k.net.same then (sets n).flatMap fun S => if (List.finRange n).all (okFor d n l k S) then prod n (may d n l k G H x S) else []
    else prod n fun p => dedup ((sets n).flatMap fun S => if okFor d n l k S p then may d n l k G H x S p else [])
  dedup (all.map List.unzip)
def r1 (d n : Nat) (l : Fin n) (k : Link) (G : Guard) (x : Sent n) : List (List Vote) := dedup ((r2 d n l k G G x).map Prod.fst)
def lrun (d n : Nat) (l : Fin n) : Line → Sent n → List (List Vote)
  | .last k G, x => r1 d n l k G x
  | .more k G rest, x => dedup ((r1 d n l k G x).flatMap fun z => lrun d n l rest (heard (fld n z)))
def srun (d n : Nat) (l : Fin n) : Stage → Sent n → List (List Vote × List Vote)
  | .stem k G rest, x => dedup ((r1 d n l k G x).flatMap fun y => srun d n l rest (heard (fld n y)))
  | .fork k G H a b, x => dedup ((r2 d n l k G H x).flatMap fun (y, z) => pairs (match a with | none => [y] | some P => lrun d n l P (heard (fld n y))) (match b with | none => [z] | some P => lrun d n l P (heard (fld n z))))
  | .apart a b, x => pairs (match a with | none => [List.replicate n none] | some P => lrun d n l P x) (match b with | none => [List.replicate n none] | some P => lrun d n l P x)
def str : Vote → String | none => "-" | some false => "0" | some true => "1"
def show_ (d n : Nat) (lucky : Bool) (tab : List (List Bool)) (A : Stage) : String :=
  let alg : Algorithm := ⟨fun _ => A, false, true, fun _ => lucky, fun a b => (tab[a]?.getD [])[b]?.getD false⟩
  let out := (sets n).flatMap fun a => (List.finRange n).flatMap fun l => (srun d n l A (inputs false a fun _ => 0)).flatMap fun (i, c) =>
    (if lucky then [fun _ => alg.bit d n (fld n i)] else sets n).map fun flip =>
      let new := fun p => (fld n i p).getD (if alg.coins && A.updates then flip p else a p)
      let s := fun (f : Fin n → Vote) => String.join ((List.finRange n).map fun p => str (f p))
      s (full a) ++ ":" ++ s (fld n c) ++ ":" ++ s (full new)
  " ".intercalate (dedup out)
