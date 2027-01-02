import Std.Data.HashSet
import Main
/-! # Sanity check: breadth-first search with the Lean moves (`nbrs`, proved equal to `Move` in `mem_nbrs`) -/
namespace Cyc

def key (l : List Nat) : Nat := l.foldl (fun a x => a * 16 + x) 0

/-- Layer sizes of the breadth-first search from the sorted arrangement. -/
partial def layers (n : Nat) : List Nat := Id.run do
  let start := List.range n
  let mut seen : Std.HashSet Nat := Std.HashSet.emptyWithCapacity 8192 |>.insert (key start)
  let mut cur := [start]
  let mut out := []
  while !cur.isEmpty do
    out := cur.length :: out
    let mut nxt := []
    for l in cur do
      for l' in nbrs l do
        unless seen.contains (key l') do
          seen := seen.insert (key l')
          nxt := l' :: nxt
    cur := nxt
  return out.reverse

def report (n : Nat) : String :=
  let L := layers n
  s!"n={n} layers={L} reached={L.foldl (· + ·) 0} diameter={L.length - 1} formula={n * (n - 1) / 6 + 1}"

#eval report 4
#eval report 5
#eval report 6
#eval report 7

end Cyc
