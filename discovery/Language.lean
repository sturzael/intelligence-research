-- A word expands to a list of primitive operations.
theorem expand_exact {State Op : Type} (step : State → Op → State)
    (words : List (List Op)) (s : State) :
    words.foldl (fun x w => w.foldl step x) s = words.flatten.foldl step s := by
  induction words generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons, List.flatten_cons, List.foldl_append]
    exact ih _

theorem expansion_cost {Op : Type} (words : List (List Op)) :
    words.flatten.length = (words.map List.length).sum := by
  induction words with
  | nil => rfl
  | cons w ws ih => simp [ih]

#print axioms expand_exact
#print axioms expansion_cost

-- D12. Every allowed move commutes with replacing the labels on tiles.
inductive Move where
  | left | right | swap

def leftOne (xs : List Nat) :=
  match xs with
  | [] => []
  | a :: rest => rest ++ [a]

def moveTile (xs : List Nat) (m : Move) :=
  match m with
  | .left => leftOne xs
  | .right => (leftOne xs.reverse).reverse
  | .swap => match xs with
    | a :: b :: rest => b :: a :: rest
    | other => other

theorem left_map (f : Nat → Nat) (xs : List Nat) :
    leftOne (xs.map f) = (leftOne xs).map f := by
  cases xs <;> simp [leftOne]

theorem move_map (f : Nat → Nat) (xs : List Nat) (m : Move) :
    moveTile (xs.map f) m = (moveTile xs m).map f := by
  cases m with
  | left => exact left_map f xs
  | right => simp only [moveTile, ← List.map_reverse, left_map]
  | swap =>
    match xs with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => rfl

theorem program_map (f : Nat → Nat) (xs : List Nat) (p : List Move) :
    p.foldl moveTile (xs.map f) = (p.foldl moveTile xs).map f := by
  induction p generalizing xs with
  | nil => rfl
  | cons m ms ih => simp only [List.foldl_cons, move_map, ih]

theorem transfer_check (f : Nat → Nat) (xs : List Nat) (p q : List Move)
    (h : p.foldl moveTile xs = q.foldl moveTile xs) :
    p.foldl moveTile (xs.map f) = q.foldl moveTile (xs.map f) := by
  rw [program_map, program_map, h]

#print axioms transfer_check
