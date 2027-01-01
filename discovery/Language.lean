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
