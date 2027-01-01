import discovery.representation.proofs.Horizon

/- Post hoc mathematical construction, independent of the scores.
   Ring size 2g, moves at most g+1 per word. The offset is g on all rings. -/
namespace Opposite
open RingTest (Op Word sites drift wrap bounds Faithful)
open RingTest.Op
open Offset

variable {g : Int} {p q : Word}

-- Keep a boundary bit. The second clause resolves an extra collision at g=3.
def mark (g : Int) (w : Word) : Bool :=
  (sites w).any fun i => decide (2*i - drift w = g ∨ (drift w = g ∧ i ≠ 0))

def tag (g : Int) (w : Word) : Bool × Bool := (decide (drift w < 0), mark g w)

private theorem mod_g (g x : Int) : x % (2*g) % g = x % g :=
  Int.emod_emod_of_dvd _ ⟨2, by omega⟩

private theorem residue (g : Int) (s : List Int) (x : Int) :
    run g (wrap (2*g)) s x % g = x % g := by
  induction s generalizing x with
  | nil => rfl
  | cons i t ih =>
    rw [run, ih]
    unfold RingTest.flip wrap
    split
    · rename_i e
      rw [e, mod_g, mod_g, Int.add_emod_right]
    · split
      · rename_i e
        rw [e, mod_g, mod_g, Int.add_emod_right]
      · rfl

private theorem congruent (h : Agree g (2*g) p q) : drift p % g = drift q % g := by
  have e := congrArg (· % g) (h 0)
  simp only [position] at e
  rw [mod_g, mod_g, Int.sub_emod, Int.sub_emod (run g _ (sites q) _) _ g,
    residue, residue, Int.emod_sub_emod, Int.sub_emod_emod, Int.emod_sub_emod,
    Int.sub_emod_emod, Int.emod_eq_emod_iff_emod_sub_eq_zero] at e
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  rw [show drift p - drift q = (0 % (2*g) - drift q) - (0 % (2*g) - drift p) by omega]
  rwa [← Int.emod_eq_emod_iff_emod_sub_eq_zero, eq_comm,
    Int.emod_eq_emod_iff_emod_sub_eq_zero]

-- A gap strictly between zero and one full turn requires every residue to be hit.
private theorem cover (h : Agree g (2*g) p q)
    (lo : drift q < drift p) (hi : drift p - drift q < 2*g) (x : Int) :
    ∃ i ∈ sites p ++ sites q, i%g = x%g := by
  apply Classical.byContradiction
  intro miss
  have fixed (s : List Int) (sub : ∀ i ∈ s, i ∈ sites p ++ sites q) :
      run g (wrap (2*g)) s (x%(2*g)) = x%(2*g) := by
    apply stays
    rintro y ⟨i, hi, rfl | rfl⟩ eq
    · exact miss ⟨y, sub y hi, by simpa only [wrap, mod_g] using congrArg (· % g) eq⟩
    · exact miss ⟨i, sub i hi, by
        simpa only [wrap, mod_g, Int.add_emod_right] using congrArg (· % g) eq⟩
  have e := h x
  simp only [position] at e
  rw [fixed (sites p) (fun i a => List.mem_append_left _ a),
      fixed (sites q) (fun i a => List.mem_append_right _ a)] at e
  have := close (by omega) (by omega) e
  omega

private theorem size_le {a b : List Nat} (nd : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons i t ih =>
    obtain ⟨out, rest⟩ := List.nodup_cons.mp nd
    have hi : i ∈ b := sub (by simp)
    have le := ih (b := b.erase i) rest (by
      intro j hj
      exact (List.mem_erase_of_ne (by intro e; exact out (e ▸ hj))).mpr
        (sub (List.mem_cons_of_mem _ hj)))
    rw [List.length_erase_of_mem hi] at le
    have := List.length_pos_of_mem hi
    simp only [List.length_cons]
    omega

private theorem budget (hg : 3 ≤ g) (h : Agree g (2*g) p q)
    (lo : drift q < drift p) (hi : drift p - drift q < 2*g) :
    g ≤ ((sites p).length : Int) + (sites q).length := by
  let b := (sites p ++ sites q).map (fun i => (i%g).toNat)
  have le := size_le (b := b) (List.nodup_range (n := g.toNat)) (by
    intro j hj
    have := List.mem_range.mp hj
    obtain ⟨i, mem, e⟩ := cover h lo hi j
    exact List.mem_map.mpr ⟨i, mem, by
      rw [e, Int.emod_eq_of_lt (by omega) (by omega)]; simp⟩)
  simp only [b, List.length_range, List.length_map, List.length_append] at le
  omega

-- With at most two rotations and zero net displacement, a walk cannot visit
-- both -1 and 1. Strip exchanges until the first rotation.
private theorem narrow (w : Word) (hw : w.length ≤ (sites w).length + 2)
    (hz : drift w = 0) : ¬ ((1 : Int) ∈ sites w ∧ (-1 : Int) ∈ sites w) := by
  induction w with
  | nil => simp [sites]
  | cons op w ih =>
    intro both
    cases op
    · simp only [sites, List.length_cons, List.length_map, drift] at hw hz both
      obtain ⟨i, mem, e⟩ := List.mem_map.mp both.2
      have := (bounds w).2.2 i mem
      omega
    · simp only [sites, List.length_cons, List.length_map, drift] at hw hz both
      obtain ⟨i, mem, e⟩ := List.mem_map.mp both.1
      have := (bounds w).2.2 i mem
      omega
    · simp [sites, drift] at hw hz both
      exact ih hw hz both

private theorem no_gap (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+1)
    (hq : (q.length : Int) ≤ g+1) (h : Agree g (2*g) p q)
    (t : tag g p = tag g q) (lo : drift q < drift p) : False := by
  have bp := bounds p
  have bq := bounds q
  have sign := congrArg Prod.fst t
  simp only [tag, decide_eq_decide] at sign
  have hi : drift p - drift q < 2*g := by omega
  have big : g ≤ drift p - drift q := by
    apply Classical.byContradiction
    intro small
    have := close (by omega) (by omega) (congruent h)
    omega
  have spend := budget hg h lo hi
  -- One trace has at most one exchange, the other at most two rotations.
  have force (a b : Word) (ha : (a.length : Int) ≤ g+1)
      (hb : (b.length : Int) ≤ g+1) (high : g ≤ drift a ∨ drift a ≤ -g-1)
      (low : -1 ≤ drift b ∧ drift b ≤ 1)
      (cost : g ≤ ((sites a).length : Int) + (sites b).length)
      (marks : mark g a = mark g b)
      (all : ∀ x, ∃ i ∈ sites a ++ sites b, i%g = x%g) : False := by
    have ba := bounds a
    have bb := bounds b
    have unmarked : mark g b ≠ true := by
      intro bad
      simp only [mark, List.any_eq_true, decide_eq_true_eq] at bad
      obtain ⟨i, im, e⟩ := bad
      have := bb.2.2 i im
      omega
    have zero (i : Int) (mem : i ∈ sites a) : i = 0 := by
      have := List.length_pos_of_mem mem
      apply Classical.byContradiction
      intro ne
      apply unmarked
      rw [← marks]
      exact List.any_eq_true.mpr ⟨i, mem, decide_eq_true (.inr ⟨by omega, ne⟩)⟩
    have hit (x : Int) (hx : x = 1 ∨ x = -1) : x ∈ sites b := by
      obtain ⟨i, mem, eq⟩ := all x
      rcases List.mem_append.mp mem with ia | ib
      · have := zero i ia
        have := close (by omega) (by omega) eq
        omega
      · have := bb.2.2 i ib
        have e := close (by omega) (by omega) eq
        exact e ▸ ib
    have left := hit 1 (.inl rfl)
    have right := hit (-1) (.inr rfl)
    have := bb.2.2 1 left
    have := bb.2.2 (-1) right
    exact narrow b (by omega) (by omega) ⟨left,right⟩
  by_cases positive : 0 ≤ drift q
  · exact force p q hp hq (by omega) (by omega) spend (congrArg Prod.snd t)
      (cover h lo hi)
  · apply force q p hq hp (by omega) (by omega) (by omega) (congrArg Prod.snd t.symm)
    intro x
    obtain ⟨i, mem, e⟩ := cover h lo hi x
    exact ⟨i, by simpa only [List.mem_append, or_comm] using mem, e⟩

private theorem band (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+1)
    (i : Int) (mem : i ∈ sites p) :
    -g ≤ 2*i-drift p ∧ 2*i-drift p ≤ g ∧
    (mark g p = true → -g < 2*i-drift p) ∧
    (mark g p = false → 2*i-drift p < g) := by
  have := (bounds p).2.2 i mem
  have := List.length_pos_of_mem mem
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro flag
    apply Classical.byContradiction
    intro small
    obtain ⟨j, e⟩ := List.length_eq_one_iff.mp (show (sites p).length = 1 by omega)
    simp only [mark, e, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq] at flag
    simp only [e, List.mem_singleton] at mem
    omega
  · intro flag
    apply Classical.byContradiction
    intro big
    have yes : mark g p = true :=
      List.any_eq_true.mpr ⟨i, mem, decide_eq_true (.inl (by omega))⟩
    simp [flag] at yes

private theorem marked_of_agree (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+1)
    (hq : (q.length : Int) ≤ g+1) (hd : drift p = drift q)
    {m : Int} (hm : 2*g < m) (h : Agree g m p q) (yes : mark g p = true) :
    mark g q = true := by
  simp only [mark, List.any_eq_true, decide_eq_true_eq] at yes ⊢
  obtain ⟨i, mem, key⟩ := yes
  have bp := bounds p
  have bi := bp.2.2 i mem
  have := List.length_pos_of_mem mem
  obtain ⟨j, e⟩ := List.length_eq_one_iff.mp (show (sites p).length = 1 by omega)
  simp only [e, List.mem_singleton] at mem
  subst j
  by_cases same : i ∈ sites q
  · exact ⟨i, same, by rw [← hd]; exact key⟩
  have fixed : run g (wrap m) (sites q) ((i+g)%m) = (i+g)%m := by
    apply stays
    rintro y ⟨k, hk, hy⟩ eq
    have := (bounds q).2.2 k hk
    have := List.length_pos_of_mem hk
    unfold wrap at eq
    have := close (by omega) (by omega) eq
    have : k = i := by omega
    exact same (this ▸ hk)
  have eq := unshift (by omega) hd h (i+g)
  have ne : (i+g)%m ≠ i%m := fun ee => by
    have := close (by omega) (by omega) ee
    omega
  rw [fixed, e] at eq
  simp [run, RingTest.flip, wrap, ne, Ne.symm ne] at eq

-- For every gap at least three, the two-bit post hoc rule is exact.
theorem exact_tag (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+1)
    (hq : (q.length : Int) ≤ g+1) (h : Agree g (2*g) p q) :
    tag g p = tag g q ↔ ∀ m, 2*g < m → Agree g m p q := by
  constructor
  · intro t m hm
    have hd : drift p = drift q := by
      rcases Int.lt_trichotomy (drift p) (drift q) with lt | eq | gt
      · exact False.elim (no_gap hg hq hp (fun x => (h x).symm) t.symm lt)
      · exact eq
      · exact False.elim (no_gap hg hp hq h t gt)
    have flag : mark g p = mark g q := congrArg Prod.snd t
    let P (x : Int) := Touched g (sites p ++ sites q) x
    have within (i : Int) (hi : i ∈ sites p ++ sites q) :
        -g ≤ 2*i-drift p ∧ 2*i-drift p ≤ g ∧
        (mark g p = true → -g < 2*i-drift p) ∧
        (mark g p = false → 2*i-drift p < g) := by
      rcases List.mem_append.mp hi with a | b
      · exact band hg hp i a
      · rw [hd, flag]
        exact band hg hq i b
    have inj (k : Int) (hk : 2*g ≤ k) : Faithful P k := by
      rintro x y ⟨i, hi, ex⟩ ⟨j, hj, ey⟩ eq
      have a := within i hi
      have b := within j hj
      cases e : mark g p <;> rw [e] at a b <;> simp at a b <;>
        exact close (by omega) (by omega) eq
    exact lift_eq
      (fun _ ⟨i,hi,e⟩ => ⟨i,List.mem_append_left _ hi,e⟩)
      (fun _ ⟨i,hi,e⟩ => ⟨i,List.mem_append_right _ hi,e⟩)
      (inj _ (by omega)) (inj _ (by omega)) (by omega) hd h
  · intro all
    let m := 2*((g+1).toNat : Int)+g
    have hm : 2*g < m := by unfold m; omega
    have eq := all m hm
    have hd := recover_drift (d := (g+1).toNat) (by omega : p.length ≤ _)
      (by omega : q.length ≤ _) (by omega) (by unfold m; omega) eq
    have a := marked_of_agree hg hp hq hd hm eq
    have b := marked_of_agree hg hq hp hd.symm hm (fun x => (eq x).symm)
    have same : mark g p = mark g q := by
      cases ep : mark g p <;> cases eq' : mark g q <;> simp_all only [Bool.false_eq_true,
        imp_self, implies_true, forall_const]
    simp only [tag, hd, same]

private theorem left_run (k : Nat) :
    drift (List.replicate k L) = (k : Int) ∧ sites (List.replicate k L) = [] := by
  induction k with
  | zero => simp [drift, sites]
  | succ k ih => simp [List.replicate_succ, drift, sites, ih.1, ih.2]

private theorem right_run (k : Nat) :
    drift (List.replicate k R) = -(k : Int) ∧ sites (List.replicate k R) = [] := by
  induction k with
  | zero => simp [drift, sites]
  | succ k ih =>
    simp [List.replicate_succ, drift, sites, ih.1, ih.2]
    omega

private theorem late_swap (k : Nat) :
    drift (List.replicate k L ++ [S]) = (k : Int) ∧
    sites (List.replicate k L ++ [S]) = [(k : Int)] := by
  induction k with
  | zero => simp [drift, sites]
  | succ k ih => simp [List.replicate_succ, drift, sites, ih.1, ih.2]

private theorem late_right (k : Nat) :
    drift (List.replicate k R ++ [S]) = -(k : Int) ∧
    sites (List.replicate k R ++ [S]) = [-(k : Int)] := by
  induction k with
  | zero => simp [drift, sites]
  | succ k ih =>
    simp [List.replicate_succ, drift, sites, ih.1, ih.2]
    omega

def witnesses (k : Nat) : List Word :=
  [S :: List.replicate k L, List.replicate k L ++ [S],
   S :: List.replicate k R, List.replicate k R ++ [S]]

private theorem four_tags (k : Nat) (hk : 3 ≤ (k : Int)) :
    ((witnesses k).map (tag k)).Nodup := by
  have e : (witnesses k).map (tag k) =
      [(false,false), (false,true), (true,true), (true,false)] := by
    simp only [witnesses, List.map_cons, List.map_nil, tag, mark, sites, drift,
      (left_run k).1, (left_run k).2, (right_run k).1, (right_run k).2,
      (late_swap k).1, (late_swap k).2, (late_right k).1, (late_right k).2]
    simp [show ¬(k : Int) < 0 by omega, show 0 < k by omega,
      show (-(k : Int)) ≠ k by omega,
      show 2*(k : Int)-k = k by omega, show 2*(-(k : Int))+k ≠ k by omega]
  rw [e]
  decide

private theorem common (k : Nat) (hk : 3 ≤ (k : Int)) (w : Word) (mem : w ∈ witnesses k) :
    (w.length : Int) ≤ (k : Int)+1 ∧
    ∀ x, position k (2*k) w x =
      (RingTest.flip 0 k (x%(2*k)) - k)%(2*(k : Int)) := by
  have forms : (w.length : Int) ≤ (k : Int)+1 ∧ (drift w = k ∨ drift w = -(k : Int)) ∧
      (sites w = [0] ∨ sites w = [(k : Int)] ∨ sites w = [-(k : Int)]) := by
    simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;>
      simp [sites, drift, (left_run k).1, (left_run k).2,
        (right_run k).1, (right_run k).2, (late_swap k).1, (late_swap k).2,
        (late_right k).1, (late_right k).2]
  obtain ⟨len,hd,hs⟩ := forms
  refine ⟨len, ?_⟩
  intro x
  have kg : (k : Int)%(2*k) = k := Int.emod_eq_of_lt (by omega) (by omega)
  have neg : (-(k : Int))%(2*k) = k := by
    have e := Int.add_emod_right (a := -(k : Int)) (b := 2*k)
    rw [show -(k : Int) + 2*k = k by omega, kg] at e
    exact e.symm
  have swap (y : Int) : RingTest.flip k 0 y = RingTest.flip 0 k y := by
    unfold RingTest.flip
    split <;> split <;> try omega
    all_goals split <;> omega
  have shift (y : Int) : (y - drift w)%(2*k) = (y - k)%(2*(k : Int)) := by
    rcases hd with a | a
    · rw [a]
    · rw [a, show y - -(k : Int) = y-k+2*k by omega, Int.add_emod_right]
  unfold position
  rw [shift]
  rcases hs with a | a | a <;>
    simp [a, run, wrap, kg, neg, show (k : Int)+k = 2*k by omega, show -(k : Int)+k = 0 by omega, swap]

theorem four_necessary {α : Type} (k : Nat) (hk : 3 ≤ (k : Int)) (f : Word → α)
    (safe : ∀ a b : Word, (a.length : Int) ≤ (k : Int)+1 → (b.length : Int) ≤ (k : Int)+1 →
      Agree k (2*k) a b → f a = f b → ∀ m, 2*(k : Int) < m → Agree k m a b) :
    ((witnesses k).map f).length = 4 ∧ ((witnesses k).map f).Nodup := by
  refine ⟨by rw [List.length_map]; rfl, List.pairwise_map.mpr ?_⟩
  apply (List.pairwise_map.mp (four_tags k hk)).imp_of_mem
  intro a b ha hb ne eq
  obtain ⟨la,oa⟩ := common k hk a ha
  obtain ⟨lb,ob⟩ := common k hk b hb
  have h : Agree k (2*k) a b := fun x => (oa x).trans (ob x).symm
  exact ne ((exact_tag hk la lb h).mpr (safe a b la lb h eq))

#print axioms exact_tag
#print axioms four_necessary
end Opposite
