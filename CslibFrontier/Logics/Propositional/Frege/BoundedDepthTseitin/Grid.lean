/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Tseitin

/-!
# 2D Grid and Degree-3 Subdivided Grid Tseitin Formulas

Defines the `(2n + 1) × (2n + 1)` 2D grid graph (`gridEnds`, `gridCharge`, `gridTseitinCNF`,
`4-CNF`) and its degree-3 vertex-split 2-layer grid (`grid3Ends`, `grid3Charge`, `grid3TseitinCNF`,
`3-CNF`), together with degree bounds, odd total diagonal charge, unsatisfiability, and explicit
local incidence-parity identities.
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset Cslib.Logic.PL

/-! ### Part 1: The `(2n + 1) × (2n + 1)` 2D grid graph and `4-CNF` Tseitin formula -/

/-- Vertices of the `m × m` 2D grid graph. -/
abbrev GridVertex (m : ℕ) : Type := Fin m × Fin m

/-- Edges of the `m × m` 2D grid graph: `Sum.inl (r, c)` is the horizontal edge between
`(r, c)` and `(r, c + 1)`, and `Sum.inr (r, c)` is the vertical edge between `(r, c)` and
`(r + 1, c)`. -/
abbrev GridEdge (m : ℕ) : Type := (Fin m × Fin (m - 1)) ⊕ (Fin (m - 1) × Fin m)

/-- Endpoint map of the `m × m` 2D grid graph. -/
@[expose] def gridEnds (m : ℕ) : GridEdge m → Sym2 (GridVertex m)
  | .inl (r, c) => s((r, ⟨c.val, by omega⟩), (r, ⟨c.val + 1, by omega⟩))
  | .inr (r, c) => s((⟨r.val, by omega⟩, c), (⟨r.val + 1, by omega⟩, c))

/-- Odd diagonal charge on the `(2n + 1) × (2n + 1)` 2D grid: charge `true` on `(u, u)` and
`false` off the diagonal. -/
@[expose] def gridCharge (n : ℕ) (v : GridVertex (2 * n + 1)) : Bool :=
  decide (v.1 = v.2)

/-- Canonical `4-CNF` Tseitin formula on the `(2n + 1) × (2n + 1)` 2D grid graph with odd
diagonal charge. -/
@[expose] noncomputable def gridTseitinCNF (n : ℕ) : CNF (GridEdge (2 * n + 1)) :=
  CNF.tseitinFormula (gridEnds (2 * n + 1)) (gridCharge n)

private theorem gridEnds_not_isDiag (m : ℕ) (e : GridEdge m) : ¬ (gridEnds m e).IsDiag := by
  rcases e with ⟨r, c⟩ | ⟨r, c⟩ <;> simp [gridEnds, Fin.ext_iff]

/-- Characterization of incidence in `gridEnds m`: since `gridEnds` has no self-loops,
an edge `e` is incident to `v` if and only if `v ∈ gridEnds m e`. -/
theorem mem_incidence_gridEnds_iff {m : ℕ} {v : GridVertex m} {e : GridEdge m} :
    e ∈ Multigraph.incidence (gridEnds m) v ↔ v ∈ gridEnds m e := by
  simp [Multigraph.incidence, gridEnds_not_isDiag]

/-- Explicit candidate list of at most 4 incident edges at a grid vertex `v = (r, c)`:
left, right, up, down. -/
private def gridIncList (m : ℕ) (v : GridVertex m) : List (GridEdge m) :=
  (if hL : 0 < v.2.val then [.inl (v.1, ⟨v.2.val - 1, by omega⟩)] else []) ++
  (if hR : v.2.val + 1 < m then [.inl (v.1, ⟨v.2.val, by omega⟩)] else []) ++
  (if hU : 0 < v.1.val then [.inr (⟨v.1.val - 1, by omega⟩, v.2)] else []) ++
  (if hD : v.1.val + 1 < m then [.inr (⟨v.1.val, by omega⟩, v.2)] else [])

private theorem length_gridIncList_le (m : ℕ) (v : GridVertex m) :
    (gridIncList m v).length ≤ 4 := by
  unfold gridIncList
  simp only [List.length_append]
  split_ifs <;> simp

private theorem mem_dite_singleton_nil {α : Type*} {p : Prop} [Decidable p]
    (a : p → α) (x : α) :
    x ∈ (if h : p then [a h] else []) ↔ ∃ h : p, x = a h := by
  split_ifs with h
  · simp [h]
  · simp [h]

private theorem fin_adj_iff_prev_or_self {m : ℕ} {a : Fin m} {a' : Fin (m - 1)} :
    (a = ⟨a'.val, by omega⟩ ∨ a = ⟨a'.val + 1, by omega⟩) ↔
      (∃ _ : 0 < a.val, a' = ⟨a.val - 1, by omega⟩) ∨
      (∃ _ : a.val + 1 < m, a' = ⟨a.val, by omega⟩) := by
  constructor
  · rintro (h | h)
    · have hv : a.val = a'.val := congrArg Fin.val h
      have hlt : a'.val < m - 1 := a'.isLt
      exact Or.inr ⟨by omega, Fin.ext hv.symm⟩
    · have hv : a.val = a'.val + 1 := congrArg Fin.val h
      exact Or.inl ⟨by omega, Fin.ext (by
        dsimp only
        omega)⟩
  · rintro (⟨hL, h⟩ | ⟨hR, h⟩)
    · have hv : a'.val = a.val - 1 := congrArg Fin.val h
      exact Or.inr (Fin.ext (by
        dsimp only
        omega))
    · have hv : a'.val = a.val := congrArg Fin.val h
      exact Or.inl (Fin.ext hv.symm)

private theorem fin_adj_and_left_iff {m : ℕ} {P : Prop} {a : Fin m} {a' : Fin (m - 1)} :
    ((P ∧ a = ⟨a'.val, by omega⟩) ∨ (P ∧ a = ⟨a'.val + 1, by omega⟩)) ↔
      (∃ _ : 0 < a.val, P ∧ a' = ⟨a.val - 1, by omega⟩) ∨
      (∃ _ : a.val + 1 < m, P ∧ a' = ⟨a.val, by omega⟩) := by
  rw [← and_or_left, fin_adj_iff_prev_or_self]
  by_cases hP : P <;> simp [hP]

private theorem fin_adj_and_right_iff {m : ℕ} {P : Prop} {a : Fin m} {a' : Fin (m - 1)} :
    ((a = ⟨a'.val, by omega⟩ ∧ P) ∨ (a = ⟨a'.val + 1, by omega⟩ ∧ P)) ↔
      (∃ _ : 0 < a.val, a' = ⟨a.val - 1, by omega⟩ ∧ P) ∨
      (∃ _ : a.val + 1 < m, a' = ⟨a.val, by omega⟩ ∧ P) := by
  simpa only [and_comm] using fin_adj_and_left_iff (P := P) (a := a) (a' := a')

private theorem mem_incidence_gridEnds_iff_mem_gridIncList {m : ℕ} {v : GridVertex m}
    {e : GridEdge m} :
    e ∈ Multigraph.incidence (gridEnds m) v ↔ e ∈ gridIncList m v := by
  rw [mem_incidence_gridEnds_iff]
  rcases v with ⟨r, c⟩
  rcases e with ⟨r', c'⟩ | ⟨r', c'⟩
  · simp only [gridEnds, Sym2.mem_iff, Prod.mk.injEq, gridIncList, List.mem_append,
      mem_dite_singleton_nil, Sum.inl.injEq, reduceCtorEq, exists_false, or_false,
      eq_comm (a := r')]
    exact fin_adj_and_left_iff
  · simp only [gridEnds, Sym2.mem_iff, Prod.mk.injEq, gridIncList, List.mem_append,
      mem_dite_singleton_nil, Sum.inr.injEq, reduceCtorEq, exists_false, false_or, or_false,
      eq_comm (a := c')]
    exact fin_adj_and_right_iff

/-- Every vertex of the `m × m` 2D grid has degree at most `4`. -/
theorem card_incidence_gridEnds_le (m : ℕ) (v : GridVertex m) :
    #(Multigraph.incidence (gridEnds m) v) ≤ 4 := by
  have hsub : Multigraph.incidence (gridEnds m) v ⊆ (gridIncList m v).toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (mem_incidence_gridEnds_iff_mem_gridIncList.mp he)
  exact (Finset.card_le_card hsub).trans
    ((List.toFinset_card_le _).trans (length_gridIncList_le m v))

private theorem parityOn_eq_decide_card_mod_two {ι : Type*} (s : Finset ι)
    (f : ι → Bool) :
    parityOn s f = decide (#{v ∈ s | f v = true} % 2 = 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [parityOn]
  | @insert a t hat ih =>
    rw [parityOn_insert hat, ih, Finset.filter_insert]
    cases hfa : f a
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.true_xor, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [hat])]
      rcases Nat.mod_two_eq_zero_or_one #{v ∈ t | f v = true} with h | h
      · have h1 : (#{v ∈ t | f v = true} + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h1 : (#{v ∈ t | f v = true} + 1) % 2 = 0 := by omega
        simp [h, h1]

private theorem parityOn_eq_true_of_filter_eq_image {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} {f : V → Bool} (g : Fin (2 * n + 1) → V) (hg : Function.Injective g)
    (heq : Finset.univ.filter (fun v : V => f v = true) = Finset.univ.image g) :
    parityOn Finset.univ f = true := by
  rw [parityOn_eq_decide_card_mod_two, heq, Finset.card_image_of_injective _ hg, Finset.card_fin]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  simp [hmod]

private theorem parityOn_toFinset_eq_foldr {α : Type*} [DecidableEq α] (f : α → Bool)
    (l : List α) (hnd : l.Nodup) :
    parityOn l.toFinset f = l.foldr (fun e acc => f e ^^ acc) false := by
  induction l with
  | nil => simp [parityOn]
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, parityOn_insert (by simp [hat]), ih ht, List.foldr_cons]

private theorem foldr_xor_append {α : Type*} (f : α → Bool) (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldr (fun e acc => f e ^^ acc) false =
      ((l₁.foldr (fun e acc => f e ^^ acc) false) ^^
        (l₂.foldr (fun e acc => f e ^^ acc) false)) := by
  induction l₁ with
  | nil => simp only [List.nil_append, List.foldr_nil, Bool.false_xor]
  | cons a t ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    cases f a <;> cases t.foldr (fun e acc => f e ^^ acc) false <;>
      cases l₂.foldr (fun e acc => f e ^^ acc) false <;> rfl

private theorem foldr_xor_dite_singleton {α : Type*} (g : α → Bool) (p : Prop) [Decidable p]
    (e : p → α) :
    (if hp : p then [e hp] else []).foldr (fun x acc => g x ^^ acc) false =
      if hp : p then g (e hp) else false := by
  split_ifs <;> simp

private theorem nodup_gridIncList (m : ℕ) (v : GridVertex m) : (gridIncList m v).Nodup := by
  rcases v with ⟨r, c⟩
  dsimp only [gridIncList]
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨by split_ifs <;> simp, by split_ifs <;> simp, ?_⟩, by split_ifs <;> simp, ?_⟩,
    by split_ifs <;> simp, ?_⟩
  · intro x hx y hy hEq
    simp only [mem_dite_singleton_nil] at hx hy
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, rfl⟩ := hy
    simp only [Sum.inl.injEq, Prod.mk.injEq, true_and, Fin.ext_iff] at hEq
    omega
  · intro x hx y hy hEq
    simp only [mem_dite_singleton_nil] at hy
    obtain ⟨_, rfl⟩ := hy
    simp only [List.mem_append, mem_dite_singleton_nil] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hEq
  · intro x hx y hy hEq
    simp only [mem_dite_singleton_nil] at hy
    obtain ⟨_, rfl⟩ := hy
    simp only [List.mem_append, mem_dite_singleton_nil] at hx
    rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · cases hEq
    · cases hEq
    · simp only [Sum.inr.injEq, Prod.mk.injEq, and_true, Fin.ext_iff] at hEq
      omega

/-- Explicit 4-neighbor XOR formula for `parityOn` over the edges incident to `(r, c)` in
`gridEnds m`. -/
theorem parityOn_gridEnds_eq (m : ℕ) (r c : Fin m) (f : GridEdge m → Bool) :
    parityOn (Multigraph.incidence (gridEnds m) (r, c)) f =
      ((if hL : 0 < c.val then f (.inl (r, ⟨c.val - 1, by omega⟩)) else false) ^^
        (if hR : c.val + 1 < m then f (.inl (r, ⟨c.val, by omega⟩)) else false) ^^
        (if hU : 0 < r.val then f (.inr (⟨r.val - 1, by omega⟩, c)) else false) ^^
        (if hD : r.val + 1 < m then f (.inr (⟨r.val, by omega⟩, c)) else false)) := by
  have hset : Multigraph.incidence (gridEnds m) (r, c) = (gridIncList m (r, c)).toFinset := by
    ext e
    rw [mem_incidence_gridEnds_iff_mem_gridIncList, List.mem_toFinset]
  rw [hset, parityOn_toFinset_eq_foldr f _ (nodup_gridIncList m (r, c))]
  dsimp only [gridIncList]
  rw [foldr_xor_append, foldr_xor_append, foldr_xor_append,
    foldr_xor_dite_singleton, foldr_xor_dite_singleton,
    foldr_xor_dite_singleton, foldr_xor_dite_singleton]

/-- The total diagonal charge on the `(2n + 1) × (2n + 1)` 2D grid is odd (`true`). -/
theorem parityOn_gridCharge (n : ℕ) : parityOn Finset.univ (gridCharge n) = true := by
  refine parityOn_eq_true_of_filter_eq_image (fun u : Fin (2 * n + 1) => (u, u))
    (fun _ _ h => (Prod.mk.inj h).1) ?_
  ext ⟨r, c⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, gridCharge, decide_eq_true_eq,
    Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro rfl
    exact ⟨r, rfl, rfl⟩
  · rintro ⟨u, rfl, rfl⟩
    rfl

/-- The `4-CNF` 2D grid Tseitin formula `gridTseitinCNF n` is unsatisfiable for every `n`. -/
theorem not_satisfiable_gridTseitinCNF (n : ℕ) : ¬ (gridTseitinCNF n).Satisfiable :=
  CNF.not_satisfiable_tseitinFormula (parityOn_gridCharge n)

/-- Every clause of `gridTseitinCNF n` has width at most `4` (`4-CNF`). -/
theorem width_le_four_gridTseitinCNF {n : ℕ} {c : Clause (GridEdge (2 * n + 1))}
    (hc : c ∈ gridTseitinCNF n) : c.length ≤ 4 :=
  CNF.length_le_of_mem_tseitinFormula (card_incidence_gridEnds_le (2 * n + 1)) hc

/-! ### Part 2: Degree-3 subdivided grid graph and `3-CNF` Tseitin formula -/

/-- Vertices of the degree-3 subdivided `m × m` grid: `(r, c, false)` carries the horizontal edges
and `(r, c, true)` carries the vertical edges, linked by a bridge edge. -/
abbrev Grid3Vertex (m : ℕ) : Type := Fin m × Fin m × Bool

/-- Edges of the degree-3 subdivided `m × m` grid: horizontal/vertical `GridEdge m` edges plus
one bridge edge `Sum.inr (r, c)` per cell. -/
abbrev Grid3Edge (m : ℕ) : Type := GridEdge m ⊕ (Fin m × Fin m)

/-- Endpoint map of the degree-3 subdivided `m × m` grid graph. -/
@[expose] def grid3Ends (m : ℕ) : Grid3Edge m → Sym2 (Grid3Vertex m)
  | .inl (.inl (r, c)) => s((r, ⟨c.val, by omega⟩, false), (r, ⟨c.val + 1, by omega⟩, false))
  | .inl (.inr (r, c)) => s((⟨r.val, by omega⟩, c, true), (⟨r.val + 1, by omega⟩, c, true))
  | .inr (r, c) => s((r, c, false), (r, c, true))

/-- Odd diagonal charge on the degree-3 subdivided `(2n + 1) × (2n + 1)` grid: charge `true` on
`(u, u, false)` and `false` elsewhere. -/
@[expose] def grid3Charge (n : ℕ) : Grid3Vertex (2 * n + 1) → Bool
  | (r, c, b) => decide (r = c ∧ b = false)

/-- Canonical `3-CNF` Tseitin formula on the degree-3 subdivided `(2n + 1) × (2n + 1)` grid. -/
@[expose] noncomputable def grid3TseitinCNF (n : ℕ) : CNF (Grid3Edge (2 * n + 1)) :=
  CNF.tseitinFormula (grid3Ends (2 * n + 1)) (grid3Charge n)

private theorem grid3Ends_not_isDiag (m : ℕ) (e : Grid3Edge m) : ¬ (grid3Ends m e).IsDiag := by
  rcases e with (⟨r, c⟩ | ⟨r, c⟩) | ⟨r, c⟩ <;> simp [grid3Ends, Fin.ext_iff]

/-- Characterization of incidence in `grid3Ends m`: since `grid3Ends` has no self-loops,
an edge `e` is incident to `v` if and only if `v ∈ grid3Ends m e`. -/
theorem mem_incidence_grid3Ends_iff {m : ℕ} {v : Grid3Vertex m} {e : Grid3Edge m} :
    e ∈ Multigraph.incidence (grid3Ends m) v ↔ v ∈ grid3Ends m e := by
  simp [Multigraph.incidence, grid3Ends_not_isDiag]

/-- Explicit candidate list of at most 3 incident edges at a degree-3 subdivided grid vertex. -/
private def grid3IncList (m : ℕ) (v : Grid3Vertex m) : List (Grid3Edge m) :=
  match v with
  | (r, c, false) =>
    (if hL : 0 < c.val then [.inl (.inl (r, ⟨c.val - 1, by omega⟩))] else []) ++
    (if hR : c.val + 1 < m then [.inl (.inl (r, ⟨c.val, by omega⟩))] else []) ++
    [.inr (r, c)]
  | (r, c, true) =>
    (if hU : 0 < r.val then [.inl (.inr (⟨r.val - 1, by omega⟩, c))] else []) ++
    (if hD : r.val + 1 < m then [.inl (.inr (⟨r.val, by omega⟩, c))] else []) ++
    [.inr (r, c)]

private theorem length_grid3IncList_le (m : ℕ) (v : Grid3Vertex m) :
    (grid3IncList m v).length ≤ 3 := by
  rcases v with ⟨r, c, b⟩
  cases b
  · unfold grid3IncList
    simp only [List.length_append, List.length_singleton]
    split_ifs <;> simp
  · unfold grid3IncList
    simp only [List.length_append, List.length_singleton]
    split_ifs <;> simp

private theorem mem_incidence_grid3Ends_iff_mem_grid3IncList {m : ℕ} {v : Grid3Vertex m}
    {e : Grid3Edge m} :
    e ∈ Multigraph.incidence (grid3Ends m) v ↔ e ∈ grid3IncList m v := by
  rw [mem_incidence_grid3Ends_iff]
  rcases v with ⟨r, c, b⟩
  cases b
  · rcases e with (⟨r', c'⟩ | ⟨r', c'⟩) | ⟨r', c'⟩
    · simp only [grid3Ends, Sym2.mem_iff, Prod.mk.injEq, and_true, grid3IncList, List.mem_append,
        mem_dite_singleton_nil, List.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false,
        eq_comm (a := r')]
      exact fin_adj_and_left_iff
    · simp [grid3Ends, grid3IncList]
    · simp [grid3Ends, grid3IncList, eq_comm]
  · rcases e with (⟨r', c'⟩ | ⟨r', c'⟩) | ⟨r', c'⟩
    · simp [grid3Ends, grid3IncList]
    · simp only [grid3Ends, Sym2.mem_iff, Prod.mk.injEq, and_true, grid3IncList, List.mem_append,
        mem_dite_singleton_nil, List.mem_singleton, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        or_false, eq_comm (a := c')]
      exact fin_adj_and_right_iff
    · simp [grid3Ends, grid3IncList, eq_comm]

private theorem nodup_dite_pair_append_singleton {α : Type*} {p q : Prop}
    [Decidable p] [Decidable q]
    (a : p → α) (b : q → α) (c : α)
    (hab : ∀ (hp : p) (hq : q), a hp ≠ b hq) (hac : ∀ hp : p, a hp ≠ c)
    (hbc : ∀ hq : q, b hq ≠ c) :
    ((if hp : p then [a hp] else []) ++ (if hq : q then [b hq] else []) ++ [c]).Nodup := by
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨by split_ifs <;> simp, by split_ifs <;> simp, fun x hx y hy hEq => ?_⟩,
    by simp, fun x hx y hy hEq => ?_⟩
  · simp only [mem_dite_singleton_nil] at hx hy
    obtain ⟨hp, rfl⟩ := hx
    obtain ⟨hq, rfl⟩ := hy
    exact hab hp hq hEq
  · simp only [List.mem_singleton] at hy
    subst hy
    simp only [List.mem_append, mem_dite_singleton_nil] at hx
    rcases hx with ⟨hp, rfl⟩ | ⟨hq, rfl⟩
    · exact hac hp hEq
    · exact hbc hq hEq

private theorem nodup_grid3IncList (m : ℕ) (v : Grid3Vertex m) : (grid3IncList m v).Nodup := by
  rcases v with ⟨r, c, b⟩
  cases b
  · exact nodup_dite_pair_append_singleton _ _ _ (fun hL _ hEq => by
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at hEq
      have := congrArg Fin.val hEq
      dsimp only at this
      omega)
      (fun _ h => by cases h) (fun _ h => by cases h)
  · exact nodup_dite_pair_append_singleton _ _ _ (fun hU _ hEq => by
      simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, and_true] at hEq
      have := congrArg Fin.val hEq
      dsimp only at this
      omega)
      (fun _ h => by cases h) (fun _ h => by cases h)

/-- Explicit 3-neighbor XOR formula for `parityOn` over the edges incident to `(r, c, b)` in
`grid3Ends m`. -/
theorem parityOn_grid3Ends_eq (m : ℕ) (r c : Fin m) (b : Bool) (f : Grid3Edge m → Bool) :
    parityOn (Multigraph.incidence (grid3Ends m) (r, c, b)) f =
      (match b with
      | false =>
        (if hL : 0 < c.val then f (.inl (.inl (r, ⟨c.val - 1, by omega⟩))) else false) ^^
        (if hR : c.val + 1 < m then f (.inl (.inl (r, ⟨c.val, by omega⟩))) else false) ^^
        f (.inr (r, c))
      | true =>
        (if hU : 0 < r.val then f (.inl (.inr (⟨r.val - 1, by omega⟩, c))) else false) ^^
        (if hD : r.val + 1 < m then f (.inl (.inr (⟨r.val, by omega⟩, c))) else false) ^^
        f (.inr (r, c))) := by
  have hset : Multigraph.incidence (grid3Ends m) (r, c, b) =
      (grid3IncList m (r, c, b)).toFinset := by
    ext e
    rw [mem_incidence_grid3Ends_iff_mem_grid3IncList, List.mem_toFinset]
  rw [hset, parityOn_toFinset_eq_foldr f _ (nodup_grid3IncList m _)]
  cases b <;>
    (dsimp only [grid3IncList]
     rw [foldr_xor_append, foldr_xor_append, foldr_xor_dite_singleton, foldr_xor_dite_singleton]
     simp)

/-- Every vertex of the subdivided `m × m` grid has degree at most `3`. -/
theorem card_incidence_grid3Ends_le (m : ℕ) (v : Grid3Vertex m) :
    #(Multigraph.incidence (grid3Ends m) v) ≤ 3 := by
  have hsub : Multigraph.incidence (grid3Ends m) v ⊆ (grid3IncList m v).toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (mem_incidence_grid3Ends_iff_mem_grid3IncList.mp he)
  exact (Finset.card_le_card hsub).trans
    ((List.toFinset_card_le _).trans (length_grid3IncList_le m v))

/-- The total charge on the degree-3 subdivided `(2n + 1) × (2n + 1)` grid is odd (`true`). -/
theorem parityOn_grid3Charge (n : ℕ) : parityOn Finset.univ (grid3Charge n) = true := by
  refine parityOn_eq_true_of_filter_eq_image (fun u : Fin (2 * n + 1) => (u, u, false))
    (fun _ _ h => (Prod.mk.inj h).1) ?_
  ext ⟨r, c, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, grid3Charge, decide_eq_true_eq,
    Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨r, rfl, rfl, rfl⟩
  · rintro ⟨u, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- The `3-CNF` subdivided grid Tseitin formula `grid3TseitinCNF n` is unsatisfiable for every
`n`. -/
theorem not_satisfiable_grid3TseitinCNF (n : ℕ) : ¬ (grid3TseitinCNF n).Satisfiable :=
  CNF.not_satisfiable_tseitinFormula (parityOn_grid3Charge n)

/-- Every clause of `grid3TseitinCNF n` has width at most `3` (`3-CNF`). -/
theorem width_le_three_grid3TseitinCNF {n : ℕ} {c : Clause (Grid3Edge (2 * n + 1))}
    (hc : c ∈ grid3TseitinCNF n) : c.length ≤ 3 :=
  CNF.length_le_of_mem_tseitinFormula (card_incidence_grid3Ends_le (2 * n + 1)) hc

end Cslib.Logic.PL.Tseitin
