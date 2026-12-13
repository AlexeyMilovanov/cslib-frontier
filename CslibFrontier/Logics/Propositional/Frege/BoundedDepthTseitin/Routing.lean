/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CountingPrinciple
public import CslibFrontier.Logics.Propositional.Frege.BoundedDepthTseitin.Grid

/-!
# Diagonal L-Routing from `Count₂(2n + 1)` to Grid Tseitin Formulas

Defines the diagonal L-routing edge-list assignments `gridEdgeList` (for the 2D grid
`gridEnds (2 * n + 1)`) and `grid3EdgeList` (for the degree-3 subdivided grid
`grid3Ends (2 * n + 1)`), and proves their semantic parity and diagonal-coverage properties
under any matching assignment (`IsMatching`) on `CountEdge (2 * n + 1)`.
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset Cslib.Logic.PL

/-- Matching (`atMostOne`) condition on a truth assignment `σ : CountEdge (2 * n + 1) → Bool`:
at every vertex `u`, at most one incident `CountEdge` is assigned `true`. -/
@[expose] def IsMatching {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool) : Prop :=
  ∀ u : Fin (2 * n + 1), ∀ e₁ e₂ : CountEdge (2 * n + 1),
    (e₁.val.1 = u ∨ e₁.val.2 = u) → (e₂.val.1 = u ∨ e₂.val.2 = u) → e₁ ≠ e₂ →
    ¬ (σ e₁ = true ∧ σ e₂ = true)

/-- Evaluation of a disjunction of edge variables under a truth assignment `σ`. -/
@[expose] def evalList {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    (ls : List (CountEdge (2 * n + 1))) : Bool :=
  ls.any σ

/-- Horizontal edge list `H(r, c)` for `r ≤ c`: all `CountEdge (2 * n + 1)` edges `{r, v}` with
`c < v`, listed in increasing order of `v`. -/
private def hEdges (n : ℕ) (r : Fin (2 * n + 1)) (c : ℕ) : List (CountEdge (2 * n + 1)) :=
  (List.finRange (2 * n + 1)).filterMap fun v =>
    if _ : r.val ≤ c ∧ c < v.val then
      some (countEdgeOfNe r v (Fin.ne_of_lt (by omega)))
    else none

/-- Vertical edge list `V(r, c)` for `r < c`: all `CountEdge (2 * n + 1)` edges `{u, c}` with
`u ≤ r`, listed in decreasing order of `u`. -/
private def vEdges (n : ℕ) (r : ℕ) (c : Fin (2 * n + 1)) : List (CountEdge (2 * n + 1)) :=
  ((List.finRange (2 * n + 1)).reverse).filterMap fun u =>
    if _ : r < c.val ∧ u.val ≤ r then
      some (countEdgeOfNe u c (Fin.ne_of_lt (by omega)))
    else none

/-- Edge-list assignment for every edge of the `(2n + 1) × (2n + 1)` 2D grid. -/
def gridEdgeList (n : ℕ) : GridEdge (2 * n + 1) → List (CountEdge (2 * n + 1))
  | .inl (r, c) => hEdges n r c.val
  | .inr (r, c) => vEdges n r.val c

/-- Edge-list assignment for every edge of the degree-3 subdivided `(2n + 1) × (2n + 1)` grid. -/
def grid3EdgeList (n : ℕ) : Grid3Edge (2 * n + 1) → List (CountEdge (2 * n + 1))
  | .inl e => gridEdgeList n e
  | .inr (r, c) =>
    if hlt : r.val < c.val then [countEdgeOfNe r c (Fin.ne_of_lt hlt)]
    else if _ : r.val = c.val ∧ 0 < r.val then vEdges n (r.val - 1) c
    else []

private theorem length_hEdges_le (n : ℕ) (r : Fin (2 * n + 1)) (c : ℕ) :
    (hEdges n r c).length ≤ 2 * n + 1 := by
  unfold hEdges
  exact (List.length_filterMap_le _ _).trans (by simp)

private theorem length_vEdges_le (n : ℕ) (r : ℕ) (c : Fin (2 * n + 1)) :
    (vEdges n r c).length ≤ 2 * n + 1 := by
  unfold vEdges
  exact (List.length_filterMap_le _ _).trans (by simp)

/-- Every edge of the `(2n + 1) × (2n + 1)` 2D grid is routed to a disjunction of at most
`2 * n + 1` `CountEdge` variables. -/
theorem length_gridEdgeList_le (n : ℕ) (e : GridEdge (2 * n + 1)) :
    (gridEdgeList n e).length ≤ 2 * n + 1 := by
  rcases e with ⟨r, c⟩ | ⟨r, c⟩
  · exact length_hEdges_le n r c.val
  · exact length_vEdges_le n r.val c

/-- Every edge of the degree-3 subdivided `(2n + 1) × (2n + 1)` grid is routed to a disjunction
of at most `2 * n + 1` `CountEdge` variables. -/
theorem length_grid3EdgeList_le (n : ℕ) (e : Grid3Edge (2 * n + 1)) :
    (grid3EdgeList n e).length ≤ 2 * n + 1 := by
  rcases e with e | ⟨r, c⟩
  · exact length_gridEdgeList_le n e
  · dsimp only [grid3EdgeList]
    split_ifs
    · simp
    · exact length_vEdges_le n (r.val - 1) c
    · simp

private theorem mem_hEdges_iff {n : ℕ} {r : Fin (2 * n + 1)} {c : ℕ}
    {e : CountEdge (2 * n + 1)} :
    e ∈ hEdges n r c ↔
      ∃ (v : Fin (2 * n + 1)) (h : r.val ≤ c ∧ c < v.val),
        e = countEdgeOfNe r v (Fin.ne_of_lt (by omega)) := by
  unfold hEdges
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, hv⟩
    split_ifs at hv with h
    injection hv with he
    exact ⟨v, h, he.symm⟩
  · rintro ⟨v, h, heq⟩
    rw [heq]
    exact ⟨v, by simp [h]⟩

private theorem mem_vEdges_iff {n : ℕ} {r : ℕ} {c : Fin (2 * n + 1)}
    {e : CountEdge (2 * n + 1)} :
    e ∈ vEdges n r c ↔
      ∃ (u : Fin (2 * n + 1)) (h : r < c.val ∧ u.val ≤ r),
        e = countEdgeOfNe u c (Fin.ne_of_lt (by omega)) := by
  unfold vEdges
  simp only [List.mem_filterMap, List.mem_reverse, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, hu⟩
    split_ifs at hu with h
    injection hu with he
    exact ⟨u, h, he.symm⟩
  · rintro ⟨u, h, heq⟩
    rw [heq]
    exact ⟨u, by simp [h]⟩

private theorem hEdges_of_gt {n : ℕ} {r : Fin (2 * n + 1)} {c : ℕ} (h : c < r.val) :
    hEdges n r c = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro e he
  obtain ⟨_, ⟨h1, _⟩, _⟩ := mem_hEdges_iff.mp he
  omega

private theorem hEdges_of_ge {n : ℕ} {r : Fin (2 * n + 1)} {c : ℕ} (h : 2 * n ≤ c) :
    hEdges n r c = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro e he
  obtain ⟨v, ⟨_, h2⟩, _⟩ := mem_hEdges_iff.mp he
  omega

private theorem vEdges_of_ge {n : ℕ} {r : ℕ} {c : Fin (2 * n + 1)} (h : c.val ≤ r) :
    vEdges n r c = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro e he
  obtain ⟨_, ⟨h1, _⟩, _⟩ := mem_vEdges_iff.mp he
  omega

private theorem mem_take_finRange_lt {m : ℕ} {c v : Fin m}
    (hv : v ∈ (List.finRange m).take c.val) : v.val < c.val := by
  rw [List.mem_iff_getElem] at hv
  obtain ⟨j, hj, rfl⟩ := hv
  rw [List.length_take, List.length_finRange] at hj
  rw [List.getElem_take, List.getElem_finRange]
  simp only [Fin.val_cast]
  omega

private theorem mem_drop_finRange_gt {m : ℕ} {c v : Fin m}
    (hv : v ∈ (List.finRange m).drop (c.val + 1)) : c.val < v.val := by
  rw [List.mem_iff_getElem] at hv
  obtain ⟨j, hj, rfl⟩ := hv
  rw [List.getElem_drop, List.getElem_finRange]
  simp only [Fin.val_cast]
  omega

private theorem finRange_split {m : ℕ} (c : Fin m) :
    List.finRange m =
      ((List.finRange m).take c.val) ++ [c] ++ ((List.finRange m).drop (c.val + 1)) := by
  have h1 := (List.take_append_drop c.val (List.finRange m)).symm
  have hlt : c.val < (List.finRange m).length := by simp
  have h2 : (List.finRange m).drop c.val = c :: (List.finRange m).drop (c.val + 1) := by
    rw [List.drop_eq_getElem_cons hlt, List.getElem_finRange]
    congr 1
  calc List.finRange m
      = (List.finRange m).take c.val ++ (List.finRange m).drop c.val := h1
    _ = (List.finRange m).take c.val ++ (c :: (List.finRange m).drop (c.val + 1)) := by rw [h2]
    _ = ((List.finRange m).take c.val) ++ [c] ++ ((List.finRange m).drop (c.val + 1)) := by simp

private theorem filterMap_finRange_split {α : Type*} {m : ℕ} (f : Fin m → Option α) (c : Fin m)
    (hlo : ∀ v : Fin m, v.val < c.val → f v = none) :
    (List.finRange m).filterMap f =
      (match f c with | some a => [a] | none => []) ++
        (List.finRange m).filterMap (fun v => if c.val < v.val then f v else none) := by
  have hsplit := finRange_split c
  have htake_none : ((List.finRange m).take c.val).filterMap f = [] :=
    List.filterMap_eq_nil_iff.mpr fun v hv => hlo v (mem_take_finRange_lt hv)
  have htake_none2 : ((List.finRange m).take c.val).filterMap
      (fun v => if c.val < v.val then f v else none) = [] :=
    List.filterMap_eq_nil_iff.mpr fun v hv => by
      have hjc := mem_take_finRange_lt hv
      simp [show ¬ c.val < v.val by omega]
  have hdrop_eq : ((List.finRange m).drop (c.val + 1)).filterMap f =
      ((List.finRange m).drop (c.val + 1)).filterMap (fun v =>
          if c.val < v.val then f v else none) :=
    List.filterMap_congr rfl fun v hv => by
      have hcv := mem_drop_finRange_gt hv
      simp [hcv]
  conv_lhs => rw [hsplit]
  conv_rhs => rw [hsplit]
  simp only [List.filterMap_append, htake_none, htake_none2, List.nil_append, List.filterMap_cons,
    List.filterMap_nil, lt_irrefl, ↓reduceIte, hdrop_eq]
  cases f c <;> simp

/-- Key step identity for horizontal L-routing lists: for `r < c`,
`hEdges n r (c - 1) = countEdgeOfNe r c _ :: hEdges n r c`. -/
private theorem hEdges_step {n : ℕ} {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    hEdges n r (c.val - 1) =
      countEdgeOfNe r c (Fin.ne_of_lt hrc) :: hEdges n r c.val := by
  unfold hEdges
  rw [filterMap_finRange_split _ c (fun v hv => by simp [show ¬ c.val - 1 < v.val by omega])]
  have hc : r.val ≤ c.val - 1 ∧ c.val - 1 < c.val := by omega
  simp only [hc, ↓reduceDIte, List.singleton_append, List.cons.injEq, true_and]
  refine List.filterMap_congr rfl fun v _ => ?_
  by_cases h1 : c.val < v.val
  · have h2 : r.val ≤ c.val - 1 ∧ c.val - 1 < v.val := by omega
    have h3 : r.val ≤ c.val ∧ c.val < v.val := by omega
    simp [h1, h2, h3]
  · simp only [h1, ↓reduceIte, and_false, ↓reduceDIte]

private theorem filterMap_reverse_finRange_split {α : Type*} {m : ℕ} (f : Fin m → Option α)
    (r : Fin m) (hhi : ∀ u : Fin m, r.val < u.val → f u = none) :
    (List.finRange m).reverse.filterMap f =
      (match f r with | some a => [a] | none => []) ++
        (List.finRange m).reverse.filterMap (fun u => if u.val < r.val then f u else none) := by
  rw [List.filterMap_reverse, List.filterMap_reverse]
  have hsplit := finRange_split r
  have hdrop1 : ((List.finRange m).drop (r.val + 1)).filterMap f = [] :=
    List.filterMap_eq_nil_iff.mpr fun u hu => hhi u (mem_drop_finRange_gt hu)
  have hdrop2 : ((List.finRange m).drop (r.val + 1)).filterMap
      (fun u => if u.val < r.val then f u else none) = [] :=
    List.filterMap_eq_nil_iff.mpr fun u hu => by
      have hru := mem_drop_finRange_gt hu
      simp [show ¬ u.val < r.val by omega]
  have htake_eq : ((List.finRange m).take r.val).filterMap f =
      ((List.finRange m).take r.val).filterMap (fun u => if u.val < r.val then f u else none) :=
    List.filterMap_congr rfl fun u hu => by
      have hur := mem_take_finRange_lt hu
      simp [hur]
  conv_lhs => rw [hsplit]
  conv_rhs => rw [hsplit]
  simp only [List.filterMap_append, hdrop1, hdrop2, List.append_nil, List.filterMap_cons,
    List.filterMap_nil, lt_irrefl, ↓reduceIte, htake_eq, List.reverse_append]
  cases f r <;> simp

/-- Key step identity for vertical L-routing lists: for `r < c`,
`vEdges n r c = countEdgeOfNe r c _ :: (if 0 < r then vEdges n (r - 1) c else [])`. -/
private theorem vEdges_step {n : ℕ} {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    vEdges n r.val c =
      countEdgeOfNe r c (Fin.ne_of_lt hrc) ::
        if 0 < r.val then vEdges n (r.val - 1) c else [] := by
  unfold vEdges
  rw [filterMap_reverse_finRange_split _ r (fun u hu => by simp [show ¬ u.val ≤ r.val by omega])]
  have hr : r.val < c.val ∧ r.val ≤ r.val := ⟨hrc, le_rfl⟩
  simp only [hr, ↓reduceDIte, List.singleton_append, List.cons.injEq, true_and]
  split_ifs with h0
  · refine List.filterMap_congr rfl fun u _ => ?_
    by_cases h1 : u.val < r.val
    · have h2 : r.val < c.val ∧ u.val ≤ r.val := ⟨hrc, h1.le⟩
      have h3 : r.val - 1 < c.val ∧ u.val ≤ r.val - 1 := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (r.val - 1 < c.val ∧ u.val ≤ r.val - 1) := by omega
      simp [h1, h3]
  · rw [List.filterMap_eq_nil_iff]
    intro u _
    have : ¬ u.val < r.val := by omega
    simp [this]

private theorem mem_hEdges_or_vEdges_diag {n : ℕ} (u v : Fin (2 * n + 1)) (huv : u ≠ v) :
    countEdgeOfNe u v huv ∈
      hEdges n u u.val ++ (if 0 < u.val then vEdges n (u.val - 1) u else []) := by
  rw [List.mem_append]
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · refine Or.inl (mem_hEdges_iff.mpr ⟨v, ⟨le_rfl, hlt⟩, rfl⟩)
  · have h0 : 0 < u.val := by omega
    simp only [h0, ↓reduceIte]
    refine Or.inr (mem_vEdges_iff.mpr ⟨v, ⟨by omega, by omega⟩, countEdgeOfNe_comm huv⟩)

private theorem hEdges_incident {n : ℕ} {r : Fin (2 * n + 1)} {c : ℕ}
    {e : CountEdge (2 * n + 1)} (he : e ∈ hEdges n r c) :
    e.val.1 = r ∨ e.val.2 = r := by
  obtain ⟨v, _, heq⟩ := mem_hEdges_iff.mp he
  rw [heq]
  unfold countEdgeOfNe
  split_ifs <;> simp

private theorem vEdges_incident {n : ℕ} {r : ℕ} {c : Fin (2 * n + 1)}
    {e : CountEdge (2 * n + 1)} (he : e ∈ vEdges n r c) :
    e.val.1 = c ∨ e.val.2 = c := by
  obtain ⟨u, _, heq⟩ := mem_vEdges_iff.mp he
  rw [heq]
  unfold countEdgeOfNe
  split_ifs <;> simp

private theorem hEdges_disjoint_vEdges_diag {n : ℕ} (u : Fin (2 * n + 1))
    {e₁ e₂ : CountEdge (2 * n + 1)}
    (h1 : e₁ ∈ hEdges n u u.val) (h2 : e₂ ∈ (if 0 < u.val then vEdges n (u.val - 1) u else [])) :
    e₁ ≠ e₂ := by
  obtain ⟨v, ⟨_, hv⟩, heq1⟩ := mem_hEdges_iff.mp h1
  split_ifs at h2 with h0
  · obtain ⟨w, ⟨_, hw⟩, heq2⟩ := mem_vEdges_iff.mp h2
    intro hEq
    rw [heq1, heq2] at hEq
    have hpair := (countEdgeOfNe_eq_iff _ _).mp hEq
    rcases hpair with ⟨rfl, rfl⟩ | ⟨h1', h2'⟩ <;> omega
  · cases h2

private theorem not_mem_hEdges_self {n : ℕ} {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    countEdgeOfNe r c (Fin.ne_of_lt hrc) ∉ hEdges n r c.val := by
  intro hm
  obtain ⟨v, ⟨_, hv⟩, hEq⟩ := mem_hEdges_iff.mp hm
  have hpair := (countEdgeOfNe_eq_iff _ _).mp hEq
  rcases hpair with ⟨_, rfl⟩ | ⟨h1', h2'⟩ <;> omega

private theorem not_mem_vEdges_self {n : ℕ} {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    countEdgeOfNe r c (Fin.ne_of_lt hrc) ∉
      (if 0 < r.val then vEdges n (r.val - 1) c else []) := by
  split_ifs with h0
  · intro hm
    obtain ⟨u, ⟨_, hu⟩, hEq⟩ := mem_vEdges_iff.mp hm
    have hpair := (countEdgeOfNe_eq_iff _ _).mp hEq
    rcases hpair with ⟨rfl, _⟩ | ⟨h1', h2'⟩ <;> omega
  · simp

private theorem evalList_nil {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool) :
    evalList σ [] = false := rfl

private theorem evalList_cons {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    (a : CountEdge (2 * n + 1)) (ls : List (CountEdge (2 * n + 1))) :
    evalList σ (a :: ls) = (σ a || evalList σ ls) := rfl

private theorem evalList_ite_nil {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    (p : Prop) [Decidable p] (ls : List (CountEdge (2 * n + 1))) :
    (if p then evalList σ ls else false) = evalList σ (if p then ls else []) := by
  split_ifs <;> rfl

private theorem ite_evalList_hEdges {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    (r c : Fin (2 * n + 1)) :
    (if c.val + 1 < 2 * n + 1 then evalList σ (hEdges n r c.val) else false) =
      evalList σ (hEdges n r c.val) := by
  split_ifs with hR
  · rfl
  · rw [hEdges_of_ge (by omega), evalList_nil]

private theorem ite_evalList_vEdges {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    (r c : Fin (2 * n + 1)) :
    (if r.val + 1 < 2 * n + 1 then evalList σ (vEdges n r.val c) else false) =
      evalList σ (vEdges n r.val c) := by
  split_ifs with hD
  · rfl
  · rw [vEdges_of_ge (by omega), evalList_nil]

private theorem countEdgeOfNe_incident_left {m : ℕ} {u v : Fin m} (h : u ≠ v) :
    (countEdgeOfNe u v h).val.1 = u ∨ (countEdgeOfNe u v h).val.2 = u := by
  unfold countEdgeOfNe
  split_ifs <;> simp

private theorem countEdgeOfNe_incident_right {m : ℕ} {u v : Fin m} (h : u ≠ v) :
    (countEdgeOfNe u v h).val.1 = v ∨ (countEdgeOfNe u v h).val.2 = v := by
  unfold countEdgeOfNe
  split_ifs <;> simp

private theorem not_both_edge_evalList {n : ℕ} {σ : CountEdge (2 * n + 1) → Bool}
    (hatMost : IsMatching σ)
    {u : Fin (2 * n + 1)} {x : CountEdge (2 * n + 1)} (hx : x.val.1 = u ∨ x.val.2 = u)
    {ls : List (CountEdge (2 * n + 1))} (hls : ∀ e ∈ ls, e.val.1 = u ∨ e.val.2 = u)
    (hnot : x ∉ ls) :
    ¬ (σ x = true ∧ evalList σ ls = true) := by
  rintro ⟨hsx, hls'⟩
  obtain ⟨e, he, hse⟩ := List.any_eq_true.mp hls'
  exact hatMost u x e hx (hls e he) (fun hEq => hnot (hEq ▸ he)) ⟨hsx, hse⟩

private theorem not_both_countEdge_hEdges {n : ℕ} {σ : CountEdge (2 * n + 1) → Bool}
    (hatMost : IsMatching σ) {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    ¬ (σ (countEdgeOfNe r c (Fin.ne_of_lt hrc)) = true ∧ evalList σ (hEdges n r c.val) = true) :=
  not_both_edge_evalList hatMost (countEdgeOfNe_incident_left _)
    (fun _ he => hEdges_incident he) (not_mem_hEdges_self hrc)

private theorem not_both_countEdge_vEdges {n : ℕ} {σ : CountEdge (2 * n + 1) → Bool}
    (hatMost : IsMatching σ) {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    ¬ (σ (countEdgeOfNe r c (Fin.ne_of_lt hrc)) = true ∧
      evalList σ (if 0 < r.val then vEdges n (r.val - 1) c else []) = true) :=
  not_both_edge_evalList hatMost (countEdgeOfNe_incident_right _)
    (fun _ he => by
      split_ifs at he
      · exact vEdges_incident he
      · cases he)
    (not_mem_vEdges_self hrc)

/-- Recover a canonical `countEdgeOfNe u v huv` representation from any `CountEdge` incident to
`u`. -/
theorem exists_countEdgeOfNe_of_incident {n : ℕ} {u : Fin (2 * n + 1)}
    (e : CountEdge (2 * n + 1)) (he : e.val.1 = u ∨ e.val.2 = u) :
    ∃ (v : Fin (2 * n + 1)) (huv : u ≠ v), countEdgeOfNe u v huv = e := by
  rcases he with h1 | h2
  · exact ⟨e.val.2, h1 ▸ e.property.ne,
      (countEdgeOfNe_eq_edge_iff _ e).mpr (Or.inl ⟨h1.symm, rfl⟩)⟩
  · exact ⟨e.val.1, h2 ▸ e.property.ne.symm,
      (countEdgeOfNe_eq_edge_iff _ e).mpr (Or.inr ⟨h2.symm, rfl⟩)⟩

private theorem diag_xor_evalList_eq_true {n : ℕ} {σ : CountEdge (2 * n + 1) → Bool}
    (hatMost : IsMatching σ) (r : Fin (2 * n + 1))
    (hex : ∃ e, (e.val.1 = r ∨ e.val.2 = r) ∧ σ e = true) :
    (evalList σ (hEdges n r r.val) ^^
      evalList σ (if 0 < r.val then vEdges n (r.val - 1) r else [])) = true := by
  obtain ⟨e₀, he₀_inc, he₀_true⟩ := hex
  have hor : evalList σ (hEdges n r r.val) = true ∨
      evalList σ (if 0 < r.val then vEdges n (r.val - 1) r else []) = true := by
    obtain ⟨v, hne, rfl⟩ := exists_countEdgeOfNe_of_incident e₀ he₀_inc
    rcases List.mem_append.mp (mem_hEdges_or_vEdges_diag r v hne) with hm | hm
    · exact Or.inl (List.any_eq_true.mpr ⟨_, hm, he₀_true⟩)
    · exact Or.inr (List.any_eq_true.mpr ⟨_, hm, he₀_true⟩)
  have hnotBoth : ¬ (evalList σ (hEdges n r r.val) = true ∧
      evalList σ (if 0 < r.val then vEdges n (r.val - 1) r else []) = true) := by
    rintro ⟨h1, h2⟩
    obtain ⟨e₁, he₁, hs₁⟩ := List.any_eq_true.mp h1
    obtain ⟨e₂, he₂, hs₂⟩ := List.any_eq_true.mp h2
    have hne := hEdges_disjoint_vEdges_diag r he₁ he₂
    have hinc2 : e₂.val.1 = r ∨ e₂.val.2 = r := by
      split_ifs at he₂ with h0
      · exact vEdges_incident he₂
      · cases he₂
    exact hatMost r e₁ e₂ (hEdges_incident he₁) hinc2 hne ⟨hs₁, hs₂⟩
  cases h1 : evalList σ (hEdges n r r.val) <;>
    cases h2 : evalList σ (if 0 < r.val then vEdges n (r.val - 1) r else []) <;>
    (rw [h1, h2] at hor hnotBoth
     simp at hor hnotBoth ⊢)

private theorem evalList_hEdges_pred_eq_false {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    {r c : Fin (2 * n + 1)} (h : c.val ≤ r.val) :
    evalList σ (if 0 < c.val then hEdges n r (c.val - 1) else []) = false := by
  split_ifs with h0
  · rw [hEdges_of_gt (by omega), evalList_nil]
  · rfl

private theorem evalList_vEdges_pred_eq_false {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    {r c : Fin (2 * n + 1)} (h : c.val < r.val) :
    evalList σ (if 0 < r.val then vEdges n (r.val - 1) c else []) = false := by
  split_ifs with h0
  · rw [vEdges_of_ge (by omega), evalList_nil]
  · rfl

/-- Under any matching assignment `σ`, the parity of `evalList σ` across all edges incident to any
vertex of the 2D grid equals `gridCharge n v`, given a `σ`-true edge at diagonal vertices. -/
private theorem parityOn_gridEnds_evalList {n : ℕ} {σ : CountEdge (2 * n + 1) → Bool}
    (hatMost : IsMatching σ) (v : GridVertex (2 * n + 1))
    (hdiag : v.1 = v.2 → ∃ e, (e.val.1 = v.1 ∨ e.val.2 = v.1) ∧ σ e = true) :
    parityOn (Multigraph.incidence (gridEnds (2 * n + 1)) v)
      (fun e => evalList σ (gridEdgeList n e)) = gridCharge n v := by
  rcases v with ⟨r, c⟩
  rw [parityOn_gridEnds_eq]
  simp only [gridEdgeList, dite_eq_ite, ite_evalList_hEdges, ite_evalList_vEdges]
  simp only [evalList_ite_nil]
  rcases lt_trichotomy r.val c.val with hrc | hrc | hrc
  · have hc0 : 0 < c.val := by omega
    have hne : r ≠ c := Fin.ne_of_lt hrc
    simp only [hc0, ↓reduceIte, hEdges_step hrc, vEdges_step hrc, evalList_cons, gridCharge,
      hne, decide_false]
    have hnotA := not_both_countEdge_hEdges hatMost hrc
    have hnotB := not_both_countEdge_vEdges hatMost hrc
    cases hx : σ (countEdgeOfNe r c hne) <;> cases hA : evalList σ (hEdges n r c.val) <;>
      cases hB : evalList σ (if 0 < r.val then vEdges n (r.val - 1) c else []) <;>
      (rw [hA] at hnotA
       rw [hB] at hnotB
       simp [hx] at hnotA hnotB ⊢)
  · obtain rfl : r = c := Fin.ext hrc
    rw [evalList_hEdges_pred_eq_false σ le_rfl, vEdges_of_ge le_rfl, evalList_nil]
    simp only [Bool.false_xor, Bool.xor_false, gridCharge, decide_true]
    exact diag_xor_evalList_eq_true hatMost r (hdiag rfl)
  · have hne : r ≠ c := Fin.ne_of_gt hrc
    rw [evalList_hEdges_pred_eq_false σ hrc.le, evalList_vEdges_pred_eq_false σ hrc,
      hEdges_of_gt hrc, vEdges_of_ge hrc.le, evalList_nil]
    simp [gridCharge, hne]

/-- Same parity identity on the degree-3 subdivided `(2n + 1) × (2n + 1)` grid. -/
private theorem parityOn_grid3Ends_evalList {n : ℕ} {σ : CountEdge (2 * n + 1) → Bool}
    (hatMost : IsMatching σ) (v : Grid3Vertex (2 * n + 1))
    (hdiag : v.1 = v.2.1 ∧ v.2.2 = false →
      ∃ e, (e.val.1 = v.1 ∨ e.val.2 = v.1) ∧ σ e = true) :
    parityOn (Multigraph.incidence (grid3Ends (2 * n + 1)) v)
      (fun e => evalList σ (grid3EdgeList n e)) = grid3Charge n v := by
  rcases v with ⟨r, c, b⟩
  rw [parityOn_grid3Ends_eq]
  cases b
  · simp only [grid3EdgeList, gridEdgeList, dite_eq_ite, ite_evalList_hEdges]
    simp only [evalList_ite_nil]
    rcases lt_trichotomy r.val c.val with hrc | hrc | hrc
    · have hc0 : 0 < c.val := by omega
      have hne : r ≠ c := Fin.ne_of_lt hrc
      simp only [hc0, ↓reduceIte, hEdges_step hrc, hrc, ↓reduceDIte, evalList_cons, evalList_nil,
        Bool.or_false, grid3Charge, hne, false_and, decide_false]
      have hnotA := not_both_countEdge_hEdges hatMost hrc
      cases hx : σ (countEdgeOfNe r c hne) <;> cases hA : evalList σ (hEdges n r c.val) <;>
        simp [hx, hA] at hnotA ⊢
    · obtain rfl : r = c := Fin.ext hrc
      rw [evalList_hEdges_pred_eq_false σ le_rfl]
      simp only [Bool.false_xor, grid3Charge, and_self, decide_true, lt_irrefl, ↓reduceDIte,
        true_and]
      exact diag_xor_evalList_eq_true hatMost r (hdiag ⟨rfl, rfl⟩)
    · have hne : r ≠ c := Fin.ne_of_gt hrc
      rw [evalList_hEdges_pred_eq_false σ hrc.le, hEdges_of_gt hrc, evalList_nil]
      simp [grid3Charge, hne, show ¬ r.val < c.val by omega, show r.val ≠ c.val by omega,
        evalList_nil]
  · dsimp only
    rw [show grid3Charge n (r, c, true) = false by simp [grid3Charge]]
    simp only [grid3EdgeList, gridEdgeList, dite_eq_ite, ite_evalList_vEdges]
    simp only [evalList_ite_nil]
    rcases lt_trichotomy r.val c.val with hrc | hrc | hrc
    · have hne : r ≠ c := Fin.ne_of_lt hrc
      simp only [vEdges_step hrc, hrc, ↓reduceDIte, evalList_cons, evalList_nil, Bool.or_false]
      have hnotB := not_both_countEdge_vEdges hatMost hrc
      cases hx : σ (countEdgeOfNe r c hne) <;>
        cases hB : evalList σ (if 0 < r.val then vEdges n (r.val - 1) c else []) <;>
        (rw [hB] at hnotB
         simp [hx] at hnotB ⊢)
    · obtain rfl : r = c := Fin.ext hrc
      rw [vEdges_of_ge le_rfl, evalList_nil, Bool.xor_false]
      simp only [lt_irrefl, ↓reduceDIte, true_and, Bool.xor_self]
    · rw [evalList_vEdges_pred_eq_false σ hrc, vEdges_of_ge hrc.le, evalList_nil]
      simp [show ¬ r.val < c.val by omega, show r.val ≠ c.val by omega, evalList_nil]

/-- Diagonal-coverage and matching-parity property of `gridEdgeList n` on `gridEnds (2 * n + 1)`. -/
theorem grid_routing_hpar (n : ℕ) (σ : CountEdge (2 * n + 1) → Bool)
    (hatMost : IsMatching σ) (v : GridVertex (2 * n + 1)) :
    (gridCharge n v = true → ∃ u : Fin (2 * n + 1),
      ∀ (w : Fin (2 * n + 1)) (h : u ≠ w),
        ∃ e ∈ Multigraph.incidence (gridEnds (2 * n + 1)) v,
          countEdgeOfNe u w h ∈ gridEdgeList n e) ∧
    ((gridCharge n v = true →
        ∃ e ∈ Multigraph.incidence (gridEnds (2 * n + 1)) v, evalList σ (gridEdgeList n e) = true) →
      parityOn (Multigraph.incidence (gridEnds (2 * n + 1)) v)
        (fun e => evalList σ (gridEdgeList n e)) = gridCharge n v) := by
  refine ⟨fun hχ => ?_, fun hex => ?_⟩
  · rcases v with ⟨r, c⟩
    simp only [gridCharge, decide_eq_true_eq] at hχ
    subst hχ
    refine ⟨r, fun w hrw => ?_⟩
    rcases List.mem_append.mp (mem_hEdges_or_vEdges_diag r w hrw) with hH | hV
    · have hrlt : r.val + 1 < 2 * n + 1 := by
        obtain ⟨v', ⟨_, hv'⟩, _⟩ := mem_hEdges_iff.mp hH
        omega
      refine ⟨.inl (r, ⟨r.val, by omega⟩), ?_, ?_⟩
      · rw [mem_incidence_gridEnds_iff]
        simp [gridEnds]
      · simpa only [gridEdgeList] using hH
    · split_ifs at hV with hr0
      · refine ⟨.inr (⟨r.val - 1, by omega⟩, r), ?_, ?_⟩
        · rw [mem_incidence_gridEnds_iff]
          have hpred : (⟨(⟨r.val - 1, by omega⟩ : Fin (2 * n)).val + 1, by omega⟩ :
              Fin (2 * n + 1)) = r := Fin.ext (by
            dsimp only
            omega)
          simp [gridEnds, hpred]
        · simpa only [gridEdgeList] using hV
      · cases hV
  · refine parityOn_gridEnds_evalList hatMost v fun hrc => ?_
    have hχ : gridCharge n v = true := by simp [gridCharge, hrc]
    obtain ⟨e, he_inc, he_ev⟩ := hex hχ
    obtain ⟨x, hx_mem, hx_true⟩ := List.any_eq_true.mp he_ev
    rw [mem_incidence_gridEnds_iff] at he_inc
    rcases v with ⟨r, c⟩
    dsimp only at hrc
    subst hrc
    rcases e with ⟨r', c'⟩ | ⟨r', c'⟩
    · simp only [gridEnds, Sym2.mem_iff, Prod.mk.injEq] at he_inc
      rcases he_inc with ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩
      · simp only [gridEdgeList] at hx_mem
        exact ⟨x, hEdges_incident hx_mem, hx_true⟩
      · simp only [Fin.ext_iff] at hc'
        simp only [gridEdgeList, hEdges_of_gt (by omega : c'.val < r.val)] at hx_mem
        cases hx_mem
    · simp only [gridEnds, Sym2.mem_iff, Prod.mk.injEq] at he_inc
      rcases he_inc with ⟨hr', rfl⟩ | ⟨hr', rfl⟩
      · simp only [Fin.ext_iff] at hr'
        simp only [gridEdgeList, vEdges_of_ge (by omega : r.val ≤ r'.val)] at hx_mem
        cases hx_mem
      · simp only [gridEdgeList] at hx_mem
        exact ⟨x, vEdges_incident hx_mem, hx_true⟩

/-- Diagonal-coverage and matching-parity property of `grid3EdgeList n` on
`grid3Ends (2 * n + 1)`. -/
theorem grid3_routing_hpar (n : ℕ) (σ : CountEdge (2 * n + 1) → Bool)
    (hatMost : IsMatching σ) (v : Grid3Vertex (2 * n + 1)) :
    (grid3Charge n v = true → ∃ u : Fin (2 * n + 1),
      ∀ (w : Fin (2 * n + 1)) (h : u ≠ w),
        ∃ e ∈ Multigraph.incidence (grid3Ends (2 * n + 1)) v,
          countEdgeOfNe u w h ∈ grid3EdgeList n e) ∧
    ((grid3Charge n v = true →
        ∃ e ∈ Multigraph.incidence (grid3Ends (2 * n + 1)) v,
          evalList σ (grid3EdgeList n e) = true) →
      parityOn (Multigraph.incidence (grid3Ends (2 * n + 1)) v)
        (fun e => evalList σ (grid3EdgeList n e)) = grid3Charge n v) := by
  refine ⟨fun hχ => ?_, fun hex => ?_⟩
  · rcases v with ⟨r, c, b⟩
    simp only [grid3Charge, decide_eq_true_eq] at hχ
    obtain ⟨rfl, rfl⟩ := hχ
    refine ⟨r, fun w hrw => ?_⟩
    rcases List.mem_append.mp (mem_hEdges_or_vEdges_diag r w hrw) with hH | hV
    · have hrlt : r.val + 1 < 2 * n + 1 := by
        obtain ⟨v', ⟨_, hv'⟩, _⟩ := mem_hEdges_iff.mp hH
        omega
      refine ⟨.inl (.inl (r, ⟨r.val, by omega⟩)), ?_, ?_⟩
      · rw [mem_incidence_grid3Ends_iff]
        simp [grid3Ends]
      · simpa only [grid3EdgeList, gridEdgeList] using hH
    · split_ifs at hV with hr0
      · refine ⟨.inr (r, r), ?_, ?_⟩
        · rw [mem_incidence_grid3Ends_iff]
          simp [grid3Ends]
        · simpa only [grid3EdgeList, lt_irrefl, ↓reduceDIte, true_and, hr0] using hV
      · cases hV
  · refine parityOn_grid3Ends_evalList hatMost v fun hrc => ?_
    rcases v with ⟨r, c, b⟩
    dsimp only at hrc
    obtain ⟨rfl, rfl⟩ := hrc
    have hχ : grid3Charge n (r, r, false) = true := by simp [grid3Charge]
    obtain ⟨e, he_inc, he_ev⟩ := hex hχ
    obtain ⟨x, hx_mem, hx_true⟩ := List.any_eq_true.mp he_ev
    rw [mem_incidence_grid3Ends_iff] at he_inc
    rcases e with (⟨r', c'⟩ | ⟨r', c'⟩) | ⟨r', c'⟩
    · simp only [grid3Ends, Sym2.mem_iff, Prod.mk.injEq, and_true] at he_inc
      rcases he_inc with ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩
      · simp only [grid3EdgeList, gridEdgeList] at hx_mem
        exact ⟨x, hEdges_incident hx_mem, hx_true⟩
      · simp only [Fin.ext_iff] at hc'
        simp only [grid3EdgeList, gridEdgeList, hEdges_of_gt (by omega : c'.val < r.val)] at hx_mem
        cases hx_mem
    · simp [grid3Ends] at he_inc
    · simp only [grid3Ends, Sym2.mem_iff, Prod.mk.injEq, and_true, Bool.false_eq_true, and_false,
        or_false] at he_inc
      obtain ⟨rfl, rfl⟩ := he_inc
      simp only [grid3EdgeList, lt_irrefl, ↓reduceDIte, true_and] at hx_mem
      split_ifs at hx_mem with hr0
      · exact ⟨x, vEdges_incident hx_mem, hx_true⟩
      · cases hx_mem

end Cslib.Logic.PL.Tseitin
