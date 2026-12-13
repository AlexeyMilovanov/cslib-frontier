/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# 3-Regular Exact Cover by 3-Sets (`3XC-3`): Variable Gadgets

Uniform cyclic variable gadgets for any occurrence list `O`: true/false branch covers
(`gadgetTrue`, `gadgetFalse`), the combined `7 * O.length`-triple gadget (`varGadget`),
polynomial-time computability (`computableInPolyTime_varGadget`), exact `3`-regularity on internal
elements (`countP_varGadget_internal`), and the forcing lemma (`varGadget_forcing`).

For `d = O.length` and `n = 2 * d`, the internal universe `[base, base + 6 * d)` splits into `n`
cycle pairs `(a_m, b_m) = (base + 2 * m, base + 2 * m + 1)` and `n` tail elements
`t_m = base + 2 * n + m` (`m < n`):

- `T_r = [3 * O[r / 3] + r % 3, base + 2 * r, base + 2 * r + 1]` (`r < 3 * d`, `gadgetTrue`),
- `F_m = [a_m, b_{(m - 1) mod n}, t_m]` (`m < n`, `gadgetFalse`),
- `G_m = [a_m, b_{(m + 1) mod n}, t_{(m + 1) mod n}]` (`m < n`, private `gadgetAux`).

Each internal element appears in one `T`-, one `F`-, and one `G`-triple; any exact cover of the
internal elements drawn from `varGadget base O` selects either all `T`-triples or none of them.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

namespace ThreeExactCoverRegular

private def cycPrev (n m : ℕ) : ℕ :=
  if m == 0 then n - 1 else m - 1

private def cycNext (n m : ℕ) : ℕ :=
  if m + 1 == n then 0 else m + 1

private def gadgetT (base : ℕ) (O : List ℕ) (r : ℕ) : List ℕ :=
  [3 * O.getD (r / 3) 0 + r % 3, base + 2 * r, base + 2 * r + 1]

private def cyclicTriple (f g : ℕ → ℕ → ℕ) (base n m : ℕ) : List ℕ :=
  [base + 2 * m, base + 2 * f n m + 1, base + 2 * n + g n m]

private abbrev gadgetF := cyclicTriple cycPrev (fun _ m ↦ m)
private abbrev gadgetG := cyclicTriple cycNext cycNext

/-- True-branch exact cover of a variable gadget (`3 * O.length` `T`-sets). -/
def gadgetTrue (base : ℕ) (O : List ℕ) : List (List ℕ) :=
  O.zipIdx.flatMap fun p ↦
    [[3 * p.1, base + 6 * p.2, base + 6 * p.2 + 1],
     [3 * p.1 + 1, base + 6 * p.2 + 2, base + 6 * p.2 + 3],
     [3 * p.1 + 2, base + 6 * p.2 + 4, base + 6 * p.2 + 5]]

/-- False-branch exact cover of a variable gadget (`2 * O.length` `F`-sets). -/
def gadgetFalse (base : ℕ) (O : List ℕ) : List (List ℕ) :=
  (List.range (2 * O.length)).map (gadgetF base (2 * O.length))

private def gadgetAux (base : ℕ) (O : List ℕ) : List (List ℕ) :=
  (List.range (2 * O.length)).map (gadgetG base (2 * O.length))

/-- Uniform variable gadget for occurrence list `O`: `3 * O.length` `T`-sets, `2 * O.length`
`F`-sets, and `2 * O.length` auxiliary `G`-sets. -/
def varGadget (base : ℕ) (O : List ℕ) : List (List ℕ) :=
  gadgetTrue base O ++ gadgetFalse base O ++ gadgetAux base O

/-! ### Polynomial-time computability of `varGadget` -/

private theorem computableInPolyTime_gadgetTrue :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ gadgetTrue p.1 p.2)
      (encProd encNat (encList encNat)) encNatSetList := by
  unfold gadgetTrue
  refine ComputableInPolyTime.flatMapWithInput
    ((ComputableInPolyTime.zipIdx encNat).comp (by polytime)) ?_
  have _ : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × ℕ) ↦ q.2.2)
      (encProd (encProd encNat (encList encNat)) (encProd encNat encUnary)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  polytime

private theorem computableInPolyTime_cyclic {f g : ℕ → ℕ → ℕ}
    (hf : ComputableInPolyTime (fun p : ℕ × ℕ ↦ f p.1 p.2) (encProd encUnary encUnary) encUnary)
    (hg : ComputableInPolyTime (fun p : ℕ × ℕ ↦ g p.1 p.2) (encProd encUnary encUnary) encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ ↦
        (List.range (2 * p.2.length)).map (cyclicTriple f g p.1 (2 * p.2.length)))
      (encProd encNat (encList encNat)) encNatSetList := by
  unfold cyclicTriple
  refine ComputableInPolyTime.mapWithInput (by polytime) ?_
  let encQ := encProd (encProd encNat (encList encNat)) encUnary
  have hm : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ ↦ q.2) encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hf_b : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ ↦ f (2 * q.1.2.length) q.2)
      encQ encNat := ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have h3 : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ ↦ q.1.1 + 2 * (2 * q.1.2.length) + g (2 * q.1.2.length) q.2)
      encQ encNat :=
    (ComputableInPolyTime.binary_add' (by polytime)
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))).binary_add'
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  polytime

private theorem computableInPolyTime_cycPrev :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ cycPrev p.1 p.2)
      (encProd encUnary encUnary) encUnary := by polytime [cycPrev]

private theorem computableInPolyTime_cycNext :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ cycNext p.1 p.2)
      (encProd encUnary encUnary) encUnary := by polytime [cycNext]

/-- The variable gadget `varGadget` is computable in polynomial time. -/
theorem computableInPolyTime_varGadget :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ varGadget p.1 p.2)
      (encProd encNat (encList encNat)) encNatSetList := by
  have _ := computableInPolyTime_gadgetTrue
  have _ := computableInPolyTime_cyclic (g := fun _ m ↦ m) computableInPolyTime_cycPrev
    (by polytime)
  have _ := computableInPolyTime_cyclic computableInPolyTime_cycNext computableInPolyTime_cycNext
  polytime [varGadget, gadgetFalse, gadgetAux]

/-! ### Cyclic index and range-counting helpers -/

private lemma cycPrev_lt {n m : ℕ} (hm : m < n) : cycPrev n m < n := by
  simp only [cycPrev, beq_iff_eq]; split_ifs <;> omega

private lemma cycNext_lt {n m : ℕ} (hm : m < n) : cycNext n m < n := by
  simp only [cycNext, beq_iff_eq]; split_ifs <;> omega

private lemma cycNext_cycPrev {n m : ℕ} (hm : m < n) : cycNext n (cycPrev n m) = m := by
  simp only [cycNext, cycPrev, beq_iff_eq]; split_ifs <;> omega

private lemma cycPrev_cycNext {n m : ℕ} : cycPrev n (cycNext n m) = m := by
  by_cases h : m + 1 = n
  · simp only [cycPrev, cycNext, beq_iff_eq, h, ↓reduceIte]; omega
  · simp only [cycPrev, cycNext, beq_iff_eq, h, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
      and_false]; omega

private lemma cycNext_ne_self {n : ℕ} (hn : 2 ≤ n) (m : ℕ) : cycNext n m ≠ m := by
  simp only [cycNext, beq_iff_eq]; split_ifs <;> omega

private lemma countP_map_range_eq_one {α : Type*} {n m : ℕ} {f : ℕ → α} {p : α → Bool}
    (hm : m < n) (hpm : p (f m) = true) (huniq : ∀ i < n, p (f i) = true → i = m) :
    ((List.range n).map f).countP p = 1 := by
  rw [List.countP_map, ← List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hm),
    List.count_eq_countP]
  exact List.countP_congr fun i hi ↦ by
    simp only [Function.comp_def, beq_iff_eq]
    exact ⟨huniq i (List.mem_range.mp hi), fun h ↦ h ▸ hpm⟩

private lemma gadgetTrue_aux_eq (base : ℕ) (O : List ℕ) (k : ℕ) :
    ((O.zipIdx k).flatMap fun p ↦
      [[3 * p.1, base + 6 * p.2, base + 6 * p.2 + 1],
       [3 * p.1 + 1, base + 6 * p.2 + 2, base + 6 * p.2 + 3],
       [3 * p.1 + 2, base + 6 * p.2 + 4, base + 6 * p.2 + 5]]) =
    (List.range (3 * O.length)).map fun r ↦
      [3 * O.getD (r / 3) 0 + r % 3, base + 2 * (3 * k + r), base + 2 * (3 * k + r) + 1] := by
  induction O generalizing k with
  | nil => simp
  | cons a L ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, ih (k + 1)]
    have hlen : 3 * (a :: L).length = 3 + 3 * L.length := by simp; omega
    rw [hlen, List.range_add, List.map_append, List.map_map]
    congr 1
    · change _ = ([0, 1, 2] : List ℕ).map _
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      refine ⟨⟨by simp, by omega, by omega⟩, ⟨by simp, by omega, by omega⟩,
        ⟨by simp, by omega, by omega⟩⟩
    · refine List.map_congr_left fun r _ ↦ ?_
      have hdiv : (3 + r) / 3 = r / 3 + 1 := by omega
      have hmod : (3 + r) % 3 = r % 3 := by omega
      simp only [Function.comp_def, hdiv, hmod, List.getD_cons_succ, List.cons.injEq, and_true,
        true_and]
      exact ⟨by omega, by omega⟩

private lemma gadgetTrue_eq_map_range (base : ℕ) (O : List ℕ) :
    gadgetTrue base O = (List.range (3 * O.length)).map (gadgetT base O) := by
  rw [gadgetTrue, gadgetTrue_aux_eq]
  refine List.map_congr_left fun r _ ↦ ?_
  simp [gadgetT]

private lemma gadgetT_head_lt {base : ℕ} {O : List ℕ}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) {r : ℕ} (hr : r < 3 * O.length) :
    3 * O.getD (r / 3) 0 + r % 3 < base := by
  have hi : r / 3 < O.length := by omega
  have hget : O.getD (r / 3) 0 = O[r / 3] := List.getD_eq_getElem O 0 hi
  have := hO_lt O[r / 3] (List.getElem_mem hi)
  rw [hget]; omega

private lemma mem_gadgetT_clause_iff {base : ℕ} {O : List ℕ}
    (hO_nd : O.Nodup) (hO_lt : ∀ j ∈ O, 3 * j + 2 < base)
    {j c r : ℕ} (hj : j ∈ O) (hc : c < 3) (hr : r < 3 * O.length) :
    3 * j + c ∈ gadgetT base O r ↔ r = 3 * O.idxOf j + c := by
  have hlt := hO_lt j hj
  have hidx : O.idxOf j < O.length := List.idxOf_lt_length_iff.mpr hj
  constructor
  · intro hmem
    simp only [gadgetT, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have heq : 3 * j + c = 3 * O.getD (r / 3) 0 + r % 3 := by omega
    have hr3 : r / 3 < O.length := by omega
    have hOr : O[r / 3] = j := by have := List.getD_eq_getElem O 0 hr3; omega
    have hidx_eq : r / 3 = O.idxOf j := by rw [← hOr, hO_nd.idxOf_getElem (r / 3) hr3]
    omega
  · rintro rfl
    have hdiv : (3 * O.idxOf j + c) / 3 = O.idxOf j := by omega
    have hmod : (3 * O.idxOf j + c) % 3 = c := by omega
    have hget : O.getD (O.idxOf j) 0 = j := by
      rw [List.getD_eq_getElem O 0 hidx, List.getElem_idxOf]
    simp only [gadgetT, hdiv, hmod, hget, List.mem_cons, true_or]

/-! ### Generic invariants for cyclic triple families (`gadgetFalse` and `gadgetAux`) -/

private lemma nodup_cyclic (f g : ℕ → ℕ → ℕ) (base n : ℕ) :
    ((List.range n).map (cyclicTriple f g base n)).Nodup :=
  List.nodup_range.map fun m₁ m₂ h ↦ by
    simp only [cyclicTriple, List.cons.injEq] at h; omega

private lemma cyclicTriple_mem_bounds {f g : ℕ → ℕ → ℕ} {base n m x : ℕ}
    (hm : m < n) (hf : f n m < n) (hg : g n m < n) (hx : x ∈ cyclicTriple f g base n m) :
    base ≤ x ∧ x < base + 3 * n := by
  simp only [cyclicTriple, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> omega

private lemma cyclicTriple_isTriple {f g : ℕ → ℕ → ℕ} {base n m : ℕ}
    (hm : m < n) (hf : f n m < n) :
    (cyclicTriple f g base n m).length = 3 ∧ (cyclicTriple f g base n m).Nodup := by
  refine ⟨rfl, ?_⟩
  simp only [cyclicTriple, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨by omega, by omega⟩, by omega⟩

private lemma countP_cyclic_internal {f fInv g gInv : ℕ → ℕ → ℕ} {base n t : ℕ}
    (hf : ∀ i < n, f n i < n) (hg : ∀ i < n, g n i < n)
    (hfInv : ∀ i < n, fInv n i < n) (hgInv : ∀ i < n, gInv n i < n)
    (hff : ∀ i < n, f n (fInv n i) = i) (hff' : ∀ i < n, fInv n (f n i) = i)
    (hgg : ∀ i < n, g n (gInv n i) = i) (hgg' : ∀ i < n, gInv n (g n i) = i)
    (ht : t < 3 * n) :
    ((List.range n).map (cyclicTriple f g base n)).countP (fun S ↦ decide (base + t ∈ S)) = 1 := by
  by_cases hlt : t < 2 * n
  · by_cases hev : t % 2 = 0
    · refine countP_map_range_eq_one (m := t / 2) (by omega) ?_ fun i hi hmem ↦ ?_
      · simp only [cyclicTriple, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
        omega
      · have := hf i hi; have := hg i hi
        simp only [cyclicTriple, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
          at hmem
        omega
    · refine countP_map_range_eq_one (m := fInv n (t / 2)) (hfInv (t / 2) (by omega)) ?_
        fun i hi hmem ↦ ?_
      · simp only [cyclicTriple, hff (t / 2) (by omega), decide_eq_true_eq, List.mem_cons,
          List.not_mem_nil, or_false]
        omega
      · have := hf i hi; have := hg i hi
        simp only [cyclicTriple, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
          at hmem
        have : f n i = t / 2 := by omega
        rw [← this, hff' i hi]
  · refine countP_map_range_eq_one (m := gInv n (t - 2 * n)) (hgInv (t - 2 * n) (by omega)) ?_
      fun i hi hmem ↦ ?_
    · simp only [cyclicTriple, hgg (t - 2 * n) (by omega), decide_eq_true_eq, List.mem_cons,
        List.not_mem_nil, or_false]
      omega
    · have := hf i hi; have := hg i hi
      simp only [cyclicTriple, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
      have : g n i = t - 2 * n := by omega
      rw [← this, hgg' i hi]

private lemma countP_cyclic_outside {f g : ℕ → ℕ → ℕ} {base n u : ℕ}
    (hf : ∀ i < n, f n i < n) (hg : ∀ i < n, g n i < n)
    (hu : u < base ∨ base + 3 * n ≤ u) :
    ((List.range n).map (cyclicTriple f g base n)).countP (fun S ↦ decide (u ∈ S)) = 0 := by
  rw [List.countP_eq_zero]
  intro S hS
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hS
  have hm' := List.mem_range.mp hm
  simp only [decide_eq_true_eq]
  intro huS
  have := cyclicTriple_mem_bounds hm' (hf m hm') (hg m hm') huS
  omega

/-! ### Structural invariants of `gadgetTrue`, `gadgetFalse`, and `varGadget` -/

/-- Every triple of `gadgetTrue base O` belongs to `varGadget base O`. -/
theorem gadgetTrue_subset {base : ℕ} {O : List ℕ} {S : List ℕ}
    (hS : S ∈ gadgetTrue base O) : S ∈ varGadget base O := by
  simp [varGadget, hS]

/-- Every triple of `gadgetFalse base O` belongs to `varGadget base O`. -/
theorem gadgetFalse_subset {base : ℕ} {O : List ℕ} {S : List ℕ}
    (hS : S ∈ gadgetFalse base O) : S ∈ varGadget base O := by
  simp [varGadget, hS]

/-- `gadgetTrue base O` has no duplicate triples. -/
theorem nodup_gadgetTrue (base : ℕ) (O : List ℕ) : (gadgetTrue base O).Nodup := by
  rw [gadgetTrue_eq_map_range]
  exact List.nodup_range.map fun r₁ r₂ h ↦ by
    simp only [gadgetT, List.cons.injEq] at h; omega

/-- `gadgetFalse base O` has no duplicate triples. -/
theorem nodup_gadgetFalse (base : ℕ) (O : List ℕ) : (gadgetFalse base O).Nodup :=
  nodup_cyclic _ _ base (2 * O.length)

/-- `gadgetTrue base O` covers each internal element `base + t` (`t < 6 * O.length`) once. -/
theorem countP_gadgetTrue_internal {base : ℕ} {O : List ℕ}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) {t : ℕ} (ht : t < 6 * O.length) :
    (gadgetTrue base O).countP (fun S ↦ decide (base + t ∈ S)) = 1 := by
  rw [gadgetTrue_eq_map_range]
  refine countP_map_range_eq_one (m := t / 2) (by omega) ?_ fun i hi hmem ↦ ?_
  · simp only [gadgetT, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]; omega
  · have hhd := gadgetT_head_lt hO_lt hi
    simp only [gadgetT, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega

/-- `gadgetTrue base O` covers each clause copy `3 * j + c` (`j ∈ O`, `c < 3`) once. -/
theorem countP_gadgetTrue_clause {base : ℕ} {O : List ℕ}
    (hO_nd : O.Nodup) (hO_lt : ∀ j ∈ O, 3 * j + 2 < base)
    {j : ℕ} (hj : j ∈ O) {c : ℕ} (hc : c < 3) :
    (gadgetTrue base O).countP (fun S ↦ decide (3 * j + c ∈ S)) = 1 := by
  rw [gadgetTrue_eq_map_range]
  have hidx : O.idxOf j < O.length := List.idxOf_lt_length_iff.mpr hj
  refine countP_map_range_eq_one (m := 3 * O.idxOf j + c) (by omega)
    (decide_eq_true ((mem_gadgetT_clause_iff hO_nd hO_lt hj hc (by omega)).mpr rfl))
    fun i hi hmem ↦ (mem_gadgetT_clause_iff hO_nd hO_lt hj hc hi).mp (of_decide_eq_true hmem)

/-- Elements `< base` that are not clause copies of `O` do not appear in `gadgetTrue base O`. -/
theorem countP_gadgetTrue_lt {base : ℕ} {O : List ℕ} {u : ℕ}
    (hu : u < base) (hne : ∀ j ∈ O, ∀ c < 3, u ≠ 3 * j + c) :
    (gadgetTrue base O).countP (fun S ↦ decide (u ∈ S)) = 0 := by
  rw [gadgetTrue_eq_map_range, List.countP_eq_zero]
  intro S hS
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hS
  rw [List.mem_range] at hr
  simp only [gadgetT, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h | h)
  · have hi : r / 3 < O.length := by omega
    rw [List.getD_eq_getElem O 0 hi] at h
    exact hne O[r / 3] (List.getElem_mem hi) (r % 3) (by omega) h
  · omega
  · omega

private lemma countP_gadgetTrue_ge {base : ℕ} {O : List ℕ}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) {u : ℕ} (hu : base + 6 * O.length ≤ u) :
    (gadgetTrue base O).countP (fun S ↦ decide (u ∈ S)) = 0 := by
  rw [gadgetTrue_eq_map_range, List.countP_eq_zero]
  intro S hS
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hS
  rw [List.mem_range] at hr
  have hhd := gadgetT_head_lt hO_lt hr
  simp only [gadgetT, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- `gadgetFalse base O` covers each internal element `base + t` (`t < 6 * O.length`) once. -/
theorem countP_gadgetFalse_internal {base : ℕ} {O : List ℕ} {t : ℕ} (ht : t < 6 * O.length) :
    (gadgetFalse base O).countP (fun S ↦ decide (base + t ∈ S)) = 1 :=
  countP_cyclic_internal (f := cycPrev) (fInv := cycNext) (g := fun _ m ↦ m) (gInv := fun _ m ↦ m)
    (fun _ ↦ cycPrev_lt) (fun _ h ↦ h) (fun _ ↦ cycNext_lt) (fun _ h ↦ h)
    (fun _ _ ↦ cycPrev_cycNext) (fun _ ↦ cycNext_cycPrev) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by omega)

private lemma countP_gadgetAux_internal {base : ℕ} {O : List ℕ} {t : ℕ} (ht : t < 6 * O.length) :
    (gadgetAux base O).countP (fun S ↦ decide (base + t ∈ S)) = 1 :=
  countP_cyclic_internal (f := cycNext) (fInv := cycPrev) (g := cycNext) (gInv := cycPrev)
    (fun _ ↦ cycNext_lt) (fun _ ↦ cycNext_lt) (fun _ ↦ cycPrev_lt) (fun _ ↦ cycPrev_lt)
    (fun _ ↦ cycNext_cycPrev) (fun _ _ ↦ cycPrev_cycNext)
    (fun _ ↦ cycNext_cycPrev) (fun _ _ ↦ cycPrev_cycNext) (by omega)

private lemma countP_gadgetFalse_outside {base : ℕ} {O : List ℕ} {u : ℕ}
    (hu : u < base ∨ base + 6 * O.length ≤ u) :
    (gadgetFalse base O).countP (fun S ↦ decide (u ∈ S)) = 0 :=
  countP_cyclic_outside (fun _ ↦ cycPrev_lt) (fun _ h ↦ h)
    (hu.imp id fun h ↦ by omega)

/-- No element `< base` belongs to any triple of `gadgetFalse base O`. -/
theorem countP_gadgetFalse_lt {base : ℕ} {O : List ℕ} {u : ℕ} (hu : u < base) :
    (gadgetFalse base O).countP (fun S ↦ decide (u ∈ S)) = 0 :=
  countP_gadgetFalse_outside (Or.inl hu)

private lemma countP_gadgetAux_outside {base : ℕ} {O : List ℕ} {u : ℕ}
    (hu : u < base ∨ base + 6 * O.length ≤ u) :
    (gadgetAux base O).countP (fun S ↦ decide (u ∈ S)) = 0 :=
  countP_cyclic_outside (fun _ ↦ cycNext_lt) (fun _ ↦ cycNext_lt)
    (hu.imp id fun h ↦ by omega)

private lemma gadgetT_ne_cyclic {f g : ℕ → ℕ → ℕ} {base : ℕ} {O : List ℕ}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) {r n m : ℕ} (hr : r < 3 * O.length) :
    gadgetT base O r ≠ cyclicTriple f g base n m := by
  intro h
  have hhd := gadgetT_head_lt hO_lt hr
  simp only [gadgetT, cyclicTriple, List.cons.injEq] at h
  omega

private lemma gadgetF_ne_gadgetG {base n m₁ m₂ : ℕ} (hn : 2 ≤ n) :
    gadgetF base n m₁ ≠ gadgetG base n m₂ := by
  intro h
  simp only [gadgetF, gadgetG, cyclicTriple, List.cons.injEq] at h
  have hm : m₁ = m₂ := by omega
  subst hm
  have hne := cycNext_ne_self hn m₁
  omega

/-- `varGadget base O` has no duplicate triples. -/
theorem nodup_varGadget {base : ℕ} {O : List ℕ} (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) :
    (varGadget base O).Nodup := by
  rw [varGadget, List.nodup_append, List.nodup_append]
  refine ⟨⟨nodup_gadgetTrue base O, nodup_gadgetFalse base O, fun S hS T hT ↦ ?_⟩,
    nodup_cyclic _ _ base (2 * O.length), fun S hS T hT ↦ ?_⟩
  · rw [gadgetTrue_eq_map_range] at hS
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hS
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hT
    exact gadgetT_ne_cyclic hO_lt (List.mem_range.mp hr)
  · obtain ⟨m₂, hm₂, rfl⟩ := List.mem_map.mp hT
    rcases List.mem_append.mp hS with hS | hS
    · rw [gadgetTrue_eq_map_range] at hS
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hS
      exact gadgetT_ne_cyclic hO_lt (List.mem_range.mp hr)
    · obtain ⟨m₁, hm₁, rfl⟩ := List.mem_map.mp hS
      have hm₁' := List.mem_range.mp hm₁
      exact gadgetF_ne_gadgetG (by omega)

/-- `varGadget base O` contains exactly `7 * O.length` triples. -/
theorem length_varGadget (base : ℕ) (O : List ℕ) :
    (varGadget base O).length = 7 * O.length := by
  simp only [varGadget, gadgetTrue_eq_map_range, gadgetFalse, gadgetAux, List.length_append,
    List.length_map, List.length_range]
  omega

/-- Every entry of `varGadget base O` is a duplicate-free triple. -/
theorem isTriple_of_mem_varGadget {base : ℕ} {O : List ℕ}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) {S : List ℕ} (hS : S ∈ varGadget base O) :
    S.length = 3 ∧ S.Nodup := by
  simp only [varGadget, List.mem_append] at hS
  rcases hS with (hS | hS) | hS
  · rw [gadgetTrue_eq_map_range] at hS
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hS
    have hhd := gadgetT_head_lt hO_lt (List.mem_range.mp hr)
    refine ⟨rfl, ?_⟩
    simp only [gadgetT, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hS
    have hm' := List.mem_range.mp hm
    exact cyclicTriple_isTriple hm' (cycPrev_lt hm')
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hS
    have hm' := List.mem_range.mp hm
    exact cyclicTriple_isTriple hm' (cycNext_lt hm')

/-- Every internal element `base + t` (`t < 6 * O.length`) occurs in exactly `3` triples of
`varGadget base O`. -/
theorem countP_varGadget_internal {base : ℕ} {O : List ℕ}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) {t : ℕ} (ht : t < 6 * O.length) :
    (varGadget base O).countP (fun S ↦ decide (base + t ∈ S)) = 3 := by
  simp only [varGadget, List.countP_append, countP_gadgetTrue_internal hO_lt ht,
    countP_gadgetFalse_internal ht, countP_gadgetAux_internal ht]

/-- Every element occurring in `varGadget base O` is either a clause copy `3 * j + c` (`j ∈ O`,
`c < 3`) or an internal element in `[base, base + 6 * O.length)`. -/
theorem mem_flatten_varGadget {base : ℕ} {O : List ℕ} {u : ℕ}
    (hu : u ∈ (varGadget base O).flatten) :
    (∃ j ∈ O, ∃ c < 3, u = 3 * j + c) ∨ (base ≤ u ∧ u < base + 6 * O.length) := by
  obtain ⟨S, hS, huS⟩ := List.mem_flatten.mp hu
  simp only [varGadget, List.mem_append] at hS
  rcases hS with (hS | hS) | hS
  · rw [gadgetTrue_eq_map_range] at hS
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hS
    rw [List.mem_range] at hr
    simp only [gadgetT, List.mem_cons, List.not_mem_nil, or_false] at huS
    rcases huS with rfl | rfl | rfl
    · have hi : r / 3 < O.length := by omega
      exact Or.inl ⟨O[r / 3], List.getElem_mem hi, r % 3, by omega,
        by rw [List.getD_eq_getElem O 0 hi]⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hS
    have hm' := List.mem_range.mp hm
    have := cyclicTriple_mem_bounds hm' (cycPrev_lt hm') hm' huS
    exact Or.inr ⟨by omega, by omega⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hS
    have hm' := List.mem_range.mp hm
    have := cyclicTriple_mem_bounds hm' (cycNext_lt hm') (cycNext_lt hm') huS
    exact Or.inr ⟨by omega, by omega⟩

/-- Each clause copy `3 * j + c` (`j ∈ O`, `c < 3`) occurs in exactly `1` triple of
`varGadget base O`. -/
theorem countP_varGadget_clause {base : ℕ} {O : List ℕ}
    (hO_nd : O.Nodup) (hO_lt : ∀ j ∈ O, 3 * j + 2 < base)
    {j : ℕ} (hj : j ∈ O) {c : ℕ} (hc : c < 3) :
    (varGadget base O).countP (fun S ↦ decide (3 * j + c ∈ S)) = 1 := by
  have hlt : 3 * j + c < base := by have := hO_lt j hj; omega
  simp only [varGadget, List.countP_append, countP_gadgetTrue_clause hO_nd hO_lt hj hc,
    countP_gadgetFalse_outside (Or.inl hlt), countP_gadgetAux_outside (Or.inl hlt)]

/-- Elements `< base` that are not clause copies of `O` do not occur in `varGadget base O`. -/
theorem countP_varGadget_lt {base : ℕ} {O : List ℕ} {u : ℕ}
    (hu : u < base) (hne : ∀ j ∈ O, ∀ c < 3, u ≠ 3 * j + c) :
    (varGadget base O).countP (fun S ↦ decide (u ∈ S)) = 0 := by
  simp only [varGadget, List.countP_append, countP_gadgetTrue_lt hu hne,
    countP_gadgetFalse_outside (Or.inl hu), countP_gadgetAux_outside (Or.inl hu)]

/-- Elements `≥ base + 6 * O.length` do not occur in `varGadget base O`. -/
theorem countP_varGadget_ge {base : ℕ} {O : List ℕ}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) {u : ℕ} (hu : base + 6 * O.length ≤ u) :
    (varGadget base O).countP (fun S ↦ decide (u ∈ S)) = 0 := by
  simp only [varGadget, List.countP_append, countP_gadgetTrue_ge hO_lt hu,
    countP_gadgetFalse_outside (Or.inr hu), countP_gadgetAux_outside (Or.inr hu)]

/-- Every triple `[x0, x1, x2]` in `varGadget base O` satisfies `base ≤ x1`. -/
theorem second_ge_of_mem_varGadget {base : ℕ} {O : List ℕ} {x0 x1 x2 : ℕ}
    (hmem : [x0, x1, x2] ∈ varGadget base O) : base ≤ x1 := by
  simp only [varGadget, List.mem_append] at hmem
  rcases hmem with (hmem | hmem) | hmem
  · rw [gadgetTrue_eq_map_range] at hmem
    obtain ⟨r, _, h⟩ := List.mem_map.mp hmem
    simp only [gadgetT, List.cons.injEq] at h; omega
  · obtain ⟨m, _, h⟩ := List.mem_map.mp hmem
    simp only [gadgetF, cyclicTriple, List.cons.injEq] at h; omega
  · obtain ⟨m, _, h⟩ := List.mem_map.mp hmem
    simp only [gadgetG, cyclicTriple, List.cons.injEq] at h; omega

/-! ### Cyclic forcing lemma for `varGadget` -/

private lemma mem_varGadget_internal_cases {base : ℕ} {O : List ℕ}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) {t : ℕ} (ht : t < 6 * O.length)
    {S : List ℕ} (hS : S ∈ varGadget base O) (htS : base + t ∈ S) :
    S = gadgetT base O (t / 2) ∨
      S = gadgetF base (2 * O.length)
        (if t < 4 * O.length then if t % 2 = 0 then t / 2 else cycNext (2 * O.length) (t / 2)
         else t - 4 * O.length) ∨
      S = gadgetG base (2 * O.length)
        (if t < 4 * O.length then if t % 2 = 0 then t / 2 else cycPrev (2 * O.length) (t / 2)
         else cycPrev (2 * O.length) (t - 4 * O.length)) := by
  simp only [varGadget, List.mem_append] at hS
  rcases hS with (hS | hS) | hS
  · rw [gadgetTrue_eq_map_range] at hS
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hS
    have hhd := gadgetT_head_lt hO_lt (List.mem_range.mp hr)
    simp only [gadgetT, List.mem_cons, List.not_mem_nil, or_false] at htS
    exact Or.inl (by congr 1; omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hS
    have hi' := List.mem_range.mp hi
    have hp := cycPrev_lt hi'
    simp only [gadgetF, cyclicTriple, List.mem_cons, List.not_mem_nil, or_false] at htS
    refine Or.inr (Or.inl (congrArg (gadgetF base (2 * O.length)) ?_))
    split_ifs with h1 h2
    · omega
    · have : cycPrev (2 * O.length) i = t / 2 := by omega
      rw [← this, cycNext_cycPrev hi']
    · omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hS
    have hi' := List.mem_range.mp hi
    have hn := cycNext_lt hi'
    simp only [gadgetG, cyclicTriple, List.mem_cons, List.not_mem_nil, or_false] at htS
    refine Or.inr (Or.inr (congrArg (gadgetG base (2 * O.length)) ?_))
    split_ifs with h1 h2
    · omega
    · have : cycNext (2 * O.length) i = t / 2 := by omega
      rw [← this, cycPrev_cycNext]
    · have : cycNext (2 * O.length) i = t - 4 * O.length := by omega
      rw [← this, cycPrev_cycNext]

private lemma eq_of_card_filter_eq_one {α : Type*} {s : Finset α}
    {p : α → Prop} [DecidablePred p] (hcard : (s.filter p).card = 1)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hpa : p a) (hpb : p b) : a = b := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
  have h1 : a ∈ ({z} : Finset α) := hz ▸ Finset.mem_filter.mpr ⟨ha, hpa⟩
  have h2 : b ∈ ({z} : Finset α) := hz ▸ Finset.mem_filter.mpr ⟨hb, hpb⟩
  exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm

private lemma exists_of_card_filter_eq_one {α : Type*} {s : Finset α}
    {p : α → Prop} [DecidablePred p] (hcard : (s.filter p).card = 1) :
    ∃ a ∈ s, p a := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have hm := Finset.mem_filter.mp (ha ▸ Finset.mem_singleton_self a)
  exact ⟨a, hm.1, hm.2⟩

private lemma varGadget_forcing_step {base : ℕ} {O : List ℕ} {Dg : Finset (List ℕ)}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) (hsub : ∀ S ∈ Dg, S ∈ varGadget base O)
    (hD : ∀ t < 6 * O.length, (Dg.filter (base + t ∈ ·)).card = 1)
    {m : ℕ} (hm : m < 2 * O.length) (hTm : gadgetT base O m ∈ Dg) :
    gadgetT base O (cycNext (2 * O.length) m) ∈ Dg := by
  set n := 2 * O.length
  set m₁ := cycNext n m
  set m₂ := cycNext n m₁
  have hm₁ : m₁ < n := cycNext_lt hm
  have hm₂ : m₂ < n := cycNext_lt hm₁
  have hF₁ : gadgetF base n m₁ ∉ Dg := fun hF ↦ gadgetT_ne_cyclic hO_lt (by omega)
    (eq_of_card_filter_eq_one (hD (2 * m + 1) (by omega)) hTm hF
      (by simp only [gadgetT, List.mem_cons, Nat.add_assoc, true_or, or_true])
      (by simp only [cyclicTriple, m₁, cycPrev_cycNext, List.mem_cons,
            Nat.add_assoc, true_or, or_true]))
  have hG₁ : gadgetG base n m₁ ∉ Dg := fun hG ↦ by
    have hT₁ : gadgetT base O m₁ ∉ Dg := fun hT ↦ gadgetT_ne_cyclic hO_lt (by omega)
      (eq_of_card_filter_eq_one (hD (2 * m₁) (by omega)) hT hG
        (by simp only [gadgetT, List.mem_cons, true_or, or_true])
        (by simp only [cyclicTriple, List.mem_cons, true_or]))
    have hF₂ : gadgetF base n m₂ ∉ Dg := fun hF ↦ gadgetF_ne_gadgetG (by omega)
      (eq_of_card_filter_eq_one (hD (2 * n + m₂) (by omega)) hF hG
        (by simp only [cyclicTriple, List.mem_cons, Nat.add_assoc, true_or, or_true])
        (by simp only [cyclicTriple, m₂, List.mem_cons, Nat.add_assoc, true_or, or_true]))
    have hG₀ : gadgetG base n m ∉ Dg := fun hG0 ↦ gadgetT_ne_cyclic hO_lt (by omega)
      (eq_of_card_filter_eq_one (hD (2 * m) (by omega)) hTm hG0
        (by simp only [gadgetT, List.mem_cons, true_or, or_true])
        (by simp only [cyclicTriple, List.mem_cons, true_or]))
    obtain ⟨S, hS, hb⟩ := exists_of_card_filter_eq_one (hD (2 * m₁ + 1) (by omega))
    rcases mem_varGadget_internal_cases hO_lt (by omega) (hsub S hS) hb with rfl | rfl | rfl
    · exact hT₁ (by simpa [show (2 * m₁ + 1) / 2 = m₁ by omega] using hS)
    · exact hF₂ (by simpa [n, m₂, show 2 * m₁ + 1 < 4 * O.length by omega,
        show (2 * m₁ + 1) % 2 ≠ 0 by omega, show (2 * m₁ + 1) / 2 = m₁ by omega] using hS)
    · exact hG₀ (by simpa [n, m₁, cycPrev_cycNext, show 2 * m₁ + 1 < 4 * O.length by omega,
        show (2 * m₁ + 1) % 2 ≠ 0 by omega, show (2 * m₁ + 1) / 2 = m₁ by omega] using hS)
  obtain ⟨S, hS, ha⟩ := exists_of_card_filter_eq_one (hD (2 * m₁) (by omega))
  rcases mem_varGadget_internal_cases hO_lt (by omega) (hsub S hS) ha with rfl | rfl | rfl
  · simpa [show 2 * m₁ / 2 = m₁ by omega] using hS
  · exact absurd (by simpa [n, show 2 * m₁ < 4 * O.length by omega,
      show 2 * m₁ % 2 = 0 by omega, show 2 * m₁ / 2 = m₁ by omega] using hS) hF₁
  · exact absurd (by simpa [n, show 2 * m₁ < 4 * O.length by omega,
      show 2 * m₁ % 2 = 0 by omega, show 2 * m₁ / 2 = m₁ by omega] using hS) hG₁

private lemma varGadget_forcing_T_all_or_none {base : ℕ} {O : List ℕ} {Dg : Finset (List ℕ)}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) (hpos : 1 ≤ O.length)
    (hsub : ∀ S ∈ Dg, S ∈ varGadget base O)
    (hD : ∀ t < 6 * O.length, (Dg.filter (base + t ∈ ·)).card = 1) :
    (∀ r < 3 * O.length, gadgetT base O r ∈ Dg) ∨
      (∀ r < 3 * O.length, gadgetT base O r ∉ Dg) := by
  set n := 2 * O.length
  have hreach : ∀ d m, m < n → m + d ≤ n →
      gadgetT base O m ∈ Dg → gadgetT base O ((m + d) % n) ∈ Dg := by
    intro d
    induction d with
    | zero => intro m hm _ hT; simpa [Nat.mod_eq_of_lt hm] using hT
    | succ d ih =>
      intro m hm hle hT
      have hprev : gadgetT base O (m + d) ∈ Dg := by
        simpa [Nat.mod_eq_of_lt (by omega : m + d < n)] using ih m hm (by omega) hT
      have hnext := varGadget_forcing_step hO_lt hsub hD (by omega : m + d < 2 * O.length) hprev
      have hmod : cycNext n (m + d) = (m + (d + 1)) % n := by
        simp only [cycNext, beq_iff_eq]; split_ifs with heq
        · rw [show m + (d + 1) = n by omega, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      rwa [hmod] at hnext
  by_cases hT0 : gadgetT base O 0 ∈ Dg
  · refine Or.inl fun r hr ↦ ?_
    have hall : ∀ m < n, gadgetT base O m ∈ Dg := fun m hm ↦ by
      simpa [Nat.mod_eq_of_lt hm] using hreach m 0 (by omega) (by omega) hT0
    by_cases hrn : r < n
    · exact hall r hrn
    · set k := r - n
      have h2k : 2 * k < n := by omega
      have hpc : cycPrev n (2 * k) < n := cycPrev_lt h2k
      have hF : gadgetF base n (2 * k) ∉ Dg := fun hF ↦ gadgetT_ne_cyclic hO_lt (by omega)
        (eq_of_card_filter_eq_one (hD (2 * (2 * k)) (by omega)) (hall (2 * k) h2k) hF
          (by simp only [gadgetT, List.mem_cons, true_or, or_true])
          (by simp only [cyclicTriple, List.mem_cons, true_or]))
      have hG : gadgetG base n (cycPrev n (2 * k)) ∉ Dg := fun hG ↦
        gadgetT_ne_cyclic hO_lt (by omega)
          (eq_of_card_filter_eq_one (hD (2 * cycPrev n (2 * k)) (by omega)) (hall _ hpc) hG
            (by simp only [gadgetT, List.mem_cons, true_or, or_true])
            (by simp only [cyclicTriple, List.mem_cons, true_or]))
      obtain ⟨S, hS, ht⟩ := exists_of_card_filter_eq_one (hD (4 * O.length + 2 * k) (by omega))
      rcases mem_varGadget_internal_cases hO_lt (by omega) (hsub S hS) ht with rfl | rfl | rfl
      · simpa [show (4 * O.length + 2 * k) / 2 = r by omega] using hS
      · exact absurd (by simpa [n, show ¬ 4 * O.length + 2 * k < 4 * O.length by omega] using hS)
          hF
      · exact absurd (by simpa [n, show ¬ 4 * O.length + 2 * k < 4 * O.length by omega] using hS)
          hG
  · refine Or.inr fun r hr hTr ↦ hT0 ?_
    have hcyc0 : ∀ m < n, gadgetT base O m ∈ Dg → gadgetT base O 0 ∈ Dg := fun m hm hTm ↦ by
      have := hreach (n - m) m hm (by omega) hTm
      rwa [Nat.add_sub_cancel' (by omega), Nat.mod_self] at this
    by_cases hrn : r < n
    · exact hcyc0 r hrn hTr
    · set k := r - n
      have h2k : 2 * k < n := by omega
      have hnext2k : cycNext n (2 * k) = 2 * k + 1 := by
        simp only [cycNext, beq_iff_eq, show 2 * k + 1 ≠ n by omega, ↓reduceIte]
      have hF : gadgetF base n (2 * k) ∉ Dg := fun hF ↦ gadgetT_ne_cyclic hO_lt hr
        (eq_of_card_filter_eq_one (hD (2 * r) (by omega)) hTr hF
          (by simp only [gadgetT, List.mem_cons, true_or, or_true])
          (by simp only [cyclicTriple, show 2 * r = 2 * n + 2 * k by omega,
                Nat.add_assoc, List.mem_cons, true_or, or_true]))
      have hG : gadgetG base n (2 * k) ∉ Dg := fun hG ↦ gadgetT_ne_cyclic hO_lt hr
        (eq_of_card_filter_eq_one (hD (2 * r + 1) (by omega)) hTr hG
          (by simp only [gadgetT, List.mem_cons, Nat.add_assoc, true_or, or_true])
          (by simp only [cyclicTriple, hnext2k, show 2 * r + 1 = 2 * n + (2 * k + 1)
                by omega, Nat.add_assoc, List.mem_cons, true_or, or_true]))
      obtain ⟨S, hS, ha⟩ := exists_of_card_filter_eq_one (hD (2 * (2 * k)) (by omega))
      rcases mem_varGadget_internal_cases hO_lt (by omega) (hsub S hS) ha with rfl | rfl | rfl
      · exact hcyc0 (2 * k) h2k (by simpa [show 2 * (2 * k) / 2 = 2 * k by omega] using hS)
      · exact absurd (by simpa [n, show 2 * (2 * k) < 4 * O.length by omega,
          show 2 * (2 * k) % 2 = 0 by omega, show 2 * (2 * k) / 2 = 2 * k by omega] using hS) hF
      · exact absurd (by simpa [n, show 2 * (2 * k) < 4 * O.length by omega,
          show 2 * (2 * k) % 2 = 0 by omega, show 2 * (2 * k) / 2 = 2 * k by omega] using hS) hG

/-- Core forcing lemma for a single variable gadget: if `D` covers each internal element
`base + t` (`t < 6 * O.length`) exactly once using triples from `varGadget base O`, then either
every clause copy `3 * j + c` (`j ∈ O`, `c < 3`) is covered once by `D ∩ varGadget base O` or none
of them is covered. -/
theorem varGadget_forcing {base : ℕ} {O : List ℕ} {D : Finset (List ℕ)}
    (hO_nd : O.Nodup) (hO_lt : ∀ j ∈ O, 3 * j + 2 < base)
    (hD : ∀ t < 6 * O.length,
      ((D.filter fun S ↦ S ∈ varGadget base O).filter (base + t ∈ ·)).card = 1) :
    (∀ j ∈ O, ∀ c < 3,
      ((D.filter fun S ↦ S ∈ varGadget base O).filter (3 * j + c ∈ ·)).card = 1) ∨
    (∀ j ∈ O, ∀ c < 3,
      ((D.filter fun S ↦ S ∈ varGadget base O).filter (3 * j + c ∈ ·)).card = 0) := by
  by_cases hO : O.length = 0
  · exact Or.inl fun j hj ↦ absurd hj (by simp [List.eq_nil_of_length_eq_zero hO])
  set Dg := D.filter fun S ↦ S ∈ varGadget base O
  have hsub : ∀ S ∈ Dg, S ∈ varGadget base O := fun S hS ↦ (Finset.mem_filter.mp hS).2
  have hlt_T : ∀ S ∈ Dg, ∀ x < base, x ∈ S → ∃ r < 3 * O.length, S = gadgetT base O r := by
    intro S hS x hx hxS
    have hvg := hsub S hS
    simp only [varGadget, List.mem_append] at hvg
    rcases hvg with (hvg | hvg) | hvg
    · rw [gadgetTrue_eq_map_range] at hvg
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hvg
      exact ⟨r, List.mem_range.mp hr, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hvg
      have hm' := List.mem_range.mp hm
      have := cyclicTriple_mem_bounds hm' (cycPrev_lt hm') hm' hxS; omega
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hvg
      have hm' := List.mem_range.mp hm
      have := cyclicTriple_mem_bounds hm' (cycNext_lt hm') (cycNext_lt hm') hxS; omega
  rcases varGadget_forcing_T_all_or_none hO_lt (by omega) hsub hD with hall | hnone
  · refine Or.inl fun j hj c hc ↦ ?_
    have hidx : O.idxOf j < O.length := List.idxOf_lt_length_iff.mpr hj
    set r₀ := 3 * O.idxOf j + c
    refine Finset.card_eq_one.mpr ⟨gadgetT base O r₀, Finset.ext fun S ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hSD, hxS⟩ ↦ ?_,
      fun h ↦ h ▸ ⟨hall r₀ (by omega), (mem_gadgetT_clause_iff hO_nd hO_lt hj hc (by omega)).mpr
        rfl⟩⟩
    obtain ⟨r, hr, rfl⟩ := hlt_T S hSD (3 * j + c) (by have := hO_lt j hj; omega) hxS
    exact congrArg (gadgetT base O) ((mem_gadgetT_clause_iff hO_nd hO_lt hj hc hr).mp hxS)
  · refine Or.inr fun j hj c hc ↦ ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hSD hxS
    obtain ⟨r, hr, rfl⟩ := hlt_T S hSD (3 * j + c) (by have := hO_lt j hj; omega) hxS
    exact hnone r hr hSD

private def CyclicShape (b x y z : ℕ) :=
  x < z ∧ y < z ∧ b ≤ y ∧ (b ≤ x → (x - b) % 2 = 0 ∧ (y - b) % 2 = 1)

/-- The last coordinate is largest. The first two are distinguished by
the external address range, or by parity within the cycle. -/
private theorem shape {b : ℕ} {O t : List ℕ} (h : ∀ j ∈ O, 3 * j + 2 < b)
    (ht : t ∈ varGadget b O) : ∃ x y z, t = [x, y, z] ∧ CyclicShape b x y z := by
  simp only [varGadget, List.mem_append, gadgetTrue_eq_map_range, gadgetFalse, gadgetAux,
    List.mem_map, List.mem_range] at ht
  rcases ht with ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩)
  · have := gadgetT_head_lt h hm
    unfold gadgetT
    exact ⟨_, _, _, rfl, by unfold CyclicShape; omega⟩
  · have := cycPrev_lt hm
    unfold gadgetF cyclicTriple
    exact ⟨_, _, _, rfl, by unfold CyclicShape; dsimp; omega⟩
  · have := cycNext_lt hm
    unfold gadgetG cyclicTriple
    exact ⟨_, _, _, rfl, by unfold CyclicShape; omega⟩

/-- Two triples of one variable gadget agree if their underlying sets agree. -/
theorem varGadget_ext {b : ℕ} {O s t : List ℕ} (h : ∀ j ∈ O, 3 * j + 2 < b)
    (hs : s ∈ varGadget b O) (ht : t ∈ varGadget b O)
    (he : ∀ u, u ∈ s ↔ u ∈ t) : s = t := by
  obtain ⟨x, y, z, rfl, h₁⟩ := shape h hs
  obtain ⟨a, c, d, rfl, h₂⟩ := shape h ht
  have hx := (he x).mp (by simp)
  have hy := (he y).mp (by simp)
  have hz := (he z).mp (by simp)
  have hd := (he d).mpr (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz hd
  unfold CyclicShape at h₁ h₂
  have : z = d := by omega
  have : x = a := by omega
  have : y = c := by omega
  simp [*]

end ThreeExactCoverRegular

end Cslib.Complexity
