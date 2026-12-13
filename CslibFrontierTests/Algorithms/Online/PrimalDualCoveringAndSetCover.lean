/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Online.PrimalDualCoveringAndSetCover
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.NormNum

/-!
# Concrete client tests for `PrimalDualCoveringAndSetCover`

Strict-module client tests (`0` exported declarations) exercising:
1. Weak LP duality (`dualObj_le_primalCost`) on a concrete 2-variable, 2-row covering instance.
2. Buchbinder–Naor fractional covering (`bnSolve_nil`, `bnSolve_mono_append`,
   `bnSolve_feasible_and_dual_bound`, `bnSolve_primalCost_le`) and truncated `bnSolveTruncated`
   (`bnSolveTruncated_primalCost_le`) on non-vacuous concrete covering rows.
3. Exact `harmonic d` fractional online covering lower bound (`exists_fractional_harmonic_witness`)
   instantiated directly on `bnSolve 3 1 (fun _ => 1)` and at the tight `d = 1` boundary.
4. Online randomized set cover (`onlineSetCoverRound_spec`, `onlineSetCoverRound_log_mul_log`) on
   a concrete 3-set, 2-arrival family.
5. Deterministic tree–hypercube online set cover lower bounds (`card_treeCube`,
   `exists_treeCube_lower_bound`, `exists_binaryTree_setCover_lower_bound`,
   `log_mul_log_le_treeCube_alg`) on a concrete minimal greedy deterministic online algorithm
   (`greedyDetSetCover`) that starts from `∅` and adds at most one set per request.
-/

-- This test module intentionally exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Online.PrimalDualCoveringAndSetCover

open Finset Cslib.Algorithms.Online.PrimalDualCovering

/-! ### 1. Weak LP duality and Buchbinder–Naor covering witnesses -/

example :
    let c : Fin 2 → ℝ := fun _ => 1
    let r₁ : Fin 2 → ℝ := fun j => if j = 0 then 1 else (1 / 2 : ℝ)
    let r₂ : Fin 2 → ℝ := fun j => if j = 0 then (1 / 2 : ℝ) else 1
    let rows : List (Fin 2 → ℝ) := [r₁, r₂]
    let xStar : Fin 2 → ℝ := fun _ => (2 / 3 : ℝ)
    let yStar : Fin rows.length → ℝ := fun _ => (2 / 3 : ℝ)
    dualObj yStar ≤ primalCost c xStar ∧ bnSolve 2 (1 / 2) c [] = fun _ => 0 := by
  intro c r₁ r₂ rows xStar yStar
  have hx : IsPrimalFeasible rows xStar := by
    refine ⟨fun _ => by norm_num [xStar], fun a ha => ?_⟩
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
      simp only [r₁, r₂, xStar, Fin.sum_univ_two] <;> norm_num
  have hy : IsDualFeasible rows c yStar := by
    refine ⟨fun _ => by norm_num [yStar], fun j => ?_⟩
    simp only [rows, List.length_cons, List.length_nil]
    rw [Fin.sum_univ_two]
    fin_cases j <;>
      simp only [r₁, r₂, c, yStar, Fin.val_zero, Fin.val_one,
        List.getElem_cons_zero, List.getElem_cons_succ] <;> norm_num
  exact ⟨dualObj_le_primalCost hx hy, bnSolve_nil 2 (1 / 2) c⟩

example :
    let c : Fin 2 → ℝ := fun _ => 1
    let r₁ : Fin 2 → ℝ := fun j => if j = 0 then 1 else (1 / 2 : ℝ)
    let r₂ : Fin 2 → ℝ := fun j => if j = 0 then (1 / 2 : ℝ) else 1
    let rows : List (Fin 2 → ℝ) := [r₁, r₂]
    let xStar : Fin 2 → ℝ := fun _ => (2 / 3 : ℝ)
    bnSolve 2 (1 / 2) c [r₁] 0 ≤ bnSolve 2 (1 / 2) c rows 0 ∧
    IsPrimalFeasible rows (bnSolve 2 (1 / 2) c rows) ∧
    primalCost c (bnSolve 2 (1 / 2) c rows) ≤
      2 * (Real.exp 1 - 1) * (Real.log ((2 : ℝ) / (1 / 2) + 1) + 1) * primalCost c xStar ∧
    IsPrimalFeasible rows (bnSolveTruncated 2 c rows) ∧
    primalCost c (bnSolveTruncated 2 c rows) ≤
      4 * (Real.exp 1 - 1) * (Real.log (2 * (2 : ℝ) ^ 2 + 1) + 1) * primalCost c xStar := by
  classical
  intro c r₁ r₂ rows xStar
  have hc : ∀ j : Fin 2, 0 < c j := fun _ => zero_lt_one
  have hx : IsPrimalFeasible rows xStar := by
    refine ⟨fun _ => by norm_num [xStar], fun a ha => ?_⟩
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
      simp only [r₁, r₂, xStar, Fin.sum_univ_two] <;> norm_num
  have hvalid : ∀ a ∈ rows, ValidRow 2 (1 / 2) a := by
    intro a ha
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨⟨0, by norm_num [r₁]⟩,
        le_trans (Finset.card_filter_le _ _) (by simp [Finset.card_univ]),
        fun j => by fin_cases j <;> norm_num [r₁],
        fun j _ => by fin_cases j <;> norm_num [r₁]⟩
    · refine ⟨⟨1, by norm_num [r₂]⟩,
        le_trans (Finset.card_filter_le _ _) (by simp [Finset.card_univ]),
        fun j => by fin_cases j <;> norm_num [r₂],
        fun j _ => by fin_cases j <;> norm_num [r₂]⟩
  have hbox_rows : ∀ a ∈ rows, #{j : Fin 2 | 0 < a j} ≤ 2 ∧ ∀ j, 0 ≤ a j ∧ a j ≤ 1 :=
    fun a ha => ⟨(hvalid a ha).2.1, (hvalid a ha).2.2.1⟩
  have hfeas := (bnSolve_feasible_and_dual_bound (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
    hc hvalid).1
  have hcost := bnSolve_primalCost_le (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
    hc hvalid hx
  have hbox := bnSolveTruncated_primalCost_le (by omega : 1 ≤ 2) hc hbox_rows hx
    (fun _ => by norm_num [xStar])
  exact ⟨bnSolve_mono_append hc (by omega : 1 ≤ 2) [r₁] [r₂] 0, hfeas, hcost, hbox.1, hbox.2⟩

example :
    ∃ (rows : List (Fin 3 → ℝ)) (jStar : Fin 3),
      rows.length = 3 ∧ (∀ a ∈ rows, ValidRow 3 1 a ∧ a jStar = 1) ∧
      (harmonic 3 : ℝ) ≤ primalCost (fun _ => 1) (bnSolve 3 1 (fun _ => 1) rows) := by
  let c : Fin 3 → ℝ := fun _ => 1
  have hc : ∀ j : Fin 3, 0 < c j := fun _ => zero_lt_one
  let A : OnlineFractionalSolver 3 :=
    { solve := bnSolve 3 1 c
      nonneg := fun rows j => by
        have h := bnSolve_mono_append (aMin := 1) hc (by omega : 1 ≤ 3) [] rows j
        simpa only [bnSolve_nil, List.nil_append] using h
      mono := fun rows a j =>
        bnSolve_mono_append (aMin := 1) hc (by omega : 1 ≤ 3) rows [a] j
      covers := fun rows a hrows ha => by
        have hall : ∀ b ∈ rows ++ [a], ValidRow 3 1 b := fun b hb => by
          rcases List.mem_append.mp hb with h | h
          · exact hrows b h
          · simp only [List.mem_singleton] at h
            exact h ▸ ha
        exact (bnSolve_feasible_and_dual_bound (by omega : 1 ≤ 3) zero_lt_one hc hall).1.2
          a (List.mem_append_right rows (List.mem_singleton_self a)) }
  exact exists_fractional_harmonic_witness (by omega : 1 ≤ 3) A

/-! ### 2. Online randomized set cover and deterministic tree–hypercube witnesses -/

example :
    let c : Fin 3 → ℝ := fun _ => 1
    let arrivals : List (Finset (Fin 3)) := [{0, 1}, {0, 2}]
    let opt : Finset (Fin 3) := {0}
    (∀ traj ∈ (onlineSetCoverRound 2 2 c arrivals).support,
      ∃ hlen : traj.length = arrivals.length, traj.IsChain (· ⊆ ·) ∧
        ∀ t : Fin arrivals.length,
          (arrivals[t.val] ∩ traj[t.val]'(by rw [hlen]; exact t.isLt)).Nonempty) ∧
    (∑' traj, ((onlineSetCoverRound 2 ⌈Real.log 2⌉₊ c arrivals) traj).toReal *
        integralCost c (traj.getLastD ∅)) ≤
      (2 * (Real.exp 1 - 1) * (Real.log ((2 : ℝ) + 1) + 1) * (⌈Real.log 2⌉₊ : ℝ) + 1) *
        integralCost c opt := by
  have hc : ∀ j : Fin 3, 0 < (fun _ : Fin 3 => (1 : ℝ)) j := fun _ => zero_lt_one
  have harr : ∀ S ∈ ([{0, 1}, {0, 2}] : List (Finset (Fin 3))),
      S.Nonempty ∧ #S ≤ 2 ∧ (S ∩ ({0} : Finset (Fin 3))).Nonempty := by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  exact ⟨(onlineSetCoverRound_spec (r := 2) (by omega : 1 ≤ 2) hc harr).1,
    onlineSetCoverRound_log_mul_log (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) (by decide) hc harr⟩

/-- Decidability of tree–hypercube incidence `treeCubeCovers f e`. -/
private def decTreeCubeCovers {k r : ℕ} (f : TreeCubeSet k r) :
    ∀ e : TreeCubeElem k r, Decidable (treeCubeCovers f e)
  | ⟨_, (_, _)⟩ => inferInstanceAs (Decidable (_ ∧ _))

/-- Canonical covering set for a tree–hypercube element `e = ⟨i, (pref, mask)⟩`: agrees with
`pref` on levels `< i` and picks the least branch `b : Fin r` with `mask b = true` on levels `≥ i`
(or `none` if `mask` is identically `false`). -/
private def treeCubeCanonicalCover {k r : ℕ} : TreeCubeElem k r → Option (TreeCubeSet k r)
  | ⟨i, (pref, mask)⟩ =>
      ((List.finRange r).find? fun b => mask b).map fun b l =>
        if h : l.val < i.val then pref ⟨l.val, h⟩ else b

private theorem treeCubeCanonicalCover_spec {k r : ℕ} (e : TreeCubeElem k r)
    (hcov : ∃ f : TreeCubeSet k r, treeCubeCovers f e) :
    ∃ f : TreeCubeSet k r, treeCubeCanonicalCover e = some f ∧ treeCubeCovers f e := by
  rcases e with ⟨i, pref, mask⟩
  rcases hcov with ⟨f₀, _, hmask₀⟩
  have hne : ((List.finRange r).find? fun b => mask b).isSome := by
    rw [List.find?_isSome]
    exact ⟨f₀ i, List.mem_finRange _, hmask₀⟩
  rcases Option.isSome_iff_exists.mp hne with ⟨b, hb⟩
  have hb_mask : mask b = true := List.find?_some hb
  refine ⟨fun l => if h : l.val < i.val then pref ⟨l.val, h⟩ else b, ?_, ?_, ?_⟩
  · simp only [treeCubeCanonicalCover, hb, Option.map_some]
  · intro j
    simp only [j.isLt, ↓reduceDIte]
  · simp only [lt_self_iff_false, ↓reduceDIte, hb_mask]

/-- One step of the minimal deterministic greedy online set-cover algorithm: keep `acc` when `e` is
already covered, otherwise insert `treeCubeCanonicalCover e` when one exists. -/
private def greedyDetSetCoverStep {k r : ℕ} (acc : Finset (TreeCubeSet k r))
    (e : TreeCubeElem k r) : Finset (TreeCubeSet k r) :=
  letI : ∀ f, Decidable (treeCubeCovers f e) := fun f => decTreeCubeCovers f e
  if ∃ f ∈ acc, treeCubeCovers f e then acc
  else match treeCubeCanonicalCover e with
    | some f => insert f acc
    | none => acc

/-- Minimal deterministic greedy online set-cover algorithm on the `(k, r)` tree–hypercube: starts
from `∅` and inserts at most one canonical covering set per request. -/
private def greedyDetSetCover (k r : ℕ) :
    List (TreeCubeElem k r) → Finset (TreeCubeSet k r) :=
  List.foldl greedyDetSetCoverStep ∅

private theorem greedyDetSetCover_nil (k r : ℕ) :
    greedyDetSetCover k r [] = ∅ := rfl

private theorem greedyDetSetCover_append_singleton (k r : ℕ)
    (reqs : List (TreeCubeElem k r)) (e : TreeCubeElem k r) :
    greedyDetSetCover k r (reqs ++ [e]) =
      greedyDetSetCoverStep (greedyDetSetCover k r reqs) e := by
  simp only [greedyDetSetCover, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem card_greedyDetSetCover_le (k r : ℕ) (reqs : List (TreeCubeElem k r)) :
    #(greedyDetSetCover k r reqs) ≤ reqs.length := by
  induction reqs using List.reverseRecOn with
  | nil =>
    simp only [greedyDetSetCover_nil, Finset.card_empty, List.length_nil, le_refl]
  | append_singleton rs e ih =>
    rw [greedyDetSetCover_append_singleton, List.length_append, List.length_singleton]
    dsimp only [greedyDetSetCoverStep]
    split_ifs
    · exact ih.trans (Nat.le_succ _)
    · cases treeCubeCanonicalCover e with
      | none => exact ih.trans (Nat.le_succ _)
      | some f => exact (Finset.card_insert_le f _).trans (Nat.add_le_add_right ih 1)

private theorem isDetOnlineSetCover_greedyDetSetCover (k r : ℕ) :
    IsDetOnlineSetCover (treeCubeCovers (k := k) (r := r)) (greedyDetSetCover k r) := by
  constructor
  · intro reqs e
    rw [greedyDetSetCover_append_singleton]
    dsimp only [greedyDetSetCoverStep]
    split_ifs
    · exact Finset.Subset.refl _
    · cases treeCubeCanonicalCover e with
      | none => exact Finset.Subset.refl _
      | some f => exact Finset.subset_insert f _
  · intro reqs e hcov
    rw [greedyDetSetCover_append_singleton]
    dsimp only [greedyDetSetCoverStep]
    split_ifs with halready
    · exact halready
    · obtain ⟨f, hf_eq, hf_cov⟩ := treeCubeCanonicalCover_spec e hcov
      rw [hf_eq]
      exact ⟨f, Finset.mem_insert_self f _, hf_cov⟩

example :
    greedyDetSetCover 2 4 [] = ∅ ∧
    (∀ reqs, #(greedyDetSetCover 2 4 reqs) ≤ reqs.length) ∧
    greedyDetSetCover 3 2 [] = ∅ ∧
    (∀ reqs, #(greedyDetSetCover 3 2 reqs) ≤ reqs.length) ∧
    Fintype.card (TreeCubeSet 2 4) = 16 ∧
    Fintype.card (TreeCubeElem 2 4) = 80 ∧
    (∃ (reqs : List (TreeCubeElem 2 4)) (fStar : TreeCubeSet 2 4),
      reqs.Nodup ∧ (∀ e ∈ reqs, treeCubeCovers fStar e) ∧
      6 ≤ #(greedyDetSetCover 2 4 reqs) ∧ 6 ≤ reqs.length) ∧
    (∃ (reqs : List (TreeCubeElem 3 2)) (fStar : TreeCubeSet 3 2),
      (∀ e ∈ reqs, treeCubeCovers fStar e) ∧
      3 ≤ #(greedyDetSetCover 3 2 reqs) ∧ 3 ≤ reqs.length) ∧
    (let m := Fintype.card (TreeCubeSet 2 4)
     let n := Fintype.card (TreeCubeElem 2 4)
     0 < Real.log (Real.log m) + Real.log (Real.log n) ∧
       ∃ (reqs : List (TreeCubeElem 2 4)) (fStar : TreeCubeSet 2 4),
         (∀ e ∈ reqs, treeCubeCovers fStar e) ∧
         Real.log m * Real.log n / (Real.log (Real.log m) + Real.log (Real.log n)) ≤
           6 * (#(greedyDetSetCover 2 4 reqs) : ℝ) ∧
         0 < reqs.length) := by
  have halg24 := isDetOnlineSetCover_greedyDetSetCover 2 4
  have halg32 := isDetOnlineSetCover_greedyDetSetCover 3 2
  have hcard := card_treeCube 2 4
  have hn80 : Fintype.card (TreeCubeElem 2 4) = 80 := by
    rw [hcard.2]
    decide
  have hkr : ((2 : ℕ) : ℝ) * Real.log (4 : ℕ) ≤ (4 : ℕ) := by
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.add_one_le_exp (1 : ℝ)
        have hsq : ((2 : ℝ)) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
        rw [← Real.exp_natCast_mul] at hsq
        norm_num at hsq ⊢
        exact hsq
      have h := Real.log_le_log (by norm_num) h4
      rwa [Real.log_exp] at h
    cast_linarith
  obtain ⟨reqs24, fStar24, hnod24, hcov24, hlb24⟩ :=
    exists_treeCube_lower_bound (by omega) halg24
  obtain ⟨reqs32, fStar32, hcov32, hlb32⟩ :=
    exists_binaryTree_setCover_lower_bound halg32
  obtain ⟨hden, reqsLog, fStarLog, hcovLog, hlbLog⟩ :=
    log_mul_log_le_treeCube_alg (by omega) (by omega) hkr halg24
  have hposLog : 0 < reqsLog.length := by
    have hlogm : 0 < Real.log (Fintype.card (TreeCubeSet 2 4) : ℝ) := by
      rw [hcard.1]
      exact Real.log_pos (by norm_num)
    have hlogn : 0 < Real.log (Fintype.card (TreeCubeElem 2 4) : ℝ) := by
      rw [hn80]
      exact Real.log_pos (by norm_num)
    have hlhs : 0 < Real.log (Fintype.card (TreeCubeSet 2 4) : ℝ) *
        Real.log (Fintype.card (TreeCubeElem 2 4) : ℝ) /
        (Real.log (Real.log (Fintype.card (TreeCubeSet 2 4) : ℝ)) +
          Real.log (Real.log (Fintype.card (TreeCubeElem 2 4) : ℝ))) :=
      div_pos (mul_pos hlogm hlogn) hden
    have hcard_pos : 0 < #(greedyDetSetCover 2 4 reqsLog) := by
      by_contra hzero
      have h0 : #(greedyDetSetCover 2 4 reqsLog) = 0 := Nat.eq_zero_of_not_pos hzero
      rw [h0, Nat.cast_zero, mul_zero] at hlbLog
      linarith
    exact lt_of_lt_of_le hcard_pos (card_greedyDetSetCover_le 2 4 reqsLog)
  refine ⟨greedyDetSetCover_nil 2 4, card_greedyDetSetCover_le 2 4,
    greedyDetSetCover_nil 3 2, card_greedyDetSetCover_le 3 2,
    hcard.1, hn80,
    ⟨reqs24, fStar24, hnod24, hcov24, hlb24, hlb24.trans (card_greedyDetSetCover_le 2 4 reqs24)⟩,
    ⟨reqs32, fStar32, hcov32, hlb32, hlb32.trans (card_greedyDetSetCover_le 3 2 reqs32)⟩,
    hden, reqsLog, fStarLog, hcovLog, hlbLog, hposLog⟩

end CslibFrontierTests.Algorithms.Online.PrimalDualCoveringAndSetCover
