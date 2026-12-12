/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.LoopExit
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformSubset

/-!
# Uniform Rejection-Sampling Loop Exit Law

This module proves `Cslib.Probability.PMF.loopExit_map_eq_uniformOfFinset`: when a loop over an
arbitrary state type `β` with guard `cond : β → Prop` repeatedly resamples a projection `f : β → α`
uniformly over a finite type `α` and exits iff `f y ∈ E` for a nonempty target subset
`E : Finset α`, the exit state distribution `Cslib.Probability.PMF.loopExit cond μ_body x` mapped
under `f` is the exact conditional uniform distribution `PMF.uniformOfFinset E`.

## Main results

* `Cslib.Probability.PMF.loopExit_map_eq_uniformOfFinset`: exact conditional-uniform exit law
  under `f` for a uniform rejection-sampling loop.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

private noncomputable def exitMass {β α : Type*} [DecidableEq α]
    (cond : β → Prop) (μ_body : β → PMF β) (f : β → α)
    (K : ℕ) (x : β) (θ : α) : ℝ≥0∞ :=
  ∑' y : β,
    if θ = f y then Set.indicator {w | ¬cond w} (loopIter cond μ_body K x) y else 0

private noncomputable def exitWeightSeq (α : Type*) [Fintype α] [Nonempty α] (E : Finset α) :
    ℕ → ℝ≥0∞
  | 0 => 0
  | K + 1 =>
    (Fintype.card α : ℝ≥0∞)⁻¹ +
      (PMF.uniformOfFintype α).toOuterMeasure {θ : α | θ ∉ E} * exitWeightSeq α E K

private theorem exitMass_zero_of_holds {β α : Type*} [DecidableEq α]
    {cond : β → Prop} {μ_body : β → PMF β} {f : β → α}
    {x : β} (hcx : cond x) (θ : α) :
    exitMass cond μ_body f 0 x θ = 0 := by
  unfold exitMass
  refine tsum_eq_zero_iff.mpr fun y => ?_
  rw [loopIter_zero]
  rcases eq_or_ne y x with rfl | hyx
  · simp [Set.indicator_of_notMem (show y ∉ {w | ¬cond w} from fun h => h hcx)]
  · simp [PMF.pure_apply, hyx]

private theorem exitMass_of_not_holds {β α : Type*} [DecidableEq α]
    {cond : β → Prop} {μ_body : β → PMF β} {f : β → α}
    {x : β} (hnc : ¬cond x) (K : ℕ) (θ : α) :
    exitMass cond μ_body f K x θ = if θ = f x then 1 else 0 := by
  unfold exitMass
  rw [loopIter_of_not_holds hnc, tsum_eq_single x (fun _ hyx => by simp [PMF.pure_apply, hyx])]
  simp [Set.indicator_of_mem (show x ∈ {w | ¬cond w} from hnc)]

private theorem exitMass_succ_of_holds {β α : Type*} [DecidableEq α]
    {cond : β → Prop} {μ_body : β → PMF β} {f : β → α}
    {x : β} (hcx : cond x) (K : ℕ) (θ : α) :
    exitMass cond μ_body f (K + 1) x θ =
      ∑' z : β, μ_body x z * exitMass cond μ_body f K z θ := by
  unfold exitMass
  have hstep : ∀ y : β,
      (if θ = f y then
        Set.indicator {w | ¬cond w} (loopIter cond μ_body (K + 1) x) y else 0) =
      ∑' z : β,
        μ_body x z *
          (if θ = f y then
            Set.indicator {w | ¬cond w} (loopIter cond μ_body K z) y else 0) := by
    intro y
    rw [loopIter_succ, loopStep_of_holds hcx]
    by_cases hθ : θ = f y
    · by_cases hy : y ∈ {w | ¬cond w} <;>
        simp [hθ, hy, Set.indicator_of_mem, Set.indicator_of_notMem, PMF.bind_apply]
    · simp [hθ]
  simp_rw [hstep, ← ENNReal.tsum_mul_left]
  exact tsum_comm

private theorem exitMass_eq_ite_exitWeightSeq {β α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {cond : β → Prop} {I Q : β → Prop} {μ_body : β → PMF β}
    {f : β → α} {E : Finset α}
    (hinv : ∀ z, I z → cond z →
      ∀ y ∈ (μ_body z).support, LoopStateInv cond I Q y ∧ (¬cond y ↔ f y ∈ E))
    (hlaw : ∀ z, I z → cond z → (μ_body z).map f = PMF.uniformOfFintype α)
    (K : ℕ) {x : β} (hIx : I x) (hcx : cond x) (θ : α) :
    exitMass cond μ_body f K x θ = if θ ∈ E then exitWeightSeq α E K else 0 := by
  induction K generalizing x with
  | zero =>
    rw [exitMass_zero_of_holds hcx, exitWeightSeq]
    split_ifs <;> rfl
  | succ K ih =>
    rw [exitMass_succ_of_holds hcx]
    by_cases hθ : θ ∈ E
    · simp only [hθ, ↓reduceIte, exitWeightSeq]
      have hterm : ∀ z : β,
          μ_body x z * exitMass cond μ_body f K z θ =
            (if θ = f z then μ_body x z else 0) +
              ({w : β | f w ∉ E}.indicator (μ_body x) z) * exitWeightSeq α E K := by
        intro z
        by_cases hz : z ∈ (μ_body x).support
        · obtain ⟨hloop_z, hiff_z⟩ := hinv x hIx hcx z hz
          rcases hloop_z with ⟨hcz, hIz⟩ | ⟨hncz, _⟩
          · have hfz_not : f z ∉ E := fun h => (hiff_z.mpr h) hcz
            rw [ih hIz hcz, Set.indicator_of_mem (show z ∈ {w : β | f w ∉ E} from hfz_not)]
            simp [hθ, show θ ≠ f z from fun h => hfz_not (h ▸ hθ)]
          · have hfz_in : f z ∈ E := hiff_z.mp hncz
            have hnot_in : z ∉ {w : β | f w ∉ E} := fun h => h hfz_in
            rw [exitMass_of_not_holds hncz, Set.indicator_of_notMem hnot_in, zero_mul, add_zero]
            split_ifs <;> simp
        · simp [Set.indicator_apply, (PMF.apply_eq_zero_iff _ _).mpr hz]
      simp_rw [hterm]
      rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
        ENNReal.tsum_mul_right]
      have h1 : (∑' z : β, if θ = f z then μ_body x z else 0) =
          (Fintype.card α : ℝ≥0∞)⁻¹ := by
        have hmap := congrArg (fun p : PMF α => p θ) (hlaw x hIx hcx)
        rw [PMF.map_apply, PMF.uniformOfFintype_apply] at hmap
        rw [← hmap]
        congr 1
        ext z
        split_ifs <;> rfl
      have h2 : (∑' z : β, {w : β | f w ∉ E}.indicator (μ_body x) z) =
          (PMF.uniformOfFintype α).toOuterMeasure {θ' : α | θ' ∉ E} := by
        rw [← PMF.toOuterMeasure_apply, ← hlaw x hIx hcx, PMF.toOuterMeasure_map_apply]
        rfl
      rw [h1, h2]
    · simp only [hθ, ↓reduceIte]
      refine tsum_eq_zero_iff.mpr fun z => ?_
      by_cases hz : z ∈ (μ_body x).support
      · obtain ⟨hloop_z, hiff_z⟩ := hinv x hIx hcx z hz
        rcases hloop_z with ⟨hcz, hIz⟩ | ⟨hncz, _⟩
        · rw [ih hIz hcz]
          simp [hθ]
        · rw [exitMass_of_not_holds hncz]
          simp [show θ ≠ f z from fun h => hθ (h ▸ hiff_z.mp hncz)]
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hz, zero_mul]

/-- If each active iteration of a loop with guard `cond : β → Prop` samples `f y` uniformly from a
finite type `α` and exits iff `f y ∈ E` for a nonempty target subset `E : Finset α`, then the loop
exit distribution `Cslib.Probability.PMF.loopExit cond μ_body x` mapped under `f` equals
`PMF.uniformOfFinset E hE`. -/
theorem loopExit_map_eq_uniformOfFinset {β α : Type*} [Fintype α]
    [Nonempty α] {cond : β → Prop} {I Q : β → Prop} {μ_body : β → PMF β}
    {f : β → α} {E : Finset α} (hE : E.Nonempty)
    (hinv : ∀ z, I z → cond z →
      ∀ y ∈ (μ_body z).support, LoopStateInv cond I Q y ∧ (¬cond y ↔ f y ∈ E))
    (hlaw : ∀ z, I z → cond z → (μ_body z).map f = PMF.uniformOfFintype α)
    {x : β} (hIx : I x) (hcx : cond x) :
    (loopExit cond μ_body x).map f = PMF.uniformOfFinset E hE := by
  classical
  have ⟨e, he⟩ := hE
  have hp_pos : (0 : ℝ≥0∞) < (Fintype.card α : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hp_exit : ∀ z, I z → cond z →
      (Fintype.card α : ℝ≥0∞)⁻¹ ≤ (μ_body z).toOuterMeasure {y | ¬cond y} := fun z hIz hcz => by
    simpa only [hlaw z hIz hcz, PMF.uniformOfFintype_apply] using
      map_apply_le_toOuterMeasure (μ_body z) f e fun y hy hfe =>
        (hinv z hIz hcz y hy).2.mpr (hfe ▸ he)
  refine pmf_eq_uniformOfFinset_of_ite_const hE (c := ⨆ K : ℕ, exitWeightSeq α E K) fun θ => ?_
  rw [PMF.map_apply]
  have hpoint : ∀ y : β,
      (if θ = f y then loopExit cond μ_body x y else 0) =
      ⨆ K : ℕ,
        if θ = f y then
          Set.indicator {w | ¬cond w} (loopIter cond μ_body K x) y
        else 0 := by
    intro y
    split_ifs
    · exact loopExit_apply_of_hasSum (hasSum_loopExitDensity hp_pos
        (fun z hz hcz y hy => (hinv z hz hcz y hy).1) hp_exit (Or.inl ⟨hcx, hIx⟩)) y
    · simp
  simp_rw [hpoint]
  rw [ENNReal.tsum_iSup_of_monotone]
  · change (⨆ K : ℕ, exitMass cond μ_body f K x θ) = _
    simp_rw [exitMass_eq_ite_exitWeightSeq hinv hlaw _ hIx hcx θ]
    by_cases hθ : θ ∈ E <;> simp [hθ]
  · intro y K₁ K₂ hK
    split_ifs
    exacts [loopIter_indicator_mono cond μ_body x y hK, le_rfl]

end Cslib.Probability.PMF
