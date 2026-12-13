/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.Rademacher.Classification
public import CslibFrontier.MachineLearning.Rademacher.Dudley.Integral
import CslibFrontier.MachineLearning.PACLearning.Packing
import CslibFrontier.MachineLearning.Rademacher.Generalization
import CslibFrontier.Probability.PMF.ToReal

/-!
# Applications of Dudley's entropy integral: Lipschitz parametric and VC classes

This module combines the continuous Dudley entropy integral of
`CslibFrontier.MachineLearning.Rademacher.Dudley.Integral` with volumetric and combinatorial
covering bounds:

* **Real-valued Lipschitz parametric classes** (`empiricalCoveringNumber_lipschitz_ball_le`,
  `empiricalRademacherComplexity_lipschitz_ball_le`,
  `empiricalRademacherComplexity_lipschitz_ball_le_of_pointwise`,
  `rademacherComplexity_lipschitz_ball_le`, `lipschitz_ball_generalization_bound`): combining
  Dudley's integral with the volumetric closed-ball covering bound `(1 + 2 r / ε) ^ d` of
  `CslibFrontier/Foundations/Analysis/Normed/CoveringNumber.lean` bounds any `L`-Lipschitz
  parameterization `Φ : E → Z → ℝ` on a closed ball of radius `r` in a finite-dimensional real
  normed space `E` of dimension `d` by `16 L r √(d (1 + log 3) / m)` with no `log m` factor.
* **VC empirical `L²(P_m)` covering bound** (`empiricalCoveringNumber_bitClass_le_of_vcDim`): links
  the Hamming-distance packing bound `card_le_div_pow_of_le_hammingDist` of
  `CslibFrontier/MachineLearning/PACLearning/Packing.lean` to `(√8 / ε) ^ (4 d)`.

## Main results

* `Cslib.MachineLearning.empiricalCoveringNumber_lipschitz_ball_le`: empirical covering bound for
  an `L`-Lipschitz parametric family on a ball of radius `r` in a finite-dimensional normed space.
* `Cslib.MachineLearning.empiricalRademacherComplexity_lipschitz_ball_le`: `O(L r √(d / m))`
  empirical Rademacher bound for `L`-Lipschitz parametric classes.
* `Cslib.MachineLearning.empiricalRademacherComplexity_lipschitz_ball_le_of_pointwise`:
  pointwise-Lipschitz specialization of `empiricalRademacherComplexity_lipschitz_ball_le`.
* `Cslib.MachineLearning.rademacherComplexity_lipschitz_ball_le`: population form on finite `Z`.
* `Cslib.MachineLearning.lipschitz_ball_generalization_bound`: high-probability uniform
  generalization bound for bounded `L`-Lipschitz parametric classes.
* `Cslib.MachineLearning.empiricalCoveringNumber_bitClass_le_of_vcDim`: empirical `L²(P_m)`
  covering bound `(√8 / ε) ^ (4 d)` for VC classes via `card_le_div_pow_of_le_hammingDist`.

## References

* [R. M. Dudley, *The sizes of compact subsets of Hilbert space and continuity of Gaussian
  processes*][Dudley1967] (locator unverified)
* [R. Vershynin, *High-Dimensional Probability*][Vershynin2018], Section 8.1 and Theorem 8.3.18
  (locators unverified)
* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Lemma 27.4 (locator unverified)
-/

public section

open Finset MeasureTheory
open scoped BigOperators

namespace Cslib.MachineLearning

open Cslib.BitString Cslib.Metric Cslib.MachineLearning.PACLearning

/-! ### Application 1: Lipschitz parametric classes on finite-dimensional normed spaces -/

section LipschitzParametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Empirical `L²(P_m)` covering bound for an `L`-Lipschitz parametric class**: if
`Θ ⊆ closedBall θ₀ r` and `Φ : E → Z → ℝ` is `L`-Lipschitz in empirical `L²(P_m)` distance, then
`empiricalCoveringNumber (Φ '' Θ) S ε ≤ (1 + 2 L r / ε) ^ dim E` for every `ε > 0`. -/
theorem empiricalCoveringNumber_lipschitz_ball_le {Z : Type*} {m : ℕ} (S : Fin m → Z)
    {Φ : E → Z → ℝ} {θ₀ : E} {r L ε : ℝ} (hr : 0 ≤ r) (hL : 0 < L) (hε : 0 < ε)
    {Θ : Set E} (hΘ : Θ ⊆ Metric.closedBall θ₀ r)
    (hΦ : ∀ θ₁ ∈ Metric.closedBall θ₀ r, ∀ θ₂ ∈ Metric.closedBall θ₀ r,
      dist (empiricalL2Vec S (Φ θ₁)) (empiricalL2Vec S (Φ θ₂)) ≤ L * dist θ₁ θ₂) :
    ((empiricalCoveringNumber (Φ '' Θ) S ε).toNat : ℝ) ≤
      (1 + 2 * (L * r) / ε) ^ Module.finrank ℝ E := by
  have hεL : 0 < ε / L := div_pos hε hL
  have h1 : empiricalCoveringNumber (Φ '' Θ) S ε ≤
      empiricalCoveringNumber (Φ '' Metric.closedBall θ₀ r) S ε :=
    coveringNumber_mono (Set.image_mono (Set.image_mono hΘ)) ε
  have h2 : empiricalCoveringNumber (Φ '' Metric.closedBall θ₀ r) S ε ≤
      internalCoveringNumber (empiricalL2Vec S '' (Φ '' Metric.closedBall θ₀ r)) ε :=
    coveringNumber_le_internalCoveringNumber _ ε
  have h3 : internalCoveringNumber (empiricalL2Vec S '' (Φ '' Metric.closedBall θ₀ r)) ε ≤
      internalCoveringNumber (Metric.closedBall θ₀ r) (ε / L) := by
    have himg : empiricalL2Vec S '' (Φ '' Metric.closedBall θ₀ r) =
        (fun θ => empiricalL2Vec S (Φ θ)) '' Metric.closedBall θ₀ r := by
      ext y
      simp [Set.mem_image]
    have hmul : L * (ε / L) = ε := mul_div_cancel₀ ε hL.ne'
    simpa only [himg, hmul] using internalCoveringNumber_image_le_of_lipschitz hL.le hΦ (ε / L)
  have hlt_ball : internalCoveringNumber (Metric.closedBall θ₀ r) (ε / L) < ⊤ :=
    lt_of_le_of_lt (internalCoveringNumber_le_packingNumber _ hεL.le)
      (packingNumber_closedBall_lt_top θ₀ hr hεL)
  have hnat : (empiricalCoveringNumber (Φ '' Θ) S ε).toNat ≤
      (internalCoveringNumber (Metric.closedBall θ₀ r) (ε / L)).toNat :=
    ENat.toNat_le_toNat ((h1.trans h2).trans h3) hlt_ball.ne
  have hvol := internalCoveringNumber_closedBall_toNat_le θ₀ hr hεL
  calc ((empiricalCoveringNumber (Φ '' Θ) S ε).toNat : ℝ)
      ≤ ((internalCoveringNumber (Metric.closedBall θ₀ r) (ε / L)).toNat : ℝ) :=
        Nat.cast_le.2 hnat
    _ ≤ (1 + 2 * r / (ε / L)) ^ Module.finrank ℝ E := hvol
    _ = (1 + 2 * (L * r) / ε) ^ Module.finrank ℝ E := by
        congr 1
        field_simp

/-- **Empirical Rademacher complexity of an `L`-Lipschitz parametric class** [Vershynin2018,
Section 8.1] (locator unverified). For any finite-dimensional real normed space `E` of dimension
`d`, any parameter set `Θ ⊆ Metric.closedBall θ₀ r` (`0 ≤ r`), and any `L`-Lipschitz
parameterization `Φ : E → Z → ℝ` on `closedBall θ₀ r` (`0 ≤ L`) in the empirical `L²(P_m)` metric,

`empiricalRademacherComplexity (Φ '' Θ) S ≤ 16 L r √(d (1 + log 3) / m)`.

No `log m` factor appears; edge cases (`m = 0`, `L = 0`, `r = 0`, `Θ = ∅`, `d = 0`) are all
included. -/
theorem empiricalRademacherComplexity_lipschitz_ball_le {Z : Type*} {m : ℕ} (S : Fin m → Z)
    {Φ : E → Z → ℝ} {θ₀ : E} {r L : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L)
    {Θ : Set E} (hΘ : Θ ⊆ Metric.closedBall θ₀ r)
    (hΦ : ∀ θ₁ ∈ Metric.closedBall θ₀ r, ∀ θ₂ ∈ Metric.closedBall θ₀ r,
      dist (empiricalL2Vec S (Φ θ₁)) (empiricalL2Vec S (Φ θ₂)) ≤ L * dist θ₁ θ₂) :
    empiricalRademacherComplexity (Φ '' Θ) S ≤
      16 * L * r * Real.sqrt (Module.finrank ℝ E * (1 + Real.log 3) / m) := by
  have hzero_nn : 0 ≤ 16 * L * r * Real.sqrt (Module.finrank ℝ E * (1 + Real.log 3) / m) := by
    positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [empiricalRademacherComplexity_def, rademacherAverage_def, Real.iSup_const_zero]
  rcases Θ.eq_empty_or_nonempty with rfl | ⟨θ₁, hθ₁⟩
  · simpa only [Set.image_empty, empiricalRademacherComplexity_empty] using hzero_nn
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · -- `L = 0`: every `f ∈ Φ '' Θ` equals `Φ θ₁` on `S`, so empirical Rademacher complexity is `0`.
    have hconst (θ : E) (hθ : θ ∈ Θ) (i : Fin m) : Φ θ (S i) = Φ θ₁ (S i) := by
      have hd := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v.ofLp i)
        (dist_le_zero.1 (by simpa using hΦ θ (hΘ hθ) θ₁ (hΘ hθ₁)))
      simpa [empiricalL2Vec, div_left_inj₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hm)).ne'] using hd
    rw [empiricalRademacherComplexity_of_eqOn (Φ θ₁) S]
    · exact hzero_nn
    · rintro _ ⟨θ, hθ, rfl⟩ i
      exact hconst θ hθ i
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · -- `r = 0`: `closedBall θ₀ 0 = {θ₀}`, so `Φ '' Θ` is a singleton `{Φ θ₀}`.
    rw [Metric.closedBall_zero] at hΘ
    rw [(Set.nonempty_of_mem hθ₁).subset_singleton_iff.1 hΘ, Set.image_singleton,
      empiricalRademacherComplexity_singleton]
    simp
  -- General case: `R = L * r > 0`, `C = 3 * L * r`.
  have hR_pos : 0 < L * r := mul_pos hL_pos hr_pos
  have hbound : ∀ f ∈ Φ '' Θ, dist (empiricalL2Vec S f) (empiricalL2Vec S (Φ θ₀)) ≤ L * r := by
    rintro _ ⟨θ, hθ, rfl⟩
    have hθball : θ ∈ Metric.closedBall θ₀ r := hΘ hθ
    exact (hΦ θ hθball θ₀ (Metric.mem_closedBall_self hr)).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 hθball) hL_pos.le)
  have hcov : ∀ ε ∈ Set.Ioc 0 (L * r),
      ((empiricalCoveringNumber (Φ '' Θ) S ε).toNat : ℝ) ≤
        (3 * (L * r) / ε) ^ Module.finrank ℝ E := by
    intro ε hε
    refine (empiricalCoveringNumber_lipschitz_ball_le S hr hL_pos hε.1 hΘ hΦ).trans ?_
    refine pow_le_pow_left₀ (by
      have := hε.1
      positivity) ?_ _
    have h1 : (1 : ℝ) ≤ (L * r) / ε := (one_le_div hε.1).2 hε.2
    linarith [show 3 * (L * r) / ε = (L * r) / ε + 2 * (L * r) / ε by ring]
  have hres := empiricalRademacherComplexity_le_of_polynomial_covering hm S (Φ θ₀)
    hR_pos (by linarith : L * r ≤ 3 * (L * r)) hbound hcov
  have hratio : 3 * (L * r) / (L * r) = 3 := by field_simp
  rw [hratio] at hres
  simpa only [mul_assoc] using hres

/-- Pointwise-Lipschitz corollary: if `|Φ θ₁ z - Φ θ₂ z| ≤ L * dist θ₁ θ₂` for all `z`, then the
empirical `L²(P_m)` hypothesis holds on every sample `S`. -/
theorem empiricalRademacherComplexity_lipschitz_ball_le_of_pointwise {Z : Type*} {m : ℕ}
    (S : Fin m → Z) {Φ : E → Z → ℝ} {θ₀ : E} {r L : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L)
    {Θ : Set E} (hΘ : Θ ⊆ Metric.closedBall θ₀ r)
    (hΦ : ∀ θ₁ ∈ Metric.closedBall θ₀ r, ∀ θ₂ ∈ Metric.closedBall θ₀ r, ∀ z,
      |Φ θ₁ z - Φ θ₂ z| ≤ L * dist θ₁ θ₂) :
    empiricalRademacherComplexity (Φ '' Θ) S ≤
      16 * L * r * Real.sqrt (Module.finrank ℝ E * (1 + Real.log 3) / m) :=
  empiricalRademacherComplexity_lipschitz_ball_le S hr hL hΘ fun θ₁ h₁ θ₂ h₂ =>
    dist_empiricalL2Vec_le_of_abs_sub_le S (mul_nonneg hL dist_nonneg) fun i =>
      hΦ θ₁ h₁ θ₂ h₂ (S i)

/-- **Population Rademacher complexity of an `L`-Lipschitz parametric class** on a finite domain
`Z`. -/
theorem rademacherComplexity_lipschitz_ball_le {Z : Type*} [Fintype Z] (D : PMF Z) (m : ℕ)
    {Φ : E → Z → ℝ} {θ₀ : E} {r L : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L)
    {Θ : Set E} (hΘ : Θ ⊆ Metric.closedBall θ₀ r)
    (hΦ : ∀ θ₁ ∈ Metric.closedBall θ₀ r, ∀ θ₂ ∈ Metric.closedBall θ₀ r, ∀ z,
      |Φ θ₁ z - Φ θ₂ z| ≤ L * dist θ₁ θ₂) :
    rademacherComplexity D (Φ '' Θ) m ≤
      16 * L * r * Real.sqrt (Module.finrank ℝ E * (1 + Real.log 3) / m) :=
  rademacherComplexity_le D fun S =>
    empiricalRademacherComplexity_lipschitz_ball_le_of_pointwise S hr hL hΘ hΦ

/-- **Uniform generalization bound for a bounded `L`-Lipschitz parametric class**: on a finite
domain `Z`, with probability at least `1 - δ` over `m > 0` independent draws from `D`, every
`θ ∈ Θ ⊆ closedBall θ₀ r` satisfies

`E_D (Φ θ) ≤ Ê_S (Φ θ) + 32 L r √(d (1 + log 3) / m) + (b - a) √(log (1 / δ) / (2 m))`. -/
theorem lipschitz_ball_generalization_bound {Z : Type*} [Fintype Z] (D : PMF Z) {m : ℕ}
    (hm : 0 < m) {Φ : E → Z → ℝ} {θ₀ : E} {r L a b : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hab : a < b) {Θ : Set E} (hΘ : Θ ⊆ Metric.closedBall θ₀ r)
    (hIcc : ∀ θ ∈ Θ, ∀ z, Φ θ z ∈ Set.Icc a b)
    (hΦ : ∀ θ₁ ∈ Metric.closedBall θ₀ r, ∀ θ₂ ∈ Metric.closedBall θ₀ r, ∀ z,
      |Φ θ₁ z - Φ θ₂ z| ≤ L * dist θ₁ θ₂)
    {δ : ℝ} (hδ : 0 < δ) :
    ((Probability.PMF.pi fun _ : Fin m => D).toOuterMeasure
      {S | ∃ θ ∈ Θ, 𝔼 i, Φ θ (S i) +
        32 * L * r * Real.sqrt (Module.finrank ℝ E * (1 + Real.log 3) / m) +
        (b - a) * Real.sqrt (Real.log (1 / δ) / (2 * m)) <
          ∑ z, (D z).toReal * Φ θ z}).toReal ≤ δ := by
  have hF : ∀ f ∈ Φ '' Θ, ∀ z, f z ∈ Set.Icc a b := by
    rintro _ ⟨θ, hθ, rfl⟩ z
    exact hIcc θ hθ z
  have hR := rademacherComplexity_lipschitz_ball_le D m hr hL hΘ hΦ
  refine (Probability.PMF.toOuterMeasure_toReal_mono _ ?_).trans
    (rademacherComplexity_generalization_bound D hm hab hF hδ)
  rintro S ⟨θ, hθ, hlt⟩
  exact ⟨Φ θ, ⟨θ, hθ, rfl⟩, by linarith⟩

end LipschitzParametric

/-! ### Application 2: Empirical `L²(P_m)` covering numbers of binary VC classes -/

private theorem packingNumber_bitClass_le_of_vcDim {α : Type*} {C : ConceptClass α Bool}
    {d : ℕ} (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d)
    {m : ℕ} (hm : 0 < m) (S : Fin m → α) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    packingNumber (empiricalL2Vec S '' bitClass C) ε ≤ ⌊(8 / ε ^ 2) ^ (2 * d)⌋₊ := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine packingNumber_le_of_forall_card_le fun P hP hsep => ?_
  have hpick : ∀ v ∈ P, ∃ c ∈ C, empiricalL2Vec S (fun x => bitVal ℝ (c x)) = v := by
    intro v hv
    obtain ⟨f, hf, hfv⟩ := hP v hv
    obtain ⟨c, hc, rfl⟩ := mem_bitClass.1 hf
    exact ⟨c, hc, hfv⟩
  choose! c hcC hcv using hpick
  let toWord : EuclideanSpace ℝ (Fin m) → (Fin m → Bool) := fun v i => c v (S i)
  have hdist_ham (v : EuclideanSpace ℝ (Fin m)) (hv : v ∈ P)
      (w : EuclideanSpace ℝ (Fin m)) (hw : w ∈ P) :
      dist v w ^ 2 = (hammingDist (toWord v) (toWord w) : ℝ) / m := by
    calc dist v w ^ 2
        = (∑ i : Fin m, if toWord v i ≠ toWord w i then (1 : ℝ) else 0) / m := by
          conv_lhs => rw [← hcv v hv, ← hcv w hw]
          rw [dist_sq_empiricalL2Vec hm]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          dsimp only [toWord]
          have hbit (b₁ b₂ : Bool) :
              (bitVal ℝ b₁ - bitVal ℝ b₂) ^ 2 = if b₁ ≠ b₂ then (1 : ℝ) else 0 := by
            cases b₁ <;> cases b₂ <;> norm_num [bitVal]
          exact hbit _ _
      _ = (hammingDist (toWord v) (toWord w) : ℝ) / m := by
          rw [sum_boole]
          rfl
  have hinj : Set.InjOn toWord (P : Set (EuclideanSpace ℝ (Fin m))) := fun v hv w hw hvw => by
    simpa [hvw] using hdist_ham v hv w hw
  let Q : Finset (Fin m → Bool) := P.image toWord
  have hQC : ∀ u ∈ Q, u ∈ restriction C S := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    exact mem_restriction.2 ⟨c v, hcC v hv, fun _ => rfl⟩
  have hQsep : ∀ u ∈ Q, ∀ u' ∈ Q, u ≠ u' → ε ^ 2 * m ≤ hammingDist u u' := by
    intro u hu u' hu' hne
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hu'
    have hd : ε ^ 2 < dist v w ^ 2 := by
      gcongr
      exact hsep v hv w hw fun h => hne (congrArg toWord h)
    rw [hdist_ham v hv w hw, lt_div_iff₀ hm_pos] at hd
    exact hd.le
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
  exact_mod_cast Nat.le_floor <| by
    rw [← card_image_of_injOn hinj]
    exact card_le_div_pow_of_le_hammingDist hC hQC hε2_pos hε2_le1 hQsep

/-- **Empirical `L²(P_m)` covering bound for a binary VC class** [Vershynin2018, Theorem 8.3.18]
(locator unverified): if every set shattered by `C` has at most `d` points, then for every sample
`S : Fin m → α` and every `0 < ε ≤ 1`,

`empiricalCoveringNumber (bitClass C) S ε ≤ (√8 / ε) ^ (4 * d)`.

Directly lifts the Hamming-distance packing bound `card_le_div_pow_of_le_hammingDist`. -/
theorem empiricalCoveringNumber_bitClass_le_of_vcDim {α : Type*} {C : ConceptClass α Bool}
    {d : ℕ} (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d)
    {m : ℕ} (S : Fin m → α) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((empiricalCoveringNumber (bitClass C) S ε).toNat : ℝ) ≤
      (Real.sqrt 8 / ε) ^ (4 * d) := by
  classical
  have hone_le : (1 : ℝ) ≤ (Real.sqrt 8 / ε) ^ (4 * d) :=
    one_le_pow₀ ((one_le_div hε).2 (hε1.trans (Real.one_le_sqrt.2 (by norm_num))))
  have hpow_eq : (Real.sqrt 8 / ε) ^ (4 * d) = (8 / ε ^ 2) ^ (2 * d) := by
    rw [show 4 * d = 2 * (2 * d) by ring, pow_mul, div_pow, Real.sq_sqrt (by norm_num)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hle1 : empiricalCoveringNumber (bitClass C) S ε ≤ 1 :=
      coveringNumber_le_one_of_subset_closedBall (x₀ := 0) fun v _ => by
        have hv : v = 0 := by
          ext i
          exact i.elim0
        simpa [hv] using hε.le
    exact (Nat.cast_le.2 (ENat.toNat_le_of_le_natCast (n := 1) (by simpa using hle1))).trans
      (by simpa using hone_le)
  have hcov_le : empiricalCoveringNumber (bitClass C) S ε ≤ ⌊(8 / ε ^ 2) ^ (2 * d)⌋₊ :=
    (coveringNumber_le_internalCoveringNumber _ ε).trans
      ((internalCoveringNumber_le_packingNumber _ hε.le).trans
        (packingNumber_bitClass_le_of_vcDim hC hm S hε hε1))
  rw [hpow_eq]
  exact (Nat.cast_le.2 (ENat.toNat_le_of_le_natCast hcov_le)).trans (Nat.floor_le (by positivity))

end Cslib.MachineLearning
