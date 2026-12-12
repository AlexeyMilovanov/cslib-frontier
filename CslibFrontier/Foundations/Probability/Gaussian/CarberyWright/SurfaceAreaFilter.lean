/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.CarberyWright.GaussianDecoupling
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.Probability.Gaussian.CarberyWright.CircleVariation
import CslibFrontier.Foundations.Probability.Gaussian.CarberyWright.PolynomialPoincare
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.PiLinear
import CslibFrontier.Foundations.Probability.Gaussian.PolynomialDense
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Filtered Gaussian surface-area integral and periodic Sobolev filter

This module combines the 1D circle variation bound (`CircleVariation`), the Gaussian decoupling
lower bound (`GaussianDecoupling`), and the multivariate Gaussian Poincaré inequality
(`PolynomialPoincare`) to establish the star surface-area estimate at the heart of the
rotation-induction proof of Carbery–Wright anticoncentration
([CarberyWright2001]; [O'Donnell, §11.6][ODonnell2014]):

1. **Filtered surface-area bound (`filtered_surface_area_lintegral`):** for any measurable circle
   filter `φ(x, y)` that is at least `1` whenever the great circle `θ ↦ rotU θ x y` enters the
   ball `{‖P‖₂ ≤ ε}`,
   `∫⁻ x, 1_{‖P(x)‖₂ ≤ ε} ‖DP(x)‖_F dγₙ ≤ (4 d ε) ∫⁻ (x, y), φ(x, y) d(γₙ × γₙ)`.
2. **Periodic Sobolev filter (`le_sobolevFilter`, `lintegral_sobolevFilter_le`):** for a
   variance-dominated centered family `Q` (`∑ E[Q_j²] ≤ E[‖DQ‖_F²]`), the 1D Sobolev norm along
   great circles uniformly dominates `‖Q(rotU θ x y)‖₂²` and integrates to at most
   `(25 / 4) √(Var[Q] · E[‖DQ‖_F²])`.
3. **Combined star surface-area estimate (`surface_area_star`):** splitting on whether the total
   variance `v = ∑ Var[P_j]` is at least `144 / 1369` (trivial filter `φ = 1`) or smaller (Sobolev
   filter on the centered polynomial `Q = P - E[P]`), every normalized degree-`d` polynomial family
   `P` with `ε ≤ 1 / 12` satisfies
   `∫⁻ x, 1_{‖P(x)‖₂ ≤ ε} ‖DP(x)‖_F dγₙ ≤ 13 d √E[‖DP‖_F²] ε`.

## Main definitions

* `ProbabilityTheory.CarberyWright.frobDPSq`: squared Frobenius norm `∑ j, ∑ i, (∂ᵢ P_j)(x)²` of
  the Jacobian of `P : Fin m → MvPolynomial (Fin n) ℝ`.
* `ProbabilityTheory.CarberyWright.NormalizedVecPoly`: `Prop`-valued specification bundling
  degree `≤ d`, unit mean squared norm `E[‖P‖₂²] = 1`, and positive total variance `∑ Var[P_j] > 0`.

## Main results

* `ProbabilityTheory.CarberyWright.continuous_frobDPSq_comp`: continuity of the Jacobian Frobenius
  norm composed with a continuous map.
* `ProbabilityTheory.CarberyWright.sum_var_le_integral_frobDPSq`: vector Gaussian Poincaré bound
  `∑ Var[P_j] ≤ E[‖DP‖_F²]`.
* `ProbabilityTheory.CarberyWright.surface_area_star`: the combined star surface-area estimate
  `≤ 13 d √E[‖DP‖_F²] ε` for normalized vector polynomials.

## Implementation notes

* `NormalizedVecPoly` captures the three-hypothesis bundle shared by `surface_area_star` and the
  degree-induction steps in `CarberyWright.Anticoncentration`.
* `two_mul_sub_le_circle_variation` factors out the standalone 1D periodic Sobolev inequality
  `2 (g θ - g φ) ≤ ∫_0^{2π} |g'|`, keeping `le_sobolevFilter` short and readable.
* Multi-factor measurability and continuity statements use `Function.uncurry` and pattern matching
  rather than nested positional projection chains.

## References

* [A. Carbery and J. Wright, *Distributional and $L^q$ Norm Inequalities for Polynomials over
  Convex Bodies in $\mathbb{R}^n$*, *Math. Res. Lett.* 8(3):233–248, 2001][CarberyWright2001]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Section 11.6.
-/

public section

namespace ProbabilityTheory.CarberyWright

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal NNReal

noncomputable section

/-! ### Jacobian Frobenius norm, Sobolev filter, and regularity -/

section DefinitionsAndRegularity

variable {n m : ℕ}

/-- Squared Frobenius norm `∑ j, ∑ i, (∂ᵢ P_j)(x)²` of the Jacobian of `P` at `x`. -/
def frobDPSq (P : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin m, ∑ i : Fin n, (MvPolynomial.eval x (MvPolynomial.pderiv i (P j))) ^ 2

/-- Unfolding equation for `frobDPSq` under the module system. -/
theorem frobDPSq_def (P : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    frobDPSq P x =
      ∑ j : Fin m, ∑ i : Fin n, (MvPolynomial.eval x (MvPolynomial.pderiv i (P j))) ^ 2 := by
  rfl

private def adjMulDP (P : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (z : Fin m → ℝ) :
    Fin n → ℝ :=
  fun i => ∑ j : Fin m, MvPolynomial.eval x (MvPolynomial.pderiv i (P j)) * z j

private def wVec (Q : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i =>
    ∑ j : Fin m, MvPolynomial.eval x (Q j) * MvPolynomial.eval x (MvPolynomial.pderiv i (Q j))

private def sobolevFilter (Q : Fin m → MvPolynomial (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ :=
  (2 * π)⁻¹ * (∫ s in (0 : ℝ)..(2 * π), ∑ j : Fin m, MvPolynomial.eval (rotU s x y) (Q j) ^ 2) +
    ∫ s in (0 : ℝ)..(2 * π), |wVec Q (rotU s x y) ⬝ᵥ rotV s x y|

@[fun_prop]
private theorem continuous_mvEval_comp {X : Type*} [TopologicalSpace X]
    {f : X → Fin n → ℝ} (hf : Continuous f) (q : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x => MvPolynomial.eval (f x) q) :=
  (MvPolynomial.continuous_eval q).comp hf

@[fun_prop]
private theorem continuous_wVec_comp {X : Type*} [TopologicalSpace X]
    {f : X → Fin n → ℝ} (hf : Continuous f) (Q : Fin m → MvPolynomial (Fin n) ℝ) (i : Fin n) :
    Continuous (fun x => wVec Q (f x) i) := by
  dsimp only [wVec]
  exact continuous_finsetSum Finset.univ fun j _ =>
    (continuous_mvEval_comp hf (Q j)).mul (continuous_mvEval_comp hf (MvPolynomial.pderiv i (Q j)))

/-- Composition of `frobDPSq P` with a continuous map is continuous. -/
@[fun_prop]
theorem continuous_frobDPSq_comp {X : Type*} [TopologicalSpace X]
    {f : X → Fin n → ℝ} (hf : Continuous f) (P : Fin m → MvPolynomial (Fin n) ℝ) :
    Continuous (fun x => frobDPSq P (f x)) := by
  dsimp only [frobDPSq]
  exact continuous_finsetSum Finset.univ fun j _ =>
    continuous_finsetSum Finset.univ fun i _ =>
      (continuous_mvEval_comp hf (MvPolynomial.pderiv i (P j))).pow 2

end DefinitionsAndRegularity

/-! ### Filtered Gaussian surface-area integral bound -/

section FilteredSurfaceArea

variable {n m : ℕ}

private theorem lintegral_abs_dotProduct_eq (a : Fin n → ℝ) :
    ∫⁻ y : Fin n → ℝ, ENNReal.ofReal |a ⬝ᵥ y| ∂gaussMeasure n =
      ENNReal.ofReal (√(2 / π) * √(∑ i : Fin n, a i ^ 2)) := by
  have hint : Integrable (fun y : Fin n → ℝ => |a ⬝ᵥ y|) (gaussMeasure n) :=
    (integrable_dotProduct_pi_gaussianReal (fun _ => 0) (fun _ => 1) a).norm
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => abs_nonneg _)]
  congr 1
  have hmap := pi_gaussianReal_map_dotProduct_eq_map_const_mul a
  have h1 : ∫ y : Fin n → ℝ, |a ⬝ᵥ y| ∂gaussMeasure n =
      ∫ t : ℝ, |√(a ⬝ᵥ a) * t| ∂gaussianReal 0 1 := by
    have hL : ∫ y : Fin n → ℝ, |a ⬝ᵥ y| ∂gaussMeasure n =
        ∫ s : ℝ, |s| ∂(gaussMeasure n).map (a ⬝ᵥ ·) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    rw [hL, hmap, integral_map (by fun_prop) (by fun_prop)]
  rw [h1]
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), integral_const_mul,
    ProbabilityTheory.integral_abs_gaussianReal]
  rw [mul_comm]
  congr 2
  simp [dotProduct, sq]

private def surfaceIntegrand (P : Fin m → MvPolynomial (Fin n) ℝ) (ε : ℝ)
    (xy : (Fin n → ℝ) × (Fin n → ℝ)) (z : Fin m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (if √(∑ j : Fin m, MvPolynomial.eval xy.1 (P j) ^ 2) ≤ ε ∧
        |∑ j : Fin m, z j * MvPolynomial.eval xy.1 (P j)| ≤ ε
     then |∑ j : Fin m, z j * ∑ i : Fin n,
        MvPolynomial.eval xy.1 (MvPolynomial.pderiv i (P j)) * xy.2 i|
     else 0)

private theorem measurable_surfaceIntegrand (P : Fin m → MvPolynomial (Fin n) ℝ) (ε : ℝ) :
    Measurable (Function.uncurry (surfaceIntegrand P ε)) := by
  have hx : Continuous (Prod.fst ∘ Prod.fst :
      ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ) → Fin n → ℝ) :=
    continuous_fst.comp continuous_fst
  have hy : Continuous (Prod.snd ∘ Prod.fst :
      ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ) → Fin n → ℝ) :=
    continuous_snd.comp continuous_fst
  have hnorm : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ) =>
      √(∑ j : Fin m, MvPolynomial.eval ((Prod.fst ∘ Prod.fst) p) (P j) ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun j _ =>
      (continuous_mvEval_comp hx (P j)).pow 2)
  have hdot : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ) =>
      |∑ j : Fin m, p.2 j * MvPolynomial.eval ((Prod.fst ∘ Prod.fst) p) (P j)|) :=
    continuous_abs.comp (continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).comp continuous_snd).mul (continuous_mvEval_comp hx (P j)))
  have hval : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ) =>
      |∑ j : Fin m, p.2 j * ∑ i : Fin n,
        MvPolynomial.eval ((Prod.fst ∘ Prod.fst) p) (MvPolynomial.pderiv i (P j)) *
          (Prod.snd ∘ Prod.fst) p i|) :=
    continuous_abs.comp (continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).comp continuous_snd).mul
        (continuous_finsetSum Finset.univ fun i _ =>
          (continuous_mvEval_comp hx (MvPolynomial.pderiv i (P j))).mul
            ((continuous_apply i).comp hy)))
  have hS : MeasurableSet {p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ) |
      √(∑ j : Fin m, MvPolynomial.eval ((Prod.fst ∘ Prod.fst) p) (P j) ^ 2) ≤ ε ∧
        |∑ j : Fin m, p.2 j * MvPolynomial.eval ((Prod.fst ∘ Prod.fst) p) (P j)| ≤ ε} :=
    (isClosed_le hnorm continuous_const).measurableSet.inter
      (isClosed_le hdot continuous_const).measurableSet
  exact ENNReal.measurable_ofReal.comp (Measurable.ite hS hval.measurable measurable_const)

private theorem filtered_surface_area_inner_x (P : Fin m → MvPolynomial (Fin n) ℝ)
    {ε : ℝ} (x : Fin n → ℝ) :
    (if √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤ ε
        then ENNReal.ofReal √(frobDPSq P x) else 0) ≤
      ENNReal.ofReal (2 * π) *
        ∫⁻ z, ∫⁻ y, surfaceIntegrand P ε (x, y) z ∂gaussMeasure n ∂gaussMeasure m := by
  by_cases hx : √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤ ε
  · rw [ite_eq_left hx]
    let v : Fin m → ℝ := fun j => MvPolynomial.eval x (P j)
    let A : Fin n → Fin m → ℝ := fun i j => MvPolynomial.eval x (MvPolynomial.pderiv i (P j))
    have hzslice : Measurable (fun z : Fin m → ℝ => ENNReal.ofReal
        (if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0)) := by
      refine ENNReal.measurable_ofReal.comp (Measurable.ite
        (isClosed_le (continuous_abs.comp (continuous_finsetSum Finset.univ fun j _ =>
          continuous_const.mul (continuous_apply j))) continuous_const).measurableSet
        (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ =>
          (continuous_finsetSum Finset.univ fun j _ =>
            continuous_const.mul (continuous_apply j)).pow 2)).measurable measurable_const)
    -- Integrate out `y ~ N(0, Iₙ)` first using `E_y[|a ⬝ᵥ y|] = √(2 / π) ‖a‖₂`.
    have hdot_y (z : Fin m → ℝ) :
        ∫⁻ y, surfaceIntegrand P ε (x, y) z ∂gaussMeasure n = ENNReal.ofReal (√(2 / π)) *
          ENNReal.ofReal (if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0) := by
      have hvz : |∑ j : Fin m, z j * MvPolynomial.eval x (P j)| = |v ⬝ᵥ z| := by
        congr 1
        simp [v, dotProduct, mul_comm]
      have hGy (y : Fin n → ℝ) : surfaceIntegrand P ε (x, y) z =
          if |v ⬝ᵥ z| ≤ ε then ENNReal.ofReal |adjMulDP P x z ⬝ᵥ y| else 0 := by
        dsimp only [surfaceIntegrand]
        rw [hvz]
        by_cases hz : |v ⬝ᵥ z| ≤ ε
        · simp only [hx, hz, and_self, ↓reduceIte]
          congr 2
          sum_ring [adjMulDP, dotProduct]
        · simp [hx, hz]
      simp_rw [hGy]
      by_cases hz : |v ⬝ᵥ z| ≤ ε
      · simp only [hz, ↓reduceIte]
        rw [lintegral_abs_dotProduct_eq (adjMulDP P x z), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
      · simp [hz]
    simp_rw [hdot_y]
    -- Apply Gaussian decoupling in `z ~ N(0, Iₘ)` since `‖v‖₂ ≤ ε`.
    have hL3 := gaussianDecoupling_lb v A hx
    have hL3_lin :
        ENNReal.ofReal ((√(2 / π) / 4) * √(∑ i : Fin n, ∑ j : Fin m, A i j ^ 2)) ≤
          ∫⁻ z, ENNReal.ofReal (if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0)
            ∂gaussMeasure m := by
      rw [← ofReal_integral_eq_lintegral_ofReal hL3.integrable
        (ae_of_all _ fun z => by
          dsimp only
          split_ifs <;> positivity)]
      exact ENNReal.ofReal_le_ofReal hL3.lower_le
    have hconst : (2 * π) * (√(2 / π) * (√(2 / π) / 4)) = 1 := by
      have hmul : √(2 / π) * √(2 / π) = 2 / π := Real.mul_self_sqrt (by positivity)
      calc (2 * π) * (√(2 / π) * (√(2 / π) / 4)) = (2 * π) * ((√(2 / π) * √(2 / π)) / 4) := by ring
        _ = (2 * π) * ((2 / π) / 4) := by rw [hmul]
        _ = 1 := by
            field_simp
            norm_num
    have hfrob : √(frobDPSq P x) = √(∑ i : Fin n, ∑ j : Fin m, A i j ^ 2) := by
      congr 1
      exact Finset.sum_comm
    calc ENNReal.ofReal √(frobDPSq P x)
        = ENNReal.ofReal (2 * π) * (ENNReal.ofReal √(2 / π) *
            ENNReal.ofReal ((√(2 / π) / 4) * √(∑ i : Fin n, ∑ j : Fin m, A i j ^ 2))) := by
          rw [← hfrob, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc √(frobDPSq P x) = ((2 * π) * (√(2 / π) * (√(2 / π) / 4))) * √(frobDPSq P x) := by
                rw [hconst, one_mul]
            _ = (2 * π) * (√(2 / π) * ((√(2 / π) / 4) * √(frobDPSq P x))) := by ring
      _ ≤ ENNReal.ofReal (2 * π) * (ENNReal.ofReal √(2 / π) * ∫⁻ z, ENNReal.ofReal
            (if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0) ∂gaussMeasure m) := by
          gcongr
      _ = ENNReal.ofReal (2 * π) * ∫⁻ z, ENNReal.ofReal √(2 / π) * ENNReal.ofReal
            (if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0) ∂gaussMeasure m := by
          rw [lintegral_const_mul _ hzslice]
  · rw [ite_eq_right hx]
    exact zero_le

private theorem lintegral_triple_swap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ρ] {F : α → β → γ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry fun p : α × β => F p.1 p.2)) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, F a b c ∂ρ ∂ν ∂μ = ∫⁻ c, ∫⁻ b, ∫⁻ a, F a b c ∂μ ∂ν ∂ρ := by
  have h1 (a : α) : ∫⁻ b, ∫⁻ c, F a b c ∂ρ ∂ν = ∫⁻ c, ∫⁻ b, F a b c ∂ν ∂ρ := by
    have hm : Measurable (Function.uncurry fun b c => F a b c) :=
      hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact lintegral_lintegral_swap hm.aemeasurable
  simp_rw [h1]
  have h2m : Measurable (Function.uncurry fun a c => ∫⁻ b, F a b c ∂ν) := by
    have hm : Measurable ((fun ⟨⟨a, c⟩, b⟩ =>
        (Function.uncurry fun q : α × β => F q.1 q.2) ((a, b), c)) : (α × γ) × β → ℝ≥0∞) :=
      hF.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
    exact hm.lintegral_prod_right'
  rw [lintegral_lintegral_swap h2m.aemeasurable]
  refine lintegral_congr fun c => ?_
  have hm : Measurable (Function.uncurry fun a b => F a b c) :=
    hF.comp (measurable_id.prodMk measurable_const)
  exact lintegral_lintegral_swap hm.aemeasurable

private def rotSurfaceIntegrand (P : Fin m → MvPolynomial (Fin n) ℝ) (ε : ℝ)
    (xy : (Fin n → ℝ) × (Fin n → ℝ)) (z : Fin m → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  surfaceIntegrand P ε (rotU θ xy.1 xy.2, rotV θ xy.1 xy.2) z

private theorem measurable_rotSurfaceIntegrand (P : Fin m → MvPolynomial (Fin n) ℝ) (ε : ℝ) :
    Measurable (Function.uncurry fun (p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ)) =>
      rotSurfaceIntegrand P ε p.1 p.2) := by
  have hπx : Continuous ((fun ⟨⟨⟨x, _⟩, _⟩, _⟩ => x) :
      (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ)) × ℝ → Fin n → ℝ) :=
    continuous_fst.comp (continuous_fst.comp continuous_fst)
  have hπy : Continuous ((fun ⟨⟨⟨_, y⟩, _⟩, _⟩ => y) :
      (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ)) × ℝ → Fin n → ℝ) :=
    continuous_snd.comp (continuous_fst.comp continuous_fst)
  have hR : Continuous ((fun ⟨⟨⟨x, y⟩, z⟩, θ⟩ => ((rotU θ x y, rotV θ x y), z)) :
      (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ)) × ℝ →
        ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ)) :=
    ((continuous_rotU_comp continuous_snd hπx hπy).prodMk
      (continuous_rotV_comp continuous_snd hπx hπy)).prodMk (continuous_snd.comp continuous_fst)
  have hEq : (Function.uncurry fun (p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ)) =>
      rotSurfaceIntegrand P ε p.1 p.2) =
      Function.uncurry (surfaceIntegrand P ε) ∘
        ((fun ⟨⟨⟨x, y⟩, z⟩, θ⟩ => ((rotU θ x y, rotV θ x y), z)) :
          (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ)) × ℝ →
            ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ)) := by
    funext ⟨⟨⟨x, y⟩, z⟩, θ⟩
    rfl
  rw [hEq]
  exact (measurable_surfaceIntegrand P ε).comp hR.measurable

private theorem filtered_surface_area_lintegral {d : ℕ}
    (P : Fin m → MvPolynomial (Fin n) ℝ) (hdeg : ∀ j, (P j).totalDegree ≤ d) (ε : ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞) (hφm : Measurable φ)
    (hφ : ∀ x y : Fin n → ℝ, ∀ θ ∈ Set.Icc 0 (2 * π),
      √(∑ j : Fin m, MvPolynomial.eval (rotU θ x y) (P j) ^ 2) ≤ ε → 1 ≤ φ (x, y)) :
    ∫⁻ x, (if √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤ ε
        then ENNReal.ofReal √(frobDPSq P x) else 0) ∂gaussMeasure n ≤
      ENNReal.ofReal (4 * (d : ℝ) * ε) *
        ∫⁻ xy, φ xy ∂((gaussMeasure n).prod (gaussMeasure n)) := by
  let μxy := (gaussMeasure n).prod (gaussMeasure n)
  let μz := gaussMeasure m
  let μθ := volume.restrict (Set.Icc (0 : ℝ) (2 * π))
  let G := surfaceIntegrand P ε
  let F := rotSurfaceIntegrand P ε
  have hGmeas : Measurable (Function.uncurry G) := measurable_surfaceIntegrand P ε
  have hFmeas : Measurable (Function.uncurry fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ) =>
      F p.1 p.2) := measurable_rotSurfaceIntegrand P ε
  have : IsFiniteMeasure μθ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top⟩
  let H (xy : (Fin n → ℝ) × (Fin n → ℝ)) (z : Fin m → ℝ) (θ : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (if |∑ j : Fin m, z j * MvPolynomial.eval (rotU θ xy.1 xy.2) (P j)| ≤ ε then
      |∑ j : Fin m, z j * ∑ i : Fin n,
        MvPolynomial.eval (rotU θ xy.1 xy.2) (MvPolynomial.pderiv i (P j)) * rotV θ xy.1 xy.2 i|
    else 0)
  have hθslice_meas (xy : (Fin n → ℝ) × (Fin n → ℝ)) (z : Fin m → ℝ) : Measurable (H xy z) := by
    have hsmooth := circleLinCombSmooth xy.1 xy.2 z P
    have hcont : Continuous
        (fun θ => ∑ j : Fin m, z j * MvPolynomial.eval (rotU θ xy.1 xy.2) (P j)) :=
      continuous_iff_continuousAt.mpr fun θ => (hsmooth.hasDerivAt θ).continuousAt
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite (isClosed_le hcont.abs continuous_const).measurableSet
        hsmooth.continuous_deriv.abs.measurable measurable_const)
  -- Upper bound the triple integral by integrating `θ` first via the 1D circle variation bound.
  have hupper : ∫⁻ xy, ∫⁻ z, ∫⁻ θ, F xy z θ ∂μθ ∂μz ∂μxy ≤
      ENNReal.ofReal (4 * (d : ℝ) * ε) * ∫⁻ xy, φ xy ∂μxy := by
    calc ∫⁻ xy, ∫⁻ z, ∫⁻ θ, F xy z θ ∂μθ ∂μz ∂μxy
        ≤ ∫⁻ xy, ∫⁻ z, φ xy * ENNReal.ofReal (4 * (d : ℝ) * ε) ∂μz ∂μxy := by
          refine lintegral_mono fun xy => lintegral_mono fun z => ?_
          calc ∫⁻ θ, F xy z θ ∂μθ
              ≤ ∫⁻ θ, φ xy * H xy z θ ∂μθ := by
                refine lintegral_mono_ae
                  (ae_restrict_of_forall_mem measurableSet_Icc fun θ hθ => ?_)
                dsimp only [F, G, H, rotSurfaceIntegrand, surfaceIntegrand]
                by_cases hP :
                    √(∑ j : Fin m, MvPolynomial.eval (rotU θ xy.1 xy.2) (P j) ^ 2) ≤ ε
                · by_cases hZ :
                      |∑ j : Fin m, z j * MvPolynomial.eval (rotU θ xy.1 xy.2) (P j)| ≤ ε
                  · simp only [hP, hZ, and_self, ↓reduceIte]
                    exact le_mul_of_one_le_left' (hφ xy.1 xy.2 θ hθ hP)
                  · simp [hP, hZ]
                · simp [hP]
            _ = φ xy * ∫⁻ θ, H xy z θ ∂μθ := lintegral_const_mul _ (hθslice_meas xy z)
            _ ≤ φ xy * ENNReal.ofReal (4 * (d : ℝ) * ε) := by
                gcongr
                exact lintegral_abs_deriv_rotU_le xy.1 xy.2 z P hdeg ε
      _ = ENNReal.ofReal (4 * (d : ℝ) * ε) * ∫⁻ xy, φ xy ∂μxy := by
          simp only [lintegral_const, measure_univ, mul_one, mul_comm _ (ENNReal.ofReal _)]
          exact lintegral_const_mul _ hφm
  -- Lower bound the swapped triple integral via rotation invariance and Gaussian decoupling.
  have hGz_meas (z : Fin m → ℝ) : Measurable (fun xy => G xy z) := by
    have heq : (fun xy => G xy z) = Function.uncurry G ∘ fun xy => (xy, z) := rfl
    rw [heq]
    exact hGmeas.comp (measurable_id.prodMk measurable_const)
  have hlower_θ : ∫⁻ θ, ∫⁻ z, ∫⁻ xy, F xy z θ ∂μxy ∂μz ∂μθ =
      ENNReal.ofReal (2 * π) * ∫⁻ z, ∫⁻ xy, G xy z ∂μxy ∂μz := by
    have hconst_θ (θ : ℝ) : ∫⁻ z, ∫⁻ xy, F xy z θ ∂μxy ∂μz = ∫⁻ z, ∫⁻ xy, G xy z ∂μxy ∂μz :=
      lintegral_congr fun z => (measurePreserving_rotPair θ).lintegral_comp (hGz_meas z)
    simp_rw [hconst_θ]
    rw [lintegral_const, mul_comm]
    simp [μθ, Real.volume_Icc, sub_zero]
  have hxz_meas : Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
      ∫⁻ y, G (p.1, y) p.2 ∂gaussMeasure n) := by
    have hm : Measurable ((fun ⟨⟨x, z⟩, y⟩ => G (x, y) z) :
        ((Fin n → ℝ) × (Fin m → ℝ)) × (Fin n → ℝ) → ℝ≥0∞) := by
      have heq : ((fun ⟨⟨x, z⟩, y⟩ => G (x, y) z) :
            ((Fin n → ℝ) × (Fin m → ℝ)) × (Fin n → ℝ) → ℝ≥0∞) =
          Function.uncurry G ∘ fun ⟨⟨x, z⟩, y⟩ => ((x, y), z) := rfl
      rw [heq]
      exact hGmeas.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
    exact hm.lintegral_prod_right'
  have hlower_xz :
      ∫⁻ x, (if √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤ ε
          then ENNReal.ofReal √(frobDPSq P x) else 0) ∂gaussMeasure n ≤
        ENNReal.ofReal (2 * π) * ∫⁻ z, ∫⁻ xy, G xy z ∂μxy ∂μz := by
    have hprod_z : ∫⁻ z, ∫⁻ xy, G xy z ∂μxy ∂μz =
        ∫⁻ x, ∫⁻ z, ∫⁻ y, G (x, y) z ∂gaussMeasure n ∂μz ∂gaussMeasure n := by
      rw [lintegral_congr fun z => lintegral_prod (fun xy => G xy z) (hGz_meas z).aemeasurable,
        lintegral_lintegral_swap (f := fun z x => ∫⁻ y, G (x, y) z ∂gaussMeasure n)
          (hxz_meas.comp measurable_swap).aemeasurable]
    rw [hprod_z, ← lintegral_const_mul _ hxz_meas.lintegral_prod_right']
    exact lintegral_mono (filtered_surface_area_inner_x P)
  exact (hlower_xz.trans_eq hlower_θ.symm).trans
    ((lintegral_triple_swap μxy μz μθ hFmeas).symm.trans_le hupper)

end FilteredSurfaceArea

/-! ### Periodic Sobolev filter on great circles -/

section SobolevFilter

variable {n m : ℕ}

private theorem continuous_dot_rotV_wVec (Q : Fin m → MvPolynomial (Fin n) ℝ) :
    Continuous (Function.uncurry fun (xy : (Fin n → ℝ) × (Fin n → ℝ)) (s : ℝ) =>
      wVec Q (rotU s xy.1 xy.2) ⬝ᵥ rotV s xy.1 xy.2) := by
  have hu : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
      rotU p.2 ((Prod.fst ∘ Prod.fst) p) ((Prod.snd ∘ Prod.fst) p)) :=
    continuous_rotU_comp continuous_snd (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst)
  have hv : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
      rotV p.2 ((Prod.fst ∘ Prod.fst) p) ((Prod.snd ∘ Prod.fst) p)) :=
    continuous_rotV_comp continuous_snd (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst)
  exact continuous_finsetSum Finset.univ fun i _ =>
    (continuous_wVec_comp hu Q i).mul ((continuous_apply i).comp hv)

private theorem continuous_sum_eval_sq_rotU (Q : Fin m → MvPolynomial (Fin n) ℝ) :
    Continuous (Function.uncurry fun (xy : (Fin n → ℝ) × (Fin n → ℝ)) (s : ℝ) =>
      ∑ j : Fin m, MvPolynomial.eval (rotU s xy.1 xy.2) (Q j) ^ 2) := by
  have hu : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
      rotU p.2 ((Prod.fst ∘ Prod.fst) p) ((Prod.snd ∘ Prod.fst) p)) :=
    continuous_rotU_comp continuous_snd (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst)
  exact continuous_finsetSum Finset.univ fun j _ => (continuous_mvEval_comp hu (Q j)).pow 2

private theorem continuous_sobolevFilter (Q : Fin m → MvPolynomial (Fin n) ℝ) :
    Continuous (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => sobolevFilter Q xy.1 xy.2) :=
  (continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_sum_eval_sq_rotU Q) 0 (2 * π))).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_dot_rotV_wVec Q).abs 0 (2 * π))

private theorem hasDerivAt_sum_eval_sq_rotU (Q : Fin m → MvPolynomial (Fin n) ℝ)
    (x y : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun t => ∑ j : Fin m, MvPolynomial.eval (rotU t x y) (Q j) ^ 2)
      (2 * (wVec Q (rotU s x y) ⬝ᵥ rotV s x y)) s := by
  have hterm (j : Fin m) :
      HasDerivAt (fun t => MvPolynomial.eval (rotU t x y) (Q j) ^ 2)
        (2 * MvPolynomial.eval (rotU s x y) (Q j) *
          ∑ i : Fin n, MvPolynomial.eval (rotU s x y) (MvPolynomial.pderiv i (Q j)) *
            rotV s x y i) s := by
    have hp := (hasDerivAt_eval_rotU x y (Q j) s).pow 2
    convert hp using 1
    simp only [Nat.cast_ofNat]
    ring
  convert HasDerivAt.fun_sum fun j _ => hterm j using 1
  sum_ring [wVec, dotProduct]

/-- **Periodic 1D Sobolev oscillation bound**: for any `2π`-periodic `C¹` function `g` with
`2π`-periodic continuous derivative `g'` and any `θ, φ ∈ [0, 2π]`,
`2 (g θ - g φ) ≤ ∫ s in 0..(2 * π), |g' s|`. -/
private theorem two_mul_sub_le_circle_variation {g g' : ℝ → ℝ}
    (hgderiv : ∀ t, HasDerivAt g (g' t) t) (hg'cont : Continuous g')
    (hgper : Function.Periodic g (2 * π)) (hg'per : Function.Periodic (fun t => |g' t|) (2 * π))
    {θ φ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * π)) (hφ : φ ∈ Set.Icc 0 (2 * π)) :
    2 * (g θ - g φ) ≤ ∫ s in (0 : ℝ)..(2 * π), |g' s| := by
  have hftc (a b : ℝ) : g b - g a = ∫ s in a..b, g' s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hgderiv t)
      (hg'cont.intervalIntegrable a b)).symm
  have habs (a b : ℝ) (hab : a ≤ b) : ∫ s in a..b, g' s ≤ ∫ s in a..b, |g' s| :=
    intervalIntegral.integral_mono_on hab (hg'cont.intervalIntegrable a b)
      (hg'cont.abs.intervalIntegrable a b) fun s _ => le_abs_self (g' s)
  have hneg_abs (a b : ℝ) (hab : a ≤ b) : -(∫ s in a..b, g' s) ≤ ∫ s in a..b, |g' s| := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_on hab (hg'cont.neg.intervalIntegrable a b)
      (hg'cont.abs.intervalIntegrable a b) fun s _ => neg_le_abs (g' s)
  have hloop (u v : ℝ) (h1 : g θ - g φ ≤ ∫ s in u..v, |g' s|)
      (h2 : g θ - g φ ≤ ∫ s in v..(u + 2 * π), |g' s|) :
      2 * (g θ - g φ) ≤ ∫ s in (0 : ℝ)..(2 * π), |g' s| := by
    calc 2 * (g θ - g φ) = (g θ - g φ) + (g θ - g φ) := by ring
      _ ≤ (∫ s in u..v, |g' s|) + ∫ s in v..(u + 2 * π), |g' s| := add_le_add h1 h2
      _ = ∫ s in u..(u + 2 * π), |g' s| := intervalIntegral.integral_add_adjacent_intervals
          (hg'cont.abs.intervalIntegrable u v) (hg'cont.abs.intervalIntegrable v (u + 2 * π))
      _ = ∫ s in (0 : ℝ)..(2 * π), |g' s| := by simpa using hg'per.intervalIntegral_add_eq u 0
  rcases le_total φ θ with hφθ | hθφ
  · refine hloop φ θ ((hftc φ θ).symm ▸ habs φ θ hφθ) ?_
    calc g θ - g φ = -(g (φ + 2 * π) - g θ) := by linarith [hgper φ]
      _ = -(∫ s in θ..(φ + 2 * π), g' s) := by rw [hftc θ (φ + 2 * π)]
      _ ≤ ∫ s in θ..(φ + 2 * π), |g' s| := hneg_abs θ (φ + 2 * π) (by linarith [hθ.2, hφ.1])
  · refine hloop θ φ ?_ ?_
    · calc g θ - g φ = -(g φ - g θ) := by ring
        _ = -(∫ s in θ..φ, g' s) := by rw [hftc θ φ]
        _ ≤ ∫ s in θ..φ, |g' s| := hneg_abs θ φ hθφ
    · calc g θ - g φ = g (θ + 2 * π) - g φ := by rw [hgper θ]
        _ = ∫ s in φ..(θ + 2 * π), g' s := hftc φ (θ + 2 * π)
        _ ≤ ∫ s in φ..(θ + 2 * π), |g' s| := habs φ (θ + 2 * π) (by linarith [hφ.2, hθ.1])

private theorem le_sobolevFilter (Q : Fin m → MvPolynomial (Fin n) ℝ) (x y : Fin n → ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * π)) :
    ∑ j : Fin m, MvPolynomial.eval (rotU θ x y) (Q j) ^ 2 ≤ sobolevFilter Q x y := by
  let g : ℝ → ℝ := fun t => ∑ j : Fin m, MvPolynomial.eval (rotU t x y) (Q j) ^ 2
  let g' : ℝ → ℝ := fun t => 2 * (wVec Q (rotU t x y) ⬝ᵥ rotV t x y)
  have hgderiv : ∀ t, HasDerivAt g (g' t) t := hasDerivAt_sum_eval_sq_rotU Q x y
  have hg'cont : Continuous g' := by
    have heq : g' = (fun r : ℝ => 2 * r) ∘
        ((Function.uncurry fun (xy : (Fin n → ℝ) × (Fin n → ℝ)) (s : ℝ) =>
          wVec Q (rotU s xy.1 xy.2) ⬝ᵥ rotV s xy.1 xy.2) ∘
        fun t : ℝ => ((x, y), t)) := rfl
    rw [heq]
    exact (continuous_const.mul continuous_id).comp
      ((continuous_dot_rotV_wVec Q).comp (continuous_const.prodMk continuous_id))
  have hgper : Function.Periodic g (2 * π) := fun t => by simp [g, rotU_add_two_pi]
  have hg'per : Function.Periodic (fun t => |g' t|) (2 * π) := fun t => by
    simp only [g', rotU_add_two_pi, rotV_add_two_pi]
  have hpi : 0 < 2 * π := by positivity
  have habs_g' (s : ℝ) : |g' s| = 2 * |wVec Q (rotU s x y) ⬝ᵥ rotV s x y| := by
    simp only [g', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hint_const : ∫ s in (0 : ℝ)..(2 * π), |g' s| =
      2 * ∫ s in (0 : ℝ)..(2 * π), |wVec Q (rotU s x y) ⬝ᵥ rotV s x y| := by
    simp_rw [habs_g', intervalIntegral.integral_const_mul]
  let I := ∫ s in (0 : ℝ)..(2 * π), |wVec Q (rotU s x y) ⬝ᵥ rotV s x y|
  have hgcont : Continuous g :=
    continuous_finsetSum Finset.univ fun j _ =>
      (continuous_mvEval_comp (continuous_rotU_comp continuous_id continuous_const continuous_const)
        (Q j)).pow 2
  -- Average `g θ ≤ g φ + I` over `φ ∈ [0, 2π]`.
  have hint_mono : ∫ _ in (0 : ℝ)..(2 * π), g θ ≤ ∫ φ in (0 : ℝ)..(2 * π), (g φ + I) :=
    intervalIntegral.integral_mono_on hpi.le (continuous_const.intervalIntegrable 0 (2 * π))
      ((hgcont.add continuous_const).intervalIntegrable 0 (2 * π)) fun φ hφ => by
        have h := two_mul_sub_le_circle_variation hgderiv hg'cont hgper hg'per hθ hφ
        rw [hint_const] at h
        dsimp only [I]
        linarith
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (hgcont.intervalIntegrable 0 (2 * π)) (continuous_const.intervalIntegrable 0 (2 * π)),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul] at hint_mono
  have hdiv := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.2 hpi.le)
  rw [← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hpi.ne',
    one_mul] at hdiv
  exact hdiv

private theorem lintegral_wVec_norm_le (Q : Fin m → MvPolynomial (Fin n) ℝ) :
    ∫⁻ x, ENNReal.ofReal √(∑ i : Fin n, wVec Q x i ^ 2) ∂gaussMeasure n ≤
      ENNReal.ofReal √((∑ j : Fin m, ∫ x, MvPolynomial.eval x (Q j) ^ 2 ∂gaussMeasure n) *
        (∫ x, frobDPSq Q x ∂gaussMeasure n)) := by
  let v := ∑ j : Fin m, ∫ x, MvPolynomial.eval x (Q j) ^ 2 ∂gaussMeasure n
  let M' := ∫ x, frobDPSq Q x ∂gaussMeasure n
  let f1 : (Fin n → ℝ) → ℝ := fun x => √(∑ j : Fin m, MvPolynomial.eval x (Q j) ^ 2)
  let f2 : (Fin n → ℝ) → ℝ := fun x => √(frobDPSq Q x)
  have hp_pt (x : Fin n → ℝ) : √(∑ i : Fin n, wVec Q x i ^ 2) ≤ f1 x * f2 x := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i : Fin n, wVec Q x i ^ 2
        ≤ ∑ i : Fin n, (∑ j : Fin m, MvPolynomial.eval x (Q j) ^ 2) *
            (∑ j : Fin m, MvPolynomial.eval x (MvPolynomial.pderiv i (Q j)) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun j => MvPolynomial.eval x (Q j))
            (fun j => MvPolynomial.eval x (MvPolynomial.pderiv i (Q j)))
      _ = (∑ j : Fin m, MvPolynomial.eval x (Q j) ^ 2) * frobDPSq Q x := by sum_ring [frobDPSq]
  have hf1_eq (x : Fin n → ℝ) : f1 x ^ 2 = ∑ j : Fin m, MvPolynomial.eval x (Q j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hf2_eq (x : Fin n → ℝ) : f2 x ^ 2 = frobDPSq Q x :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hf1_sq : Integrable (fun x => f1 x ^ 2) (gaussMeasure n) := by
    simp_rw [hf1_eq]
    exact integrable_finsetSum Finset.univ fun j _ =>
      (memLp_eval_pi_gaussianReal (Q j)).integrable_sq
  have hf2_sq : Integrable (fun x => f2 x ^ 2) (gaussMeasure n) := by
    simp_rw [hf2_eq]
    exact integrable_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ fun i _ =>
      (memLp_eval_pi_gaussianReal (MvPolynomial.pderiv i (Q j))).integrable_sq
  have hf1_cont : Continuous f1 := Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ
    fun j _ => (continuous_mvEval_comp continuous_id (Q j)).pow 2)
  have hf2_cont : Continuous f2 :=
    Real.continuous_sqrt.comp (continuous_frobDPSq_comp continuous_id Q)
  have hf12 : Integrable (fun x => f1 x * f2 x) (gaussMeasure n) :=
    ((memLp_two_iff_integrable_sq hf1_cont.aestronglyMeasurable).2 hf1_sq).integrable_mul
      ((memLp_two_iff_integrable_sq hf2_cont.aestronglyMeasurable).2 hf2_sq)
  have hcs := MeasureTheory.sq_integral_mul_le hf1_sq hf2_sq hf12
  have hv_eq : ∫ x, f1 x ^ 2 ∂gaussMeasure n = v := by
    simp_rw [hf1_eq]
    exact integral_finsetSum Finset.univ fun j _ =>
      (memLp_eval_pi_gaussianReal (Q j)).integrable_sq
  have hM'_eq : ∫ x, f2 x ^ 2 ∂gaussMeasure n = M' := by
    simp_rw [hf2_eq]
    rfl
  rw [hv_eq, hM'_eq] at hcs
  calc ∫⁻ x, ENNReal.ofReal √(∑ i : Fin n, wVec Q x i ^ 2) ∂gaussMeasure n
      ≤ ∫⁻ x, ENNReal.ofReal (f1 x * f2 x) ∂gaussMeasure n :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hp_pt x)
    _ = ENNReal.ofReal (∫ x, f1 x * f2 x ∂gaussMeasure n) :=
        (ofReal_integral_eq_lintegral_ofReal hf12
          (ae_of_all _ fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm
    _ ≤ ENNReal.ofReal √(v * M') := ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hcs)

private theorem lintegral_sobolevFilter_var_le (Q : Fin m → MvPolynomial (Fin n) ℝ) :
    ∫⁻ xy, ENNReal.ofReal (∫ s in (0 : ℝ)..(2 * π),
        |wVec Q (rotU s xy.1 xy.2) ⬝ᵥ rotV s xy.1 xy.2|)
        ∂((gaussMeasure n).prod (gaussMeasure n)) ≤
      ENNReal.ofReal (2 * √(2 * π) *
        √((∑ j : Fin m, ∫ x, MvPolynomial.eval x (Q j) ^ 2 ∂gaussMeasure n) *
          (∫ x, frobDPSq Q x ∂gaussMeasure n))) := by
  let μs := volume.restrict (Set.Icc (0 : ℝ) (2 * π))
  have hSfin_s : IsFiniteMeasure μs := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top⟩
  let fB : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ → ℝ≥0∞ := fun xy s =>
    ENNReal.ofReal |wVec Q (rotU s xy.1 xy.2) ⬝ᵥ rotV s xy.1 xy.2|
  have hfBm : Measurable (Function.uncurry fB) :=
    ENNReal.measurable_ofReal.comp (continuous_dot_rotV_wVec Q).abs.measurable
  have hrew (xy : (Fin n → ℝ) × (Fin n → ℝ)) :
      ENNReal.ofReal (∫ s in (0 : ℝ)..(2 * π), |wVec Q (rotU s xy.1 xy.2) ⬝ᵥ rotV s xy.1 xy.2|) =
        ∫⁻ s, fB xy s ∂μs := by
    have hcont : Continuous (fun s => |wVec Q (rotU s xy.1 xy.2) ⬝ᵥ rotV s xy.1 xy.2|) :=
      ((continuous_dot_rotV_wVec Q).comp (continuous_const.prodMk continuous_id)).abs
    rw [intervalIntegral.integral_of_le (by positivity),
      ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
        (ae_of_all _ fun _ => abs_nonneg _),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  simp_rw [hrew]
  rw [lintegral_lintegral_swap hfBm.aemeasurable]
  -- By rotation invariance, the `(x, y)`-integral is independent of `s`.
  let g0 : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun xy => ENNReal.ofReal |wVec Q xy.1 ⬝ᵥ xy.2|
  have hg0m : Measurable g0 :=
    ENNReal.measurable_ofReal.comp (continuous_abs.comp (continuous_finsetSum Finset.univ
      fun i _ => (continuous_wVec_comp continuous_fst Q i).mul
        ((continuous_apply i).comp continuous_snd))).measurable
  have hconst_s (s : ℝ) :
      ∫⁻ xy, fB xy s ∂((gaussMeasure n).prod (gaussMeasure n)) =
        ∫⁻ xy, g0 xy ∂((gaussMeasure n).prod (gaussMeasure n)) :=
    (measurePreserving_rotPair s).lintegral_comp hg0m
  simp_rw [hconst_s]
  rw [lintegral_const]
  simp only [μs, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
  rw [mul_comm _ (ENNReal.ofReal (2 * π)), lintegral_prod g0 hg0m.aemeasurable]
  have hy_slice (x : Fin n → ℝ) : ∫⁻ y, g0 (x, y) ∂gaussMeasure n =
      ENNReal.ofReal √(2 / π) * ENNReal.ofReal √(∑ i : Fin n, wVec Q x i ^ 2) := by
    dsimp only [g0]
    rw [lintegral_abs_dotProduct_eq (wVec Q x), ENNReal.ofReal_mul (by positivity)]
  simp_rw [hy_slice]
  have hwmeas : Measurable (fun x => ENNReal.ofReal √(∑ i : Fin n, wVec Q x i ^ 2)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ
      fun i _ => (continuous_wVec_comp continuous_id Q i).pow 2)).measurable
  rw [lintegral_const_mul _ hwmeas, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have h2pi : (2 * π) * √(2 / π) = 2 * √(2 * π) := by
    have hmul : π * √(2 / π) = √(2 * π) := by
      calc π * √(2 / π) = √(π ^ 2) * √(2 / π) := by rw [Real.sqrt_sq Real.pi_pos.le]
        _ = √(π ^ 2 * (2 / π)) := (Real.sqrt_mul (sq_nonneg π) (2 / π)).symm
        _ = √(2 * π) := by
            congr 1
            field_simp
    calc (2 * π) * √(2 / π) = 2 * (π * √(2 / π)) := by ring
      _ = 2 * √(2 * π) := by rw [hmul]
  rw [h2pi, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * √(2 * π))]
  gcongr
  exact lintegral_wVec_norm_le Q

private theorem lintegral_sobolevFilter_le (Q : Fin m → MvPolynomial (Fin n) ℝ)
    (hvM : ∑ j : Fin m, ∫ x, MvPolynomial.eval x (Q j) ^ 2 ∂gaussMeasure n ≤
      ∫ x, frobDPSq Q x ∂gaussMeasure n) :
    ∫⁻ xy, ENNReal.ofReal (sobolevFilter Q xy.1 xy.2)
        ∂((gaussMeasure n).prod (gaussMeasure n)) ≤
      ENNReal.ofReal ((25 / 4 : ℝ) *
        √((∑ j : Fin m, ∫ x, MvPolynomial.eval x (Q j) ^ 2 ∂gaussMeasure n) *
          (∫ x, frobDPSq Q x ∂gaussMeasure n))) := by
  let μxy := (gaussMeasure n).prod (gaussMeasure n)
  let μs := volume.restrict (Set.Icc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μs := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top⟩
  let v := ∑ j : Fin m, ∫ x, MvPolynomial.eval x (Q j) ^ 2 ∂gaussMeasure n
  let M' := ∫ x, frobDPSq Q x ∂gaussMeasure n
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  let A : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun xy =>
    (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), ∑ j : Fin m, MvPolynomial.eval (rotU s xy.1 xy.2) (Q j) ^ 2
  let B : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun xy =>
    ∫ s in (0 : ℝ)..(2 * π), |wVec Q (rotU s xy.1 xy.2) ⬝ᵥ rotV s xy.1 xy.2|
  have hsplit : ∫⁻ xy, ENNReal.ofReal (sobolevFilter Q xy.1 xy.2) ∂μxy =
      ∫⁻ xy, ENNReal.ofReal (A xy) ∂μxy + ∫⁻ xy, ENNReal.ofReal (B xy) ∂μxy := by
    have hA0 (xy) : 0 ≤ A xy := mul_nonneg (inv_nonneg.2 (by positivity))
      (intervalIntegral.integral_nonneg (by positivity) fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hB0 (xy) : 0 ≤ B xy :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => abs_nonneg _
    have hAm : Measurable (fun xy => ENNReal.ofReal (A xy)) :=
      ENNReal.measurable_ofReal.comp (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (continuous_sum_eval_sq_rotU Q) 0 (2 * π))).measurable
    have hpt (xy) : ENNReal.ofReal (sobolevFilter Q xy.1 xy.2) =
        ENNReal.ofReal (A xy) + ENNReal.ofReal (B xy) := ENNReal.ofReal_add (hA0 xy) (hB0 xy)
    simp_rw [hpt]
    exact lintegral_add_left hAm _
  -- Evaluate the mean term `∫ A` via Fubini and Gaussian rotation invariance.
  have hA_eq : ∫⁻ xy, ENNReal.ofReal (A xy) ∂μxy = ENNReal.ofReal v := by
    let fA : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ → ℝ≥0∞ := fun xy s =>
      ENNReal.ofReal (∑ j : Fin m, MvPolynomial.eval (rotU s xy.1 xy.2) (Q j) ^ 2)
    have hfAm : Measurable (Function.uncurry fA) :=
      ENNReal.measurable_ofReal.comp (continuous_sum_eval_sq_rotU Q).measurable
    have hrew (xy) : ENNReal.ofReal (A xy) = ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ s, fA xy s ∂μs := by
      dsimp only [A]
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hcont : Continuous (fun s =>
          ∑ j : Fin m, MvPolynomial.eval (rotU s xy.1 xy.2) (Q j) ^ 2) := by
        change Continuous ((Function.uncurry fun (p : (Fin n → ℝ) × (Fin n → ℝ)) (s : ℝ) =>
            ∑ j : Fin m, MvPolynomial.eval (rotU s p.1 p.2) (Q j) ^ 2) ∘ fun s : ℝ => (xy, s))
        exact (continuous_sum_eval_sq_rotU Q).comp (continuous_const.prodMk continuous_id)
      rw [intervalIntegral.integral_of_le (by positivity),
        ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
          (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
    simp_rw [hrew]
    have hmeasA : Measurable (fun xy => ∫⁻ s, fA xy s ∂μs) := hfAm.lintegral_prod_right'
    rw [lintegral_const_mul _ hmeasA, lintegral_lintegral_swap hfAm.aemeasurable]
    have hconst_s (s : ℝ) : ∫⁻ xy, fA xy s ∂μxy = ENNReal.ofReal v := by
      have hm1 : Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
          ENNReal.ofReal (∑ j : Fin m, MvPolynomial.eval xy.1 (Q j) ^ 2)) :=
        ENNReal.measurable_ofReal.comp (continuous_finsetSum Finset.univ fun j _ =>
          (continuous_mvEval_comp continuous_fst (Q j)).pow 2).measurable
      rw [(measurePreserving_rotPair s).lintegral_comp hm1, lintegral_prod _ hm1.aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      have hintQ : Integrable (fun x => ∑ j : Fin m, MvPolynomial.eval x (Q j) ^ 2)
          (gaussMeasure n) :=
        integrable_finsetSum Finset.univ fun j _ => (memLp_eval_pi_gaussianReal (Q j)).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hintQ
        (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
        integral_finsetSum Finset.univ fun j _ => (memLp_eval_pi_gaussianReal (Q j)).integrable_sq]
    simp_rw [hconst_s]
    rw [lintegral_const, ← mul_assoc, mul_comm (ENNReal.ofReal _⁻¹),
      ← ENNReal.ofReal_mul (by positivity)]
    simp only [μs, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [v]
    field_simp
  rw [hsplit, hA_eq]
  refine (add_le_add le_rfl (lintegral_sobolevFilter_var_le Q)).trans ?_
  rw [← ENNReal.ofReal_add hv0 (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hv_le : v ≤ √(v * M') :=
    (Real.sqrt_mul_self hv0).symm.trans_le (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvM hv0))
  have hpi21 : 2 * √(2 * π) ≤ 21 / 4 := by
    have h21 : (21 / 4 : ℝ) = √((21 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    have h8pi : 2 * √(2 * π) = √(8 * π) := by
      calc 2 * √(2 * π) = √(2 ^ 2) * √(2 * π) := by rw [Real.sqrt_sq (by norm_num)]
        _ = √(2 ^ 2 * (2 * π)) := (Real.sqrt_mul (by norm_num) (2 * π)).symm
        _ = √(8 * π) := by
            congr 1
            ring
    rw [h21, h8pi]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_d2])
  nlinarith [Real.sqrt_nonneg (v * M')]

end SobolevFilter

/-! ### Combined star surface-area estimate -/

section StarSurfaceAreaEstimate

variable {n m : ℕ}

/-- Vector Gaussian Poincaré bound: the sum of coordinate variances of `P` is at most the mean
squared Frobenius norm of its Jacobian `E[‖DP‖_F²]`. -/
theorem sum_var_le_integral_frobDPSq (P : Fin m → MvPolynomial (Fin n) ℝ) :
    ∑ j : Fin m, ∫ x, (MvPolynomial.eval x (P j) -
      ∫ y, MvPolynomial.eval y (P j) ∂gaussMeasure n) ^ 2 ∂gaussMeasure n ≤
      ∫ x, frobDPSq P x ∂gaussMeasure n := by
  have hM'eq : ∫ x, frobDPSq P x ∂gaussMeasure n = ∑ j : Fin m, ∑ i : Fin n,
      ∫ x, MvPolynomial.eval x (MvPolynomial.pderiv i (P j)) ^ 2 ∂gaussMeasure n := by
    dsimp only [frobDPSq]
    rw [integral_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun i _ =>
        (memLp_eval_pi_gaussianReal (MvPolynomial.pderiv i (P j))).integrable_sq]
    refine Finset.sum_congr rfl fun j _ =>
      integral_finsetSum Finset.univ fun i _ =>
        (memLp_eval_pi_gaussianReal (MvPolynomial.pderiv i (P j))).integrable_sq
  rw [hM'eq]
  exact Finset.sum_le_sum fun j _ => poincare_gaussian_mv (P j)

/-- Normalization specification for a degree-`d` vector polynomial
`P : Fin m → MvPolynomial (Fin n) ℝ` in the core Carbery–Wright induction step: coordinate degrees
`≤ d`, unit mean squared norm `E[‖P(G)‖₂²] = 1`, and positive total variance
`∑ j, Var[P_j(G)] > 0`. -/
structure NormalizedVecPoly (P : Fin m → MvPolynomial (Fin n) ℝ) (d : ℕ) : Prop where
  /-- Every coordinate polynomial has total degree at most `d`. -/
  deg_le : ∀ j, (P j).totalDegree ≤ d
  /-- Mean squared Euclidean norm under `N(0, Iₙ)` equals `1`. -/
  mean_sq_eq_one : ∫ x, ∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2 ∂gaussMeasure n = 1
  /-- Total variance across coordinates is strictly positive. -/
  var_pos : 0 < ∑ j : Fin m, ∫ x, (MvPolynomial.eval x (P j) -
    ∫ y, MvPolynomial.eval y (P j) ∂gaussMeasure n) ^ 2 ∂gaussMeasure n

/-- **Combined star surface-area estimate**: for any normalized degree-`d` vector polynomial `P`
and `ε ≤ 1 / 12`, `∫⁻ x, 1_{‖P(x)‖₂ ≤ ε} ‖DP(x)‖_F dγₙ ≤ 13 d √E[‖DP‖_F²] ε`. -/
theorem surface_area_star {d : ℕ}
    (P : Fin m → MvPolynomial (Fin n) ℝ) (hP : NormalizedVecPoly P d)
    {ε : ℝ} (hε12 : ε ≤ 1 / 12) :
    ∫⁻ x, (if √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤ ε
        then ENNReal.ofReal √(frobDPSq P x) else 0) ∂gaussMeasure n ≤
      ENNReal.ofReal (13 * (d : ℝ) * √(∫ x, frobDPSq P x ∂gaussMeasure n) * ε) := by
  by_cases hε0 : 0 ≤ ε
  · let μ : Fin m → ℝ := fun j => ∫ y, MvPolynomial.eval y (P j) ∂gaussMeasure n
    let v := ∑ j : Fin m, ∫ x, (MvPolynomial.eval x (P j) - μ j) ^ 2 ∂gaussMeasure n
    let M' := ∫ x, frobDPSq P x ∂gaussMeasure n
    have hvM : v ≤ M' := sum_var_le_integral_frobDPSq P
    have hM'pos : 0 < M' := lt_of_lt_of_le hP.var_pos hvM
    by_cases hvge : (144 / 1369 : ℝ) ≤ v
    · -- Large variance (`v ≥ 144 / 1369`): the trivial constant filter `φ = 1` suffices.
      have hL6 := filtered_surface_area_lintegral P hP.deg_le ε (fun _ => 1) measurable_const
        (fun _ _ _ _ _ => le_rfl)
      simp only [lintegral_const, measure_univ, mul_one] at hL6
      refine hL6.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsq : (12 / 37 : ℝ) ≤ √M' := by
        rw [Real.le_sqrt (by norm_num) hM'pos.le]
        linarith
      have h4 : (4 : ℝ) ≤ 13 * √M' := by linarith
      calc 4 * (d : ℝ) * ε = 4 * ((d : ℝ) * ε) := by ring
        _ ≤ (13 * √M') * ((d : ℝ) * ε) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = 13 * (d : ℝ) * √M' * ε := by ring
    · -- Small variance (`v < 144 / 1369`): apply the scaled Sobolev filter to `Q = P - E[P]`.
      have hvlt : v < 144 / 1369 := not_le.mp hvge
      let Q : Fin m → MvPolynomial (Fin n) ℝ := fun j => P j - MvPolynomial.C (μ j)
      have hQeval (j : Fin m) (x : Fin n → ℝ) :
          MvPolynomial.eval x (Q j) = MvPolynomial.eval x (P j) - μ j := by simp [Q]
      have hfrobQ : frobDPSq Q = frobDPSq P := by
        funext x
        simp [frobDPSq, Q, map_sub]
      have horth : (∑ j : Fin m, μ j ^ 2) + v = 1 := by
        have hsum1 : ∑ j : Fin m, ∫ x, MvPolynomial.eval x (P j) ^ 2 ∂gaussMeasure n = 1 := by
          rw [← integral_finsetSum Finset.univ fun j _ =>
            (memLp_eval_pi_gaussianReal (P j)).integrable_sq]
          exact hP.mean_sq_eq_one
        have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => by
          simpa [μ] using integral_sq_sub_mean_add_sq (P j) 0
        rw [hsum1, Finset.sum_add_distrib] at hsum
        linarith
      let δ₀ : ℝ := 383 / 444
      have hδ₀ : 0 < δ₀ := by norm_num [δ₀]
      have hμlb : (35 / 37 : ℝ) ≤ √(∑ j : Fin m, μ j ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        linarith
      let φ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ :=
        fun xy => ENNReal.ofReal (δ₀⁻¹ ^ 2 * sobolevFilter Q xy.1 xy.2)
      have hφm : Measurable φ := ENNReal.measurable_ofReal.comp
        (continuous_const.mul (continuous_sobolevFilter Q)).measurable
      have hφ1 : ∀ x y : Fin n → ℝ, ∀ θ ∈ Set.Icc 0 (2 * π),
          √(∑ j : Fin m, MvPolynomial.eval (rotU θ x y) (P j) ^ 2) ≤ ε → 1 ≤ φ (x, y) := by
        intro x y θ hθ hPθ
        have htri : √(∑ j : Fin m, μ j ^ 2) ≤
            √(∑ j : Fin m, MvPolynomial.eval (rotU θ x y) (P j) ^ 2) +
            √(∑ j : Fin m, MvPolynomial.eval (rotU θ x y) (Q j) ^ 2) := by
          have h := norm_sub_le
            (WithLp.toLp 2 (fun j => MvPolynomial.eval (rotU θ x y) (P j)) :
              EuclideanSpace ℝ (Fin m))
            (WithLp.toLp 2 fun j => MvPolynomial.eval (rotU θ x y) (Q j))
          have hsub : (WithLp.toLp 2 (fun j => MvPolynomial.eval (rotU θ x y) (P j)) :
              EuclideanSpace ℝ (Fin m)) -
              WithLp.toLp 2 (fun j => MvPolynomial.eval (rotU θ x y) (Q j)) =
              WithLp.toLp 2 μ := by
            ext j
            simp [hQeval]
          rw [hsub] at h
          simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using h
        have hQ_lb : δ₀ ≤ √(∑ j : Fin m, MvPolynomial.eval (rotU θ x y) (Q j) ^ 2) := by
          dsimp only [δ₀]
          linarith
        have hQsq : δ₀ ^ 2 ≤ ∑ j : Fin m, MvPolynomial.eval (rotU θ x y) (Q j) ^ 2 :=
          (pow_le_pow_left₀ hδ₀.le hQ_lb 2).trans_eq
            (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        exact ENNReal.one_le_ofReal.2 (calc (1 : ℝ) = δ₀⁻¹ ^ 2 * δ₀ ^ 2 := by field_simp [hδ₀.ne']
          _ ≤ δ₀⁻¹ ^ 2 * sobolevFilter Q x y :=
              mul_le_mul_of_nonneg_left (hQsq.trans (le_sobolevFilter Q x y hθ)) (by positivity))
      have hφ_int : ∫⁻ xy, φ xy ∂((gaussMeasure n).prod (gaussMeasure n)) ≤
          ENNReal.ofReal (δ₀⁻¹ ^ 2 * ((25 / 4 : ℝ) * √(v * M'))) := by
        have hmW : Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
            ENNReal.ofReal (sobolevFilter Q xy.1 xy.2)) :=
          ENNReal.measurable_ofReal.comp (continuous_sobolevFilter Q).measurable
        have hφ_mul (xy : (Fin n → ℝ) × (Fin n → ℝ)) :
            φ xy = ENNReal.ofReal (δ₀⁻¹ ^ 2) * ENNReal.ofReal (sobolevFilter Q xy.1 xy.2) :=
          ENNReal.ofReal_mul (by positivity)
        simp_rw [hφ_mul]
        rw [lintegral_const_mul _ hmW, ENNReal.ofReal_mul (by positivity)]
        gcongr
        simpa only [hfrobQ, hQeval] using lintegral_sobolevFilter_le Q
          (by simpa only [hfrobQ, hQeval] using hvM)
      refine (filtered_surface_area_lintegral P hP.deg_le ε φ hφm hφ1).trans
        ((mul_le_mul_of_nonneg_left hφ_int zero_le).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hvsq : √v ≤ 12 / 37 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      rw [Real.sqrt_mul hP.var_pos.le M']
      have hconst : 4 * (δ₀⁻¹ ^ 2 * (25 / 4 * √v)) ≤ 13 := by
        calc 4 * (δ₀⁻¹ ^ 2 * (25 / 4 * √v)) = (25 * δ₀⁻¹ ^ 2) * √v := by ring
          _ ≤ (25 * δ₀⁻¹ ^ 2) * (12 / 37) := mul_le_mul_of_nonneg_left hvsq (by positivity)
          _ ≤ 13 := by norm_num [δ₀]
      calc 4 * (d : ℝ) * ε * (δ₀⁻¹ ^ 2 * (25 / 4 * (√v * √M')))
          = (4 * (δ₀⁻¹ ^ 2 * (25 / 4 * √v))) * ((d : ℝ) * √M' * ε) := by ring
        _ ≤ 13 * ((d : ℝ) * √M' * ε) := mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = 13 * (d : ℝ) * √M' * ε := by ring
  · simp [not_le.mpr (lt_of_lt_of_le (not_le.mp hε0) (Real.sqrt_nonneg _))]

end StarSurfaceAreaEstimate

end

end ProbabilityTheory.CarberyWright
