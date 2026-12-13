/-
Copyright (c) 2026 Vincent Liew, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The spectral sample

By Parseval's identity, the squared Fourier coefficients of a Boolean function read as signs sum
to one, so they are the probabilities of a distribution on sets of coordinates: the *spectral
sample* `𝒮_f` (`BitString.spectralSample`), which draws `S` with probability `f̂(S) ^ 2`
[O'Donnell, Definition 1.18][ODonnell2014]. The size of the spectral sample is `k` with probability
the Fourier weight `W^k[f]` at degree `k` (`BitString.spectralSample_map_card_apply`).
Moreover, a direct union bound over the `2 ^ |ι|` subsets shows that a spectral sample satisfies
`|f̂(S)| ≥ γ · 2 ^ (-|ι| / 2)` with probability at least `1 - γ ^ 2`
(`BitString.spectralSample_large_coeff`, a library-native tail bound on `spectralSample`).

## Main definitions

* `Cslib.BitString.spectralSample`: the spectral sample of a Boolean function.

## Main results

* `Cslib.BitString.spectralSample_apply`: the spectral sample draws `S` with probability
  `f̂(S) ^ 2`.
* `Cslib.BitString.spectralSample_map_card_apply`: its size is `k` with probability `W^k[f]`.
* `Cslib.BitString.spectralSample_large_coeff`: drawing `S ∼ spectralSample f` produces
  `|f̂(S)| ≥ γ · 2 ^ (-|ι| / 2)` with probability at least `1 - γ ^ 2`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Definitions 1.18–1.19
-/

public section

namespace Cslib.BitString

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spectral sample of a Boolean function `f` read as signs: the distribution on sets of
coordinates that draws `S` with probability `f̂(S) ^ 2` [O'Donnell, Definition 1.18][ODonnell2014].
-/
noncomputable def spectralSample (f : (ι → Bool) → Bool) : PMF (Finset ι) :=
  PMF.ofFintype (fun S => ENNReal.ofReal (fourierCoeff (fun x => signVal (f x)) S ^ 2)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, sum_fourierCoeff_sq_signVal,
      ENNReal.ofReal_one]

/-- The spectral sample draws `S` with probability `f̂(S) ^ 2`. -/
theorem spectralSample_apply (f : (ι → Bool) → Bool) (S : Finset ι) :
    spectralSample f S = ENNReal.ofReal (fourierCoeff (fun x => signVal (f x)) S ^ 2) := by
  rw [spectralSample, PMF.ofFintype_apply]

/-- **The size of the spectral sample** is `k` with probability the Fourier weight `W^k[f]` at
degree `k` [O'Donnell, Definition 1.19][ODonnell2014]. -/
theorem spectralSample_map_card_apply (f : (ι → Bool) → Bool) (k : ℕ) :
    (spectralSample f).map card k = ENNReal.ofReal (levelWeight k fun x => signVal (f x)) := by
  rw [PMF.map_apply, tsum_fintype, levelWeight,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : #S = k
  · simp [h, spectralSample_apply]
  · simp [h, Ne.symm h]

/-- Lower bound on the probability that a parity `S` drawn from `spectralSample f` satisfies
`|f̂(S)| ≥ γ · 2 ^ (-|ι| / 2)`: at least `1 - γ ^ 2` for every `γ : ℝ`. -/
theorem spectralSample_large_coeff (f : (ι → Bool) → Bool) (γ : ℝ) :
    1 - γ ^ 2 ≤
      ((spectralSample f).toOuterMeasure
        {S | γ * (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) ≤
          |fourierCoeff (fun x => signVal (f x)) S|}).toReal := by
  let E : Set (Finset ι) :=
    {S | γ * (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) ≤
      |fourierCoeff (fun x => signVal (f x)) S|}
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (spectralSample f) E
  have htwo_pow : ((2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2)) ^ 2 =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num)]
    have hexp : -(Fintype.card ι : ℝ) / 2 * (2 : ℕ) = -(Fintype.card ι : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hsmall : ((spectralSample f).toOuterMeasure Eᶜ).toReal ≤ γ ^ 2 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hle :
        (∑ S : Finset ι,
            @ite ℝ (S ∈ Eᶜ) (Classical.propDecidable _) ((spectralSample f) S).toReal 0) ≤
          ∑ _S : Finset ι, γ ^ 2 * ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
      refine Finset.sum_le_sum fun S _ => ?_
      split_ifs with hS
      · simp only [spectralSample_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
        have hlt : |fourierCoeff (fun x => signVal (f x)) S| <
            γ * (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) := not_le.mp hS
        have hsq := sq_le_sq'
          (by linarith [abs_nonneg (fourierCoeff (fun x => signVal (f x)) S), hlt]) hlt.le
        rw [sq_abs, mul_pow, htwo_pow] at hsq
        exact hsq
      · positivity
    refine hle.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2n : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
    field_simp [h2n]
  linarith

private example :
    (7 / 16 : ℝ) ≤
      ((spectralSample (fun x : Fin 3 → Bool => x 0 && x 1 && x 2)).toOuterMeasure
        {S | (3 / 4 : ℝ) * (2 : ℝ) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) ≤
          |fourierCoeff (fun x => signVal (x 0 && x 1 && x 2)) S|}).toReal := by
  have h := spectralSample_large_coeff (fun x : Fin 3 → Bool => x 0 && x 1 && x 2) (3 / 4)
  linarith

end Cslib.BitString
