/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Small real powers of polynomial bounds

A polynomially bounded natural-valued function has a positive real power that is little-o of
the input. This converts a polynomial increase in input length into a stretched-exponential
size bound in formula hardness magnification.

## Main results

* `Cslib.PolynomiallyBounded.exists_pos_rpow_isLittleO`: some positive power of a polynomially
  bounded function grows sublinearly.
* `Cslib.PolynomiallyBounded.eventually_le_two_pow_ceil_rpow`: a polynomially bounded function is
  eventually at most `2 ^ ⌈n ^ ε⌉` for every `ε > 0`.
-/

public section

open Filter Asymptotics

namespace Cslib.PolynomiallyBounded

/-- A polynomially bounded function has a positive real power that is little-o of the input.
The exponent depends only on the polynomial bound, not on any later multiplicative constant. -/
theorem exists_pos_rpow_isLittleO {p : ℕ → ℕ} (hp : PolynomiallyBounded p) :
    ∃ δ : ℝ, 0 < δ ∧
      (fun n => (p n : ℝ) ^ δ) =o[atTop] (fun n => (n : ℝ)) := by
  obtain ⟨d, hd⟩ := polynomiallyBounded_iff_isBigO.mp hp
  have hpow : (fun n : ℕ => (n : ℝ) ^ d) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ (d + 1)) :=
    (isLittleO_pow_pow_atTop_of_lt (Nat.lt_succ_self d)).comp_tendsto tendsto_natCast_atTop_atTop
  have hpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hsmall := (hd.trans_isLittleO hpow).rpow (inv_pos.mpr hpos)
    (Eventually.of_forall fun n => pow_nonneg (Nat.cast_nonneg n) (d + 1))
  refine ⟨((d + 1 : ℕ) : ℝ)⁻¹, inv_pos.mpr hpos, ?_⟩
  convert hsmall using 1
  ext n
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n), mul_inv_cancel₀ hpos.ne', Real.rpow_one]

/-- A polynomially bounded function is eventually at most `2 ^ ⌈n ^ ε⌉`, for every `ε > 0`. -/
theorem eventually_le_two_pow_ceil_rpow {g : ℕ → ℕ} (hg : PolynomiallyBounded g)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, g n ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hg
  have hh : PolynomiallyBounded fun k => c * (k ^ ⌈1 / ε⌉₊ + 1) ^ d := by fun_prop
  have hk : Tendsto (fun n : ℕ => ⌈(n : ℝ) ^ ε⌉₊) atTop atTop :=
    tendsto_atTop.2 fun b =>
      (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        (b : ℝ)).mono fun n hn => Nat.cast_le.mp (hn.trans (Nat.le_ceil _))
  filter_upwards [hk.eventually hh.eventually_lt_two_pow, eventually_ge_atTop 1] with n hn hn1
  refine (hcd n).trans (le_trans ?_ hn.le)
  have hk1 : (1 : ℝ) ≤ (⌈(n : ℝ) ^ ε⌉₊ : ℝ) :=
    (Real.one_le_rpow (by exact_mod_cast hn1) hε.le).trans (Nat.le_ceil _)
  have hle : (n : ℝ) ≤ (⌈(n : ℝ) ^ ε⌉₊ : ℝ) ^ ⌈1 / ε⌉₊ :=
    calc (n : ℝ) = ((n : ℝ) ^ ε) ^ (1 / ε) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel hε.ne', Real.rpow_one]
      _ ≤ (⌈(n : ℝ) ^ ε⌉₊ : ℝ) ^ (1 / ε) :=
          Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by positivity)
      _ ≤ (⌈(n : ℝ) ^ ε⌉₊ : ℝ) ^ (⌈1 / ε⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk1 (Nat.le_ceil _)
      _ = (⌈(n : ℝ) ^ ε⌉₊ : ℝ) ^ ⌈1 / ε⌉₊ := Real.rpow_natCast _ _
  gcongr
  exact_mod_cast hle

end Cslib.PolynomiallyBounded
