/-
Copyright (c) 2026 Mayank Rathee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.PolyTime.FixedPointExp
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Polynomial-time fixed-point 1-D Gaussian clipping radius and weights

Shared deterministic multi-tape Turing machine polynomial-time
(`Turing.MultiTapeTM.ComputableInPolyTime`) primitives for 1-D Gaussian tail clipping and
fixed-point evaluation of `exp(-π x² / s²)`, reused by both the strict-PPT 1-D discrete Gaussian
sampler (`CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D`) and the 1-D
Grover–Rudolph Gaussian tree-angle evaluator
(`CslibFrontier.Computability.PolyTime.GaussianTreeAngles`).

## Main definitions

* `Cslib.GaussianWeight.gaussianClipRadius`: integer clipping radius `⌊√⌊tail² · sSq⌋⌋ + 2`.
* `Cslib.GaussianWeight.evalGaussWeight`: `prec`-bit fixed-point numerator approximating
  `2 ^ prec * exp(-π x² / sSq)` for a rational argument `x : ℚ`.

## Main results

* `Cslib.GaussianWeight.two_le_gaussianClipRadius`,
  `Cslib.GaussianWeight.lt_gaussianClipRadius_sub_one`,
  `Cslib.GaussianWeight.gaussianClipRadius_le`,
  `Cslib.GaussianWeight.computableInPolyTime_gaussianClipRadius`: bounds and polynomial-time
  certificate for `gaussianClipRadius`.
* `Cslib.GaussianWeight.evalGaussWeight_le`,
  `Cslib.GaussianWeight.abs_evalGaussWeight_div_sub_le`,
  `Cslib.GaussianWeight.computableInPolyTime_evalGaussWeight`: range bound, error bound, and
  polynomial-time certificate for `evalGaussWeight`.
-/

public section

namespace Cslib.GaussianWeight

open Turing.MultiTapeTM ComputableInPolyTime Cslib.FixedPointExp

attribute [local fun_prop] binary_div' binary_min' binary_sqrt'

/-! ### 1. Integer clipping radius `gaussianClipRadius` -/

/-- Integer clipping radius `R = ⌊√⌊tail² · sSq⌋⌋ + 2`, satisfying `tail * √sSq < R - 1` and
`R ≤ tail * √sSq + 2` for `0 < sSq`. -/
@[expose] def gaussianClipRadius (sSq : ℚ) (tail : ℕ) : ℕ :=
  Nat.sqrt ((tail ^ 2 * sSq.num.natAbs) / sSq.den) + 2

/-- `gaussianClipRadius sSq tail` is always at least `2`. -/
theorem two_le_gaussianClipRadius (sSq : ℚ) (tail : ℕ) :
    2 ≤ gaussianClipRadius sSq tail :=
  Nat.le_add_left 2 _

private theorem rat_cast_eq_natAbs_div {q : ℚ} (hq : 0 ≤ q) :
    (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
  have hnum : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)
  conv_lhs => rw [Rat.cast_def, ← hnum, Int.cast_natCast]

private theorem gaussianClipRadius_target_sq (sSq : ℚ) (hsSq : 0 < sSq) (tail : ℕ) :
    ((tail : ℝ) * Real.sqrt (sSq : ℝ)) ^ 2 =
      ((tail ^ 2 * sSq.num.natAbs : ℕ) : ℝ) / (sSq.den : ℝ) := by
  rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hsSq.le), rat_cast_eq_natAbs_div hsSq.le]
  push_cast
  ring

/-- Strict lower bound `tail * √sSq < gaussianClipRadius sSq tail - 1` for `0 < sSq`. -/
theorem lt_gaussianClipRadius_sub_one (sSq : ℚ) (hsSq : 0 < sSq) (tail : ℕ) :
    (tail : ℝ) * Real.sqrt (sSq : ℝ) < (gaussianClipRadius sSq tail : ℝ) - 1 := by
  set m : ℕ := (tail ^ 2 * sSq.num.natAbs) / sSq.den
  have hsq_lt :
      ((tail : ℝ) * Real.sqrt (sSq : ℝ)) ^ 2 < ((Nat.sqrt m + 1 : ℕ) : ℝ) ^ 2 := by
    have h2 : ((tail ^ 2 * sSq.num.natAbs : ℕ) : ℝ) / (sSq.den : ℝ) < (m : ℝ) + 1 := by
      rw [div_lt_iff₀' (by exact_mod_cast sSq.den_pos)]
      exact_mod_cast Nat.lt_mul_div_succ (tail ^ 2 * sSq.num.natAbs) sSq.den_pos
    cast_linarith only [gaussianClipRadius_target_sq sSq hsSq tail, h2, Nat.lt_succ_sqrt' m]
  have hlt := lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) hsq_lt
  unfold gaussianClipRadius
  cast_linarith only [hlt]

/-- Upper bound `gaussianClipRadius sSq tail ≤ tail * √sSq + 2` for `0 < sSq`. -/
theorem gaussianClipRadius_le (sSq : ℚ) (hsSq : 0 < sSq) (tail : ℕ) :
    (gaussianClipRadius sSq tail : ℝ) ≤ (tail : ℝ) * Real.sqrt (sSq : ℝ) + 2 := by
  set m : ℕ := (tail ^ 2 * sSq.num.natAbs) / sSq.den
  have hsq_le : ((Nat.sqrt m : ℕ) : ℝ) ^ 2 ≤ ((tail : ℝ) * Real.sqrt (sSq : ℝ)) ^ 2 := by
    have h2 : (m : ℝ) ≤ ((tail ^ 2 * sSq.num.natAbs : ℕ) : ℝ) / (sSq.den : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast sSq.den_pos)]
      exact_mod_cast Nat.div_mul_le_self (tail ^ 2 * sSq.num.natAbs) sSq.den
    cast_linarith only [Nat.sqrt_le' m, h2, gaussianClipRadius_target_sq sSq hsSq tail]
  have hle := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  unfold gaussianClipRadius
  cast_linarith only [hle]

/-! ### 2. Fixed-point 1-D Gaussian weight `evalGaussWeight` -/

/-- Extra internal fixed-point guard bits for `evalGaussWeight`. -/
private def gaussWeightShift (tail prec : ℕ) : ℕ :=
  3 * Nat.clog 2 (tail + 3) + Nat.clog 2 (prec + 16) + 12

private theorem gaussWeightShift_bound (tail prec : ℕ) :
    2 * (4 * (tail + 3) ^ 2) * (4 * (prec + gaussWeightShift tail prec + 2) + 4) ≤
      2 ^ gaussWeightShift tail prec := by
  have hA : tail + 3 ≤ 2 ^ Nat.clog 2 (tail + 3) := Nat.le_pow_clog Nat.one_lt_two _
  have hB : prec + 16 ≤ 2 ^ Nat.clog 2 (prec + 16) := Nat.le_pow_clog Nat.one_lt_two _
  have hcT : Nat.clog 2 (tail + 3) ≤ 2 ^ Nat.clog 2 (tail + 3) := (Nat.clog_le_self 2 _).trans hA
  have hcP : Nat.clog 2 (prec + 16) ≤ 2 ^ Nat.clog 2 (prec + 16) := (Nat.clog_le_self 2 _).trans hB
  unfold gaussWeightShift
  generalize Nat.clog 2 (tail + 3) = cT at hA hcT ⊢
  generalize Nat.clog 2 (prec + 16) = cP at hB hcP ⊢
  rw [pow_add, pow_add, mul_comm 3, pow_mul]
  generalize 2 ^ cT = A at hA hcT ⊢
  generalize 2 ^ cP = B at hB hcP ⊢
  have hK : 4 * (tail + 3) ^ 2 ≤ 4 * A ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hA 2)
  have hfac : 4 * (prec + (cT * 3 + cP + 12) + 2) + 4 ≤ 23 * (A * B) := by
    have := Nat.mul_le_mul hcT (show 16 ≤ B by omega)
    have := Nat.mul_le_mul (show 3 ≤ A by omega) hB
    have := Nat.mul_le_mul (show 3 ≤ A by omega) hcP
    omega
  calc
    _ ≤ 2 * (4 * A ^ 2) * (23 * (A * B)) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hK) hfac
    _ ≤ A ^ 3 * B * 2 ^ 12 := by nlinarith

/-- Fixed-point numerator `w ≤ 2 ^ prec` approximating `2 ^ prec * exp(-π x² / sSq)` for a
rational evaluation point `x : ℚ`. Returns `0` if `sSq ≤ 0`. -/
def evalGaussWeight (sSq : ℚ) (tail prec : ℕ) (x : ℚ) : ℕ :=
  if sSq ≤ 0 then 0
  else
    let shift := gaussWeightShift tail prec
    let qBits := prec + shift
    let K := 4 * (tail + 3) ^ 2
    let r := x * x / sSq
    let zFp := (piApprox qBits * r.num.natAbs) / (r.den * K)
    let raw := expNegPow qBits zFp K
    min (2 ^ prec) ((raw + 2 ^ (shift - 1)) / 2 ^ shift)

/-- `evalGaussWeight sSq tail prec x` stays within `[0, 2 ^ prec]`. -/
theorem evalGaussWeight_le (sSq : ℚ) (tail prec : ℕ) (x : ℚ) :
    evalGaussWeight sSq tail prec x ≤ 2 ^ prec := by
  unfold evalGaussWeight
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

private theorem abs_scaledArg_sub_le (qBits K : ℕ) (hq : 12 ≤ qBits) (hK : 0 < K)
    (r : ℚ) (hr0 : 0 ≤ r) (hrK : (r : ℝ) / (K : ℝ) ≤ 1 / 4) :
    let zFp := (piApprox qBits * r.num.natAbs) / (r.den * K)
    zFp ≤ 2 ^ qBits ∧
      |Real.pi * (r : ℝ) / (K : ℝ) - (zFp : ℝ) / (2 : ℝ) ^ qBits| ≤ 2 / (2 : ℝ) ^ qBits := by
  set zFp := (piApprox qBits * r.num.natAbs) / (r.den * K)
  have h2q : (0 : ℝ) < (2 : ℝ) ^ qBits := by positivity
  have hrK0 : (0 : ℝ) ≤ (r : ℝ) / (K : ℝ) := div_nonneg (by exact_mod_cast hr0) (by positivity)
  have hquot :
      ((piApprox qBits * r.num.natAbs : ℕ) : ℝ) / ((r.den * K : ℕ) : ℝ) / (2 : ℝ) ^ qBits =
        ((piApprox qBits : ℝ) / (2 : ℝ) ^ qBits) * ((r : ℝ) / (K : ℝ)) := by
    rw [rat_cast_eq_natAbs_div hr0]
    push_cast
    ring
  have hfloor_err :
      |(zFp : ℝ) / (2 : ℝ) ^ qBits -
          ((piApprox qBits : ℝ) / (2 : ℝ) ^ qBits) * ((r : ℝ) / (K : ℝ))| ≤
        1 / (2 : ℝ) ^ qBits := by
    simpa only [hquot] using abs_cast_div_div_sub_le (piApprox qBits * r.num.natAbs) (r.den * K) h2q
  have herr :
      |Real.pi * (r : ℝ) / (K : ℝ) - (zFp : ℝ) / (2 : ℝ) ^ qBits| ≤ 2 / (2 : ℝ) ^ qBits := by
    rw [mul_div_assoc, abs_sub_comm]
    have hpi_err : |(piApprox qBits : ℝ) / (2 : ℝ) ^ qBits - Real.pi| ≤ 1 / (2 : ℝ) ^ qBits := by
      simpa only [zpow_neg, zpow_natCast, one_div] using abs_piApprox_div_sub_pi_le qBits
    have hmul_err :
        |((piApprox qBits : ℝ) / (2 : ℝ) ^ qBits) * ((r : ℝ) / (K : ℝ)) -
            Real.pi * ((r : ℝ) / (K : ℝ))| ≤ 1 / (2 : ℝ) ^ qBits := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hrK0]
      exact (mul_le_mul hpi_err (hrK.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)) hrK0
        (by positivity)).trans_eq (mul_one _)
    exact ((abs_sub_le _ _ _).trans (add_le_add hfloor_err hmul_err)).trans_eq (by ring)
  have hzFp_le : zFp ≤ 2 ^ qBits := by
    have h2q12 : (4096 : ℝ) ≤ (2 : ℝ) ^ qBits :=
      by exact_mod_cast (Nat.pow_le_pow_right (by omega) hq : 2 ^ 12 ≤ 2 ^ qBits)
    have hzReal : Real.pi * (r : ℝ) / (K : ℝ) ≤ 3.15 / 4 := by
      rw [mul_div_assoc, show (3.15 : ℝ) / 4 = 3.15 * (1 / 4) by norm_num]
      exact mul_le_mul Real.pi_lt_d2.le hrK hrK0 (by norm_num)
    exact_mod_cast (div_le_one h2q).mp (show (zFp : ℝ) / (2 : ℝ) ^ qBits ≤ 1 by
      linarith [(abs_le.mp herr).1, div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
        (by norm_num : (0 : ℝ) < 4096) h2q12])
  exact ⟨hzFp_le, herr⟩

/-- Fixed-point approximation bound for `evalGaussWeight`: within `|x| ≤ (tail + 3) * √sSq`,
`evalGaussWeight sSq tail prec x / 2 ^ prec` approximates `exp(-π x² / sSq)` within
`2 ^ (-prec)`. -/
theorem abs_evalGaussWeight_div_sub_le (sSq : ℚ) (hsSq : 0 < sSq)
    (tail prec : ℕ) (x : ℚ) (hx : |(x : ℝ)| ≤ ((tail : ℝ) + 3) * Real.sqrt (sSq : ℝ)) :
    |(evalGaussWeight sSq tail prec x : ℝ) / (2 : ℝ) ^ prec -
        Real.exp (-Real.pi * (x : ℝ) ^ 2 / (sSq : ℝ))| ≤
      (2 : ℝ) ^ (-(prec : ℤ)) := by
  set shift := gaussWeightShift tail prec
  set qBits := prec + shift
  set K := 4 * (tail + 3) ^ 2
  set r : ℚ := x * x / sSq
  set zFp := (piApprox qBits * r.num.natAbs) / (r.den * K)
  set raw := expNegPow qBits zFp K
  have hshift12 : 12 ≤ shift := Nat.le_add_left 12 _
  have hKpos : 0 < K := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hr0 : (0 : ℚ) ≤ r := div_nonneg (mul_self_nonneg x) hsSq.le
  have hr_cast : (r : ℝ) = (x : ℝ) ^ 2 / (sSq : ℝ) := by
    simp only [r, Rat.cast_div, Rat.cast_mul, sq]
  have hrK : (r : ℝ) / (K : ℝ) ≤ 1 / 4 := by
    have hsq := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
    have hK_r : (K : ℝ) = 4 * ((tail : ℝ) + 3) ^ 2 := by
      push_cast [K]
      rfl
    have hs_sq : Real.sqrt (sSq : ℝ) ^ 2 = (sSq : ℝ) := Real.sq_sqrt (by exact_mod_cast hsSq.le)
    rw [hr_cast, div_div, div_le_iff₀ (by positivity), hK_r, ← hs_sq]
    nlinarith
  obtain ⟨hzFp_le, hzErr⟩ := abs_scaledArg_sub_le qBits K (by omega) hKpos r hr0 hrK
  have hexp_err := abs_expNegPow_div_sub_exp_le qBits zFp K hzFp_le
    (div_nonneg (mul_nonneg Real.pi_pos.le (by exact_mod_cast hr0)) (by positivity)) hzErr
  have hKz : -(K : ℝ) * (Real.pi * (r : ℝ) / (K : ℝ)) = -Real.pi * (x : ℝ) ^ 2 / (sSq : ℝ) := by
    rw [hr_cast]
    field_simp [show (K : ℝ) ≠ 0 by exact_mod_cast hKpos.ne']
  have hraw_err : |(raw : ℝ) / (2 : ℝ) ^ qBits -
      Real.exp (-Real.pi * (x : ℝ) ^ 2 / (sSq : ℝ))| ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(prec : ℤ)) := by
    rw [← hKz]
    refine hexp_err.trans ?_
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, pow_add 2 prec shift,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hb : 2 * (K * (4 * (qBits + 2) + 4)) ≤ 2 ^ shift := by
      simpa only [K, qBits, shift, Nat.mul_assoc] using gaussWeightShift_bound tail prec
    cast_nlinarith only [hb, show (0 : ℝ) < (2 : ℝ) ^ prec by positivity]
  have hw_eq : evalGaussWeight sSq tail prec x = (raw + 2 ^ (shift - 1)) / 2 ^ shift := by
    unfold evalGaussWeight
    rw [ite_eq_right (not_le.mpr hsSq)]
    exact Nat.min_eq_right
      (div_two_pow_round_le raw prec shift (by omega) (expNegPow_le qBits zFp K))
  have hshift_scaled :=
    abs_div_two_pow_sub_div_add_le prec shift (abs_div_two_pow_round_sub_le raw shift (by omega))
  rw [hw_eq]
  exact ((abs_sub_le _ ((raw : ℝ) / (2 : ℝ) ^ qBits) _).trans
    (add_le_add hshift_scaled hraw_err)).trans_eq (by ring)

/-! ### 3. Polynomial-time certificates -/

section GaussianWeightPolyTime
attribute [local irreducible] encRat encIntBin encNat encUnary

/-- `gaussianClipRadius` is computable in polynomial time in binary `sSq` and unary `tail`. -/
@[fun_prop]
theorem computableInPolyTime_gaussianClipRadius {α : Type} {encIn : α ↪ List Bool}
    {fs : α → ℚ} {ft : α → ℕ}
    (hfs : ComputableInPolyTime fs encIn encRat)
    (hft : ComputableInPolyTime ft encIn encUnary) :
    ComputableInPolyTime (fun x => gaussianClipRadius (fs x) (ft x)) encIn encNat := by
  have htailSq : ComputableInPolyTime (fun x => (ft x) ^ 2) encIn encNat :=
    unary_to_binary.comp (by polytime)
  polytime [gaussianClipRadius]

@[local fun_prop]
private theorem computableInPolyTime_gaussWeightShift :
    ComputableInPolyTime (fun p : ℕ × ℕ => gaussWeightShift p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  have := binary_clog_two
  polytime [gaussWeightShift]

/-- `evalGaussWeight` is computable in polynomial time in binary `sSq, x` and unary `tail, prec`. -/
@[fun_prop]
theorem computableInPolyTime_evalGaussWeight {α : Type} {encIn : α ↪ List Bool}
    {fs : α → ℚ} {ft fp : α → ℕ} {fx : α → ℚ}
    (hfs : ComputableInPolyTime fs encIn encRat)
    (hft : ComputableInPolyTime ft encIn encUnary)
    (hfp : ComputableInPolyTime fp encIn encUnary)
    (hfx : ComputableInPolyTime fx encIn encRat) :
    ComputableInPolyTime (fun x => evalGaussWeight (fs x) (ft x) (fp x) (fx x)) encIn encNat := by
  have := binary_two_pow
  have hshift : ComputableInPolyTime (fun x => gaussWeightShift (ft x) (fp x)) encIn encUnary :=
    computableInPolyTime_gaussWeightShift.comp (hft.prod hfp)
  have hK : ComputableInPolyTime (fun x => 4 * (ft x + 3) ^ 2) encIn encUnary := by polytime
  have hKbin : ComputableInPolyTime (fun x => 4 * (ft x + 3) ^ 2) encIn encNat :=
    unary_to_binary.comp hK
  have hqBits : ComputableInPolyTime (fun x => fp x + gaussWeightShift (ft x) (fp x))
      encIn encUnary := by polytime
  have hpi := computableInPolyTime_piApprox.comp hqBits
  have hr : ComputableInPolyTime (fun x => fx x * fx x / fs x) encIn encRat := by polytime
  have hzFp : ComputableInPolyTime
      (fun x =>
        (piApprox (fp x + gaussWeightShift (ft x) (fp x)) * (fx x * fx x / fs x).num.natAbs) /
          ((fx x * fx x / fs x).den * (4 * (ft x + 3) ^ 2)))
      encIn encNat :=
    binary_div' (binary_mul' hpi (intBin_natAbs.comp (rat_num.comp hr)))
      (binary_mul' (rat_den.comp hr) hKbin)
  have hraw := ((hqBits.prod hzFp).prod hK).trans computableInPolyTime_expNegPow
  unfold evalGaussWeight
  exact ite_decide (rat_le' hfs (const 0)) (const 0)
    (binary_min' (binary_two_pow.comp hfp)
      (binary_div' (binary_add' hraw (binary_two_pow.comp (unary_sub' hshift (const 1))))
        (binary_two_pow.comp hshift)))

end GaussianWeightPolyTime

/-- At `sSq = 16`, `tail = 2`, the integer clipping radius is `⌊√64⌋ + 2 = 10`. -/
private example : gaussianClipRadius 16 2 = 10 := by
  norm_num [gaussianClipRadius]
  exact Nat.sqrt_eq' 8

end Cslib.GaussianWeight
