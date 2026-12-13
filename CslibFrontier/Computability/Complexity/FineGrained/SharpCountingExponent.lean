/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.CountingScale
import CslibFrontier.Computability.Complexity.FineGrained.SparseBranchAsymptotics
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.NatLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The arbitrary-density exponent of Appendix D.3

`sharpCountingExponent n` is `n * log (log (n + 16)) / √(log (n + 16))`. `Real.log` is the
natural logarithm, and the argument is shifted by sixteen, the same convention as
`interpolationScale`. The arbitrary-density bound of [OpenAI2026ETH], Appendix D.3 (p. 57),
writes `n log log n / √log n`. The shift keeps the value defined at every natural number.
For `n ≥ 20` the two differ by a constant factor, which the `O_k` of that bound absorbs.

`div_mul_clog_le_sharpCountingExponent` is the arithmetic content of the sentence in the proof
of Lemma D.2 (p. 56) that `s / √log s = O(n ν / √λ)` is `O(n log log n / √log n)`, for
`s = n ν`, `λ = ⌈log₂ n⌉` and `ν = ⌈log₂ λ⌉`. This module does not construct a counter.
`ContractionCounting.exists_modelCounter` already gives the fixed-density half on `CNF.numVars`.
The declared-variable linear-density lift and one machine that meets both halves are
`Theorem11BoundedDensity.exists_theorem11Counter_boundedDensity`, which proves Theorem 1.1.

## Main definitions

* `Cslib.Complexity.SubexponentialSAT.sharpCountingExponent`

## Main results

* `Cslib.Complexity.SubexponentialSAT.sharpCountingExponent_le_mul_log_log_div_sqrt`
* `Cslib.Complexity.SubexponentialSAT.sharpCountingExponent_le_interpolationScale`
* `Cslib.Complexity.SubexponentialSAT.two_pow_mul_sharpCountingExponent_le_interpolationScale`
* `Cslib.Complexity.SubexponentialSAT.one_le_sharpCountingExponent`
* `Cslib.Complexity.SubexponentialSAT.div_mul_clog_le_sharpCountingExponent`
* `Cslib.Complexity.SubexponentialSAT.exists_clogPow_le_sharpCountingExponent`

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix D.3 (p. 57) and
  Lemma D.2 (p. 56).
-/

public section

namespace Cslib.Complexity.SubexponentialSAT

/-- The arbitrary-density exponent of Appendix D.3, with the natural logarithm and the same shift
by sixteen as `interpolationScale`. -/
@[expose]
noncomputable def sharpCountingExponent (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log (Real.log ((n : ℝ) + 16)) / Real.sqrt (Real.log ((n : ℝ) + 16))

/-- The shifted exponent is zero at zero. -/
@[simp]
theorem sharpCountingExponent_zero : sharpCountingExponent 0 = 0 := by
  simp [sharpCountingExponent]

/-- The shifted exponent is nonnegative. -/
theorem sharpCountingExponent_nonneg (n : ℕ) : 0 ≤ sharpCountingExponent n := by
  unfold sharpCountingExponent
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_log_add_sixteen_pos n).le)
    (Real.sqrt_nonneg _)

/-- For `n ≥ 16`, the shifted exponent is at most twice the unshifted paper expression
`n log log n / √log n`. -/
theorem sharpCountingExponent_le_mul_log_log_div_sqrt {n : ℕ} (hn : 16 ≤ n) :
    sharpCountingExponent n ≤
      2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 2 < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hx).mpr <| by
    calc
      Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      _ < 3 * 3 := by gcongr <;> exact Real.exp_one_lt_three
      _ = 9 := by norm_num
      _ < (n : ℝ) := by exact_mod_cast (show (9 : ℕ) < n by omega)
  have hn20 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hshift : (n : ℝ) + 16 ≤ 2 * (n : ℝ) := by linarith
  have hlog2n : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ n)
  have hlogshift : Real.log ((n : ℝ) + 16) ≤ 2 * Real.log (n : ℝ) := by
    calc
      Real.log ((n : ℝ) + 16) ≤ Real.log (2 * (n : ℝ)) :=
        Real.log_le_log (by positivity) hshift
      _ = Real.log 2 + Real.log (n : ℝ) := Real.log_mul (by norm_num) (ne_of_gt hx)
      _ ≤ Real.log (n : ℝ) + Real.log (n : ℝ) := by linarith [hlog2n]
      _ = 2 * Real.log (n : ℝ) := by ring
  have hloglog : Real.log 2 ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by norm_num) hlog.le
  have hll : Real.log (Real.log ((n : ℝ) + 16)) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
    calc
      Real.log (Real.log ((n : ℝ) + 16)) ≤ Real.log (2 * Real.log (n : ℝ)) :=
        Real.log_le_log (log_add_sixteen_pos n) hlogshift
      _ = Real.log 2 + Real.log (Real.log (n : ℝ)) :=
        Real.log_mul (by norm_num) (ne_of_gt hlogpos)
      _ ≤ Real.log (Real.log (n : ℝ)) + Real.log (Real.log (n : ℝ)) := by linarith [hloglog]
      _ = 2 * Real.log (Real.log (n : ℝ)) := by ring
  have hsq : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log ((n : ℝ) + 16)) :=
    Real.sqrt_le_sqrt (Real.log_le_log hx (by linarith))
  unfold sharpCountingExponent
  have hden : 0 < Real.sqrt (Real.log ((n : ℝ) + 16)) :=
    Real.sqrt_pos.mpr (log_add_sixteen_pos n)
  have hden' : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlogpos
  have hratio :
      Real.log (Real.log ((n : ℝ) + 16)) / Real.sqrt (Real.log ((n : ℝ) + 16)) ≤
        2 * Real.log (Real.log (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) := by
    rw [div_le_div_iff₀ hden hden']
    calc
      Real.log (Real.log ((n : ℝ) + 16)) * Real.sqrt (Real.log (n : ℝ)) ≤
          2 * Real.log (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hll (Real.sqrt_nonneg _)
      _ ≤ 2 * Real.log (Real.log (n : ℝ)) * Real.sqrt (Real.log ((n : ℝ) + 16)) :=
        mul_le_mul_of_nonneg_left hsq
          (by nlinarith [hloglog, Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  calc
    (n : ℝ) * Real.log (Real.log ((n : ℝ) + 16)) / Real.sqrt (Real.log ((n : ℝ) + 16)) =
        (n : ℝ) * (Real.log (Real.log ((n : ℝ) + 16)) /
          Real.sqrt (Real.log ((n : ℝ) + 16))) := by ring
    _ ≤ (n : ℝ) * (2 * Real.log (Real.log (n : ℝ)) / Real.sqrt (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
    _ = 2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) := by ring

/-- The arbitrary-density exponent is at most the Section 6.4 interpolation scale. -/
theorem sharpCountingExponent_le_interpolationScale (n : ℕ) :
    sharpCountingExponent n ≤ interpolationScale n := by
  unfold sharpCountingExponent interpolationScale
  have hll : 1 ≤ Real.log (Real.log ((n : ℝ) + 16)) := (one_lt_log_log_add_sixteen n).le
  have hsqrt : 0 < Real.sqrt (Real.log ((n : ℝ) + 16)) :=
    Real.sqrt_pos.mpr (log_add_sixteen_pos n)
  rw [div_le_div_iff_of_pos_right hsqrt, pow_two]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (log_log_add_sixteen_pos n).le hll) (Nat.cast_nonneg _)

/-- For any natural coefficient `A`, `2 ^ (A * sharpCountingExponent n)` is at most
`2 ^ (A * interpolationScale n)`. -/
theorem two_pow_mul_sharpCountingExponent_le_interpolationScale (A n : ℕ) :
    (2 : ℝ) ^ ((A : ℝ) * sharpCountingExponent n) ≤
      (2 : ℝ) ^ ((A : ℝ) * interpolationScale n) :=
  Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_left (sharpCountingExponent_le_interpolationScale n) (Nat.cast_nonneg A))

/-- For `n ≥ 16`, the exponent is at least `1`. The comparison `n + 16 ≤ 2 ^ n` holds from
`n ≥ 5`; this proof uses `n + 16 ≤ 2 * n`. -/
theorem one_le_sharpCountingExponent {n : ℕ} (hn : 16 ≤ n) : 1 ≤ sharpCountingExponent n := by
  unfold sharpCountingExponent
  set L : ℝ := Real.log ((n : ℝ) + 16)
  have hL1 : 1 < L := one_lt_log_add_sixteen n
  have hll : 1 ≤ Real.log L := (one_lt_log_log_add_sixteen n).le
  have hL0 : 0 < L := lt_trans zero_lt_one hL1
  have hden : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
  have hsqrt : Real.sqrt L ≤ L := (Real.sqrt_le_left hL0.le).mpr (by nlinarith [hL1])
  have h2n : n + 16 ≤ 2 ^ n := by
    have hmul : 2 * n ≤ 2 ^ n := (Nat.two_mul_lt_two_pow (by omega : 3 ≤ n)).le
    exact (by omega : n + 16 ≤ 2 * n).trans hmul
  have hexp : ((2 ^ n : ℕ) : ℝ) ≤ Real.exp n := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc
      ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by norm_cast
      _ ≤ (Real.exp 1) ^ n := by gcongr
      _ = Real.exp n := by rw [← Real.exp_natCast_mul]; simp
  have hcast : (n : ℝ) + 16 ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h2n
  have hLn : L ≤ n := (Real.log_le_iff_le_exp (by positivity)).mpr (hcast.trans hexp)
  rw [le_div_iff₀ hden]
  calc
    (1 : ℝ) * Real.sqrt L ≤ L := by simpa using hsqrt
    _ ≤ (n : ℝ) := hLn
    _ ≤ (n : ℝ) * Real.log L := le_mul_of_one_le_right (Nat.cast_nonneg n) hll

/-! ### Comparing the Lemma D.2 size with the exponent -/

private theorem half_le_sq_sqrt {m : ℕ} (hm : 2 ≤ Nat.sqrt m) :
    m ≤ 2 * Nat.sqrt m ^ 2 := by
  have hlt : m + 1 ≤ (Nat.sqrt m + 1) ^ 2 := Nat.succ_le_of_lt (Nat.lt_succ_sqrt' m)
  have hexp : (Nat.sqrt m + 1) ^ 2 = Nat.sqrt m ^ 2 + 2 * Nat.sqrt m + 1 := by ring
  have hsq : 2 * Nat.sqrt m ≤ Nat.sqrt m ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hm
  omega

/-- For `16 ≤ n < 2 ^ 14`, `n ⌈log₂ ⌈log₂ n⌉⌉ / √⌊log₂ n⌋ ≤ 16 · sharpCountingExponent n`. -/
private theorem div_mul_clog_le_below_two_pow_fourteen {n : ℕ} (hn : 16 ≤ n) (hn16 : n < 16384) :
    ((n * Nat.clog 2 (Nat.clog 2 n) : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n)) ≤
      16 * sharpCountingExponent n := by
  have hnu : Nat.clog 2 (Nat.clog 2 n) ≤ 4 := by
    have hlam : Nat.clog 2 n ≤ 14 := Nat.clog_le_of_le_pow (by omega : n ≤ 2 ^ 14)
    exact Nat.clog_le_of_le_pow (by omega : Nat.clog 2 n ≤ 2 ^ 4)
  have hs : 2 ≤ Nat.sqrt (Nat.log 2 n) :=
    Nat.le_sqrt.mpr (Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 4 ≤ n))
  set s := Nat.sqrt (Nat.log 2 n)
  set X : ℝ := Real.log ((n : ℝ) + 16)
  have hleft : ((n * Nat.clog 2 (Nat.clog 2 n) : ℕ) : ℝ) / (s : ℝ) ≤ 2 * (n : ℝ) := by
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < s by omega))]
    exact_mod_cast (by nlinarith : n * Nat.clog 2 (Nat.clog 2 n) ≤ 2 * n * s)
  have hden : 0 < Real.sqrt X := Real.sqrt_pos.mpr (log_add_sixteen_pos n)
  have hsqrt : Real.sqrt X ≤ 4 := by
    have hbound : (n : ℝ) + 16 ≤ (2 ^ 15 : ℕ) := by
      exact_mod_cast (by omega : n + 16 ≤ 2 ^ 15)
    have hX : X ≤ 15 * Real.log 2 :=
      calc X ≤ Real.log ((2 ^ 15 : ℕ) : ℝ) := Real.log_le_log (by positivity) hbound
        _ = 15 * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
    exact (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 4)).mpr
      (by nlinarith [hX, Real.log_two_lt_d9])
  have hll : 1 ≤ Real.log X := (one_lt_log_log_add_sixteen n).le
  unfold sharpCountingExponent
  refine hleft.trans ?_
  rw [show 16 * ((n : ℝ) * Real.log X / Real.sqrt X) =
      (16 * (n : ℝ) * Real.log X) / Real.sqrt X by ring, le_div_iff₀ hden]
  nlinarith [hsqrt, hll]

/-- For `n ≥ 2 ^ 14`, `X ≤ 2 ⌊log₂ n⌋` gives `√X ≤ 2 √⌊log₂ n⌋`. -/
private theorem div_mul_clog_le_of_two_pow_fourteen_le {n : ℕ} (hn : 16384 ≤ n) :
    ((n * Nat.clog 2 (Nat.clog 2 n) : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n)) ≤
      16 * sharpCountingExponent n := by
  obtain ⟨_, _, hXlam, hnu⟩ := ReplacementParams.log_add_sixteen_bounds hn
  set s := Nat.sqrt (Nat.log 2 n)
  set X : ℝ := Real.log ((n : ℝ) + 16)
  set L : ℝ := Real.log X
  have hs2 : 2 ≤ s :=
    Nat.le_sqrt.mpr (Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 4 ≤ n))
  have hlam : Nat.clog 2 n ≤ 2 * Nat.log 2 n := by
    have h1 : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (b := 2) one_lt_two n).le
    omega
  have hsqrt : Real.sqrt X ≤ 2 * (s : ℝ) := by
    have hlog : (Nat.log 2 n : ℝ) ≤ 2 * (s : ℝ) ^ 2 := by exact_mod_cast half_le_sq_sqrt hs2
    have hX : X ≤ 2 * (Nat.log 2 n : ℝ) := hXlam.trans (by exact_mod_cast hlam)
    exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith : X ≤ (2 * (s : ℝ)) ^ 2)
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hden : 0 < Real.sqrt X := Real.sqrt_pos.mpr (log_add_sixteen_pos n)
  calc
    ((n * Nat.clog 2 (Nat.clog 2 n) : ℕ) : ℝ) / (s : ℝ) ≤
        (n : ℝ) * (4 * L) * (s : ℝ)⁻¹ := by
      rw [Nat.cast_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnu (Nat.cast_nonneg _))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (n : ℝ) * (4 * L) * (2 / Real.sqrt X) := by
      refine mul_le_mul_of_nonneg_left ?_ (by nlinarith [log_log_add_sixteen_pos n])
      rw [inv_eq_one_div, div_le_div_iff₀ hspos hden]
      nlinarith [hsqrt]
    _ = 8 * ((n : ℝ) * L / Real.sqrt X) := by ring
    _ ≤ 16 * sharpCountingExponent n := by
      have hLpos : 0 < L := log_log_add_sixteen_pos n
      have h8 : 8 * ((n : ℝ) * L / Real.sqrt X) ≤ 16 * ((n : ℝ) * L / Real.sqrt X) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      simpa [sharpCountingExponent, X, L] using h8

/-- **Lemma D.2's size is `O` of the arbitrary-density exponent.** For `n ≥ 16`,
`n ⌈log₂ ⌈log₂ n⌉⌉ / √⌊log₂ n⌋ ≤ 16 * sharpCountingExponent n`. -/
theorem div_mul_clog_le_sharpCountingExponent {n : ℕ} (hn : 16 ≤ n) :
    ((n * Nat.clog 2 (Nat.clog 2 n) : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n)) ≤
      16 * sharpCountingExponent n := by
  rcases lt_or_ge n 16384 with hlt | hge
  · exact div_mul_clog_le_below_two_pow_fourteen hn hlt
  · exact div_mul_clog_le_of_two_pow_fourteen_le hge

/-- A fixed power of `⌈log₂ (n + 2)⌉` is `O(sharpCountingExponent n + 1)`. -/
theorem exists_clogPow_le_sharpCountingExponent (D : ℕ) :
    ∃ C : ℕ, ∀ n, (Nat.clog 2 (n + 2) : ℝ) ^ D ≤
      (C : ℝ) * (sharpCountingExponent n + 1) := by
  let M := max 5 (4 * (D + 1) ^ 2)
  let Cnat := (M + 3) ^ D
  refine ⟨max 64 Cnat, fun n => ?_⟩
  have hone : (1 : ℝ) ≤ sharpCountingExponent n + 1 :=
    le_add_of_nonneg_left (sharpCountingExponent_nonneg n)
  by_cases hbig : 2 ^ M ≤ n
  · have h16 : 16 ≤ n := by
      have h32 : 2 ^ 5 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      omega
    set lam := Nat.clog 2 n
    have hlam : M ≤ lam := by nat_log
    have hpred : 2 ^ (lam - 1) < n := by nat_log
    have hclog : Nat.clog 2 (n + 2) ≤ lam + 1 := by nat_log
    have h2 : 2 ≤ lam := (by decide : 2 ≤ 5).trans ((Nat.le_max_left _ _).trans hlam)
    have hsle : Nat.sqrt (Nat.log 2 n) ≤ lam + 1 :=
      (Nat.sqrt_le_self _).trans ((Nat.log_le_clog 2 n).trans (Nat.le_succ _))
    have hpow : (lam + 1) ^ (D + 1) ≤ 2 ^ (lam + 1) :=
      Nat.pow_le_two_pow (by omega : 1 ≤ D + 1) (by omega : 4 * (D + 1) ^ 2 ≤ lam + 1)
    have hsplit : 2 ^ (lam + 1) = 4 * 2 ^ (lam - 1) := by
      have : lam + 1 = lam - 1 + 2 := by omega
      rw [this, pow_add, pow_two]; ring
    have hmul : (lam + 1) ^ D * Nat.sqrt (Nat.log 2 n) ≤ 4 * n * Nat.clog 2 lam := by
      calc (lam + 1) ^ D * Nat.sqrt (Nat.log 2 n) ≤ (lam + 1) ^ (D + 1) := by
            rw [pow_succ]; exact Nat.mul_le_mul_left _ hsle
        _ ≤ 2 ^ (lam + 1) := hpow
        _ = 4 * 2 ^ (lam - 1) := hsplit
        _ ≤ 4 * n := Nat.mul_le_mul_left _ hpred.le
        _ ≤ 4 * n * Nat.clog 2 lam := Nat.le_mul_of_pos_right _
            (Nat.succ_le_of_lt (Nat.clog_pos one_lt_two h2))
    have hsize := div_mul_clog_le_sharpCountingExponent h16
    have hspos : (0 : ℝ) < Nat.sqrt (Nat.log 2 n) := by
      exact_mod_cast Nat.sqrt_pos.mpr (Nat.le_log_of_pow_le one_lt_two (by omega : 2 ≤ n))
    calc ((Nat.clog 2 (n + 2) : ℕ) : ℝ) ^ D ≤ ((lam + 1 : ℕ) : ℝ) ^ D := by
          exact_mod_cast Nat.pow_le_pow_left hclog D
      _ ≤ 4 * (((n * Nat.clog 2 lam : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n))) := by
          rw [show 4 * (((n * Nat.clog 2 lam : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n))) =
              (4 * ((n * Nat.clog 2 lam : ℕ) : ℝ)) / ↑(Nat.sqrt (Nat.log 2 n)) by ring,
            le_div_iff₀ hspos]
          exact_mod_cast (by simpa [Nat.mul_assoc] using hmul)
      _ ≤ 64 * sharpCountingExponent n := by
          nlinarith [hsize]
      _ ≤ ((max 64 Cnat : ℕ) : ℝ) * (sharpCountingExponent n + 1) := by
          have hC : (64 : ℝ) ≤ ((max 64 Cnat : ℕ) : ℝ) := by exact_mod_cast Nat.le_max_left _ _
          nlinarith [sharpCountingExponent_nonneg n, hC]
  · have hclog : Nat.clog 2 (n + 2) ≤ M + 3 := by
      have hle : n + 2 ≤ 2 ^ (M + 2) := by
        calc n + 2 ≤ 2 ^ M + 1 := by omega
          _ ≤ 2 ^ (M + 1) := by rw [pow_succ]; omega
          _ ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.clog_le_of_le_pow hle).trans (by omega)
    calc ((Nat.clog 2 (n + 2) : ℕ) : ℝ) ^ D ≤ (Cnat : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_left hclog D
      _ ≤ ((max 64 Cnat : ℕ) : ℝ) := by exact_mod_cast Nat.le_max_right 64 Cnat
      _ ≤ ((max 64 Cnat : ℕ) : ℝ) * (sharpCountingExponent n + 1) :=
          le_mul_of_one_le_right (by positivity) hone

end Cslib.Complexity.SubexponentialSAT
