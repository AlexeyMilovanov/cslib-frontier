/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Mod6.ModSixOR
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

/-!
# The mod-6 degree of OR is logarithmic

This file is a step toward the modulus-six case of [TardosBarrington1998], §2, Theorem 6, and
not the cited result: that objective stays open in #14022 until its statement is checked against
the source. After the source's bound `n < (d + 1) + 2 ∑_{i=1}^{d} (d + 1 - i) C(d + 1, i)` and its
degree bound `(1 - o(1)) log₂ n`, it derives both forms from the stronger original bound
`Cslib.Circuits.Boolean.Mod6.card_le_of_weakOR_mod6`, together with an explicit logarithmic
inequality and the `Ω(log n)` bound in `Asymptotics.IsBigO` form.

## Main results

* `card_lt_sum_choose_of_weakOR_mod6`: the arity bound in the form of [TardosBarrington1998], §2,
  for the modulus six.
* `card_lt_two_pow_of_weakOR_mod6`: `n < 2 ^ (d + log₂ (3d + 5))`.
* `log_isBigO_of_weakOR_mod6`: along any family, `log n = O(d n)`, that is, `d n = Ω(log n)`.
* `eventually_le_of_weakOR_mod6`: along any family, `(1 - ε) log₂ n ≤ d n` for large `n`.
-/

public section

namespace Cslib.Circuits.Boolean.Mod6

open Finset Filter Asymptotics

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The weighted binomial sum in Tardos–Barrington's bound, in closed form. -/
private lemma sum_choose_eq (d : ℕ) :
    (d + 1) + ∑ i ∈ Icc 1 d, (d + 1 - i) * (d + 1).choose i = (d + 1) * 2 ^ d := by
  have hrefl : ∑ i ∈ range (d + 2), (d + 1 - i) * (d + 1).choose i =
      ∑ i ∈ range (d + 2), i * (d + 1).choose i := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ d + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [show d + 2 - 1 - i = d + 1 - i by omega, Nat.choose_symm hi,
      show d + 1 - (d + 1 - i) = i by omega]
  have hsplit : ∑ i ∈ range (d + 2), (d + 1 - i) * (d + 1).choose i =
      (d + 1) + ∑ i ∈ Icc 1 d, (d + 1 - i) * (d + 1).choose i := by
    rw [sum_range_succ, sum_range_succ', Nat.sub_self, zero_mul, add_zero, Nat.choose_zero_right,
      mul_one, Nat.sub_zero, add_comm, ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, add_comm 1]
  rw [← hsplit, hrefl, Nat.sum_range_mul_choose, Nat.add_sub_cancel]

/-- A step toward [TardosBarrington1998], §2, Theorem 6 for the modulus six, and not the cited
result; it follows the form of the source's Lemmas 3 and 5. A polynomial over `ZMod 6` of
total degree at most `d` that weakly represents `OR` has fewer than
`k + 2 ∑_{i=1}^{d} (d + 1 - i) C(k, i)` variables, where `k = d + 1`.

In the source, Theorem 6 bounds the largest arity `n(m, d)` of `OR` that is weakly representable
in degree `d` modulo `m`. For `m = 6` its proof takes the prime power `p₁ = 3`, `q = 2` and
`k = n(2, d) + 1 = d + 1`, and Lemma 5 gives
`n(6, d) < k + (p₁ - 1) ∑_{i=1}^{d} (d + 1 - i) C(k, i)`.
Here the arity is `Fintype.card ι` for an arbitrary finite variable type, and the degree is the
total degree of a multivariate polynomial evaluated at Boolean points, so the statement covers
every polynomial the source considers. The proof does not follow the source's restriction
argument: it derives the bound from `card_le_of_weakOR_mod6`, whose leading term is three quarters
of the source's. The issue tracking this result cites §3. In the source, §3 (Open problems)
contains the quadratic bounds 20 and 18, while the general-degree bound is in §2. -/
theorem card_lt_sum_choose_of_weakOR_mod6 {d : ℕ} (P : MvPolynomial ι (ZMod 6))
    (hdeg : P.totalDegree ≤ d) (hW : WeaklyRepresentsOR P) :
    Fintype.card ι < (d + 1) + 2 * ∑ i ∈ Icc 1 d, (d + 1 - i) * (d + 1).choose i := by
  have h := card_le_of_weakOR_mod6 P hdeg hW
  have hs := sum_choose_eq d
  have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [pow_zero, mul_one] at h
    omega
  · nlinarith

/-- An explicit logarithmic form: `n < 2 ^ (d + log₂ (3d + 5))`. -/
theorem card_lt_two_pow_of_weakOR_mod6 {d : ℕ} (P : MvPolynomial ι (ZMod 6))
    (hdeg : P.totalDegree ≤ d) (hW : WeaklyRepresentsOR P) :
    Fintype.card ι < 2 ^ (d + Nat.log 2 (3 * d + 5)) := by
  have h := card_le_of_weakOR_mod6 P hdeg hW
  have hlog := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (3 * d + 5)
  have : 2 * Fintype.card ι < 2 * 2 ^ (d + Nat.log 2 (3 * d + 5)) := by
    calc 2 * Fintype.card ι < (3 * d + 5) * 2 ^ d := by omega
      _ ≤ 2 ^ (Nat.log 2 (3 * d + 5) + 1) * 2 ^ d := Nat.mul_le_mul_right _ hlog.le
      _ = 2 * 2 ^ (d + Nat.log 2 (3 * d + 5)) := by ring
  omega

/-- A weak representation in degree `d` has fewer than `4 ^ (d + 1)` variables. -/
private lemma card_lt_four_pow {d : ℕ} (P : MvPolynomial ι (ZMod 6))
    (hdeg : P.totalDegree ≤ d) (hW : WeaklyRepresentsOR P) :
    Fintype.card ι < 4 ^ (d + 1) := by
  have h := card_le_of_weakOR_mod6 P hdeg hW
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h4 : 4 ^ (d + 1) = 4 * 2 ^ d * 2 ^ d := by
    rw [pow_succ, show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
    ring
  rw [h4]
  nlinarith

/-- A weak representation of `OR` on a nonempty variable set has positive degree. -/
private lemma one_le_of_weakOR_mod6 {d : ℕ} (P : MvPolynomial ι (ZMod 6))
    (hdeg : P.totalDegree ≤ d) (hW : WeaklyRepresentsOR P) (hn : 1 ≤ Fintype.card ι) :
    1 ≤ d := by
  have h := card_le_of_weakOR_mod6 P hdeg hW
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [pow_zero, mul_one] at h
    omega
  · exact hd

variable (d : ℕ → ℕ) (P : (n : ℕ) → MvPolynomial (Fin n) (ZMod 6))

/-- A step toward [TardosBarrington1998], §2, Theorem 6 for the modulus six, and not the cited
result: the degree is `Ω(log n)`. Along any family of polynomials over `ZMod 6` in
`n` variables of total degree at most `d n` that weakly represent `OR`, `log n = O(d n)`. -/
theorem log_isBigO_of_weakOR_mod6 (hdeg : ∀ n, (P n).totalDegree ≤ d n)
    (hW : ∀ n, WeaklyRepresentsOR (P n)) :
    (fun n : ℕ => Real.log n) =O[atTop] fun n => (d n : ℝ) := by
  refine IsBigO.of_bound (2 * Real.log 4) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcard : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  have hd1 : (1 : ℝ) ≤ d n := by exact_mod_cast one_le_of_weakOR_mod6 (P n) (hdeg n) (hW n) hcard
  have hlt : (n : ℝ) < 4 ^ (d n + 1) := by
    exact_mod_cast (Fintype.card_fin n ▸ card_lt_four_pow (P n) (hdeg n) (hW n))
  have hlog : Real.log n < (d n + 1) * Real.log 4 := by
    have hp : Real.log ((4 : ℝ) ^ (d n + 1)) = (d n + 1) * Real.log 4 := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [← hp]
    exact Real.log_lt_log (by exact_mod_cast hn) (by exact_mod_cast hlt)
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hn)),
    Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- A step toward [TardosBarrington1998], §2, Theorem 6 for the modulus six, and not the cited
result: its asymptotic form, after the source. Along any family of polynomials over `ZMod 6`
in `n` variables of total degree at most `d n` that weakly represent `OR`, `(1 - ε) log₂ n ≤ d n`
for every `ε > 0` and all large `n`. The source states this as `δ(OR, 6) ≥ (1 - o(1)) log n`,
with `1 / (p - 1) = 1` for the smallest maximal prime power divisor `p = 2`. -/
theorem eventually_le_of_weakOR_mod6 (hdeg : ∀ n, (P n).totalDegree ≤ d n)
    (hW : ∀ n, WeaklyRepresentsOR (P n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * Real.logb 2 n ≤ d n := by
  -- The term `log₂ (3D + 5)` is eventually at most `ε D`.
  have hsmall : ∀ᶠ D : ℕ in atTop, Real.logb 2 (3 * D + 5) ≤ ε * D := by
    have ho := Real.isLittleO_log_id_atTop.def (c := ε * Real.log 2 / 4)
      (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
    have ht : Tendsto (fun D : ℕ => (3 * D + 5 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ 5
        (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    filter_upwards [ht.eventually ho, eventually_ge_atTop 5] with D hD h5
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h5' : (5 : ℝ) ≤ D := by exact_mod_cast h5
    rw [Real.logb, div_le_iff₀ hl2]
    simp only [id, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * D + 5)] at hD
    have hlog0 : 0 ≤ Real.log (3 * D + 5) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hlog0] at hD
    nlinarith
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp hsmall
  -- The degree is eventually at least `D₀`, since `n < 4 ^ (d n + 1)`.
  filter_upwards [eventually_ge_atTop (4 ^ (D₀ + 1)), eventually_ge_atTop 1] with n hn hn1
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hD : D₀ ≤ d n := by
    by_contra hlt
    have h4 := hcard ▸ card_lt_four_pow (P n) (hdeg n) (hW n)
    have : 4 ^ (d n + 1) ≤ 4 ^ (D₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlt : (n : ℝ) < 2 ^ ((d n : ℝ) + Real.logb 2 (3 * d n + 5)) := by
    have h2 := hcard ▸ card_lt_two_pow_of_weakOR_mod6 (P n) (hdeg n) (hW n)
    have hlog : (Nat.log 2 (3 * d n + 5) : ℝ) ≤ Real.logb 2 (3 * d n + 5) := by
      exact_mod_cast Real.natLog_le_logb (3 * d n + 5) 2
    calc (n : ℝ) < (2 : ℝ) ^ (d n + Nat.log 2 (3 * d n + 5)) := by exact_mod_cast h2
      _ = 2 ^ ((d n : ℝ) + (Nat.log 2 (3 * d n + 5) : ℝ)) := by
        rw [← Real.rpow_natCast]
        push_cast
        rfl
      _ ≤ 2 ^ ((d n : ℝ) + Real.logb 2 (3 * d n + 5)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlogb : Real.logb 2 n < d n + Real.logb 2 (3 * d n + 5) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num) (by exact_mod_cast hn1)).mpr hlt
  have hsm := hD₀ (d n) hD
  have hnn : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
  have hd0 : (0 : ℝ) ≤ d n := Nat.cast_nonneg _
  rcases le_or_gt 1 ε with h1 | h1
  · nlinarith
  · have h2 : (1 - ε) * Real.logb 2 n ≤ (1 - ε) * ((1 + ε) * d n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [mul_nonneg (mul_nonneg hε.le hε.le) hd0]

end Cslib.Circuits.Boolean.Mod6
