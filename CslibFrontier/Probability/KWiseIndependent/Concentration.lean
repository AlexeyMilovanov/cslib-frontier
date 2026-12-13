/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Finset.Expect
public import CslibFrontier.Init
public import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Probability.KWiseIndependent.Moments
import CslibFrontier.Probability.KWiseIndependent.Restriction
import Mathlib.Algebra.BigOperators.Balance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance-sensitive moment concentration under `k`-wise independence

For a `2m`-wise independent hash family `h : ι → X → Y` (`Cslib.Probability.IsKWiseIndependentHash`)
and `[0, 1]`-valued score functions `g z : Y → ℝ` on a finite set `R : Finset X` whose total mean
`∑ z ∈ R, 𝔼 y, g z y` is at most `μ`, `IsKWiseIndependentHash.expect_sum_pow_le` in
`CslibFrontier.Probability.KWiseIndependent` bounds the `2m`-th central moment by
`m ^ (2 * m) * (#R) ^ m`, scaling with the number of summands `#R` rather than `μ`. When individual
means are small (`μ ≪ #R`, such as indicator variables for balls landing in one of many bins), that
bound loses the `μ / #R` variance factor.

This module proves an elementary variance-sensitive `2m`-th central moment bound and Markov tail
inequalities in the spirit of the limited-independence moment method of Bellare and Rompel
[BellareRompel1994] and Theorem 5 of Schmidt, Siegel, and Srinivasan
[SchmidtSiegelSrinivasan1995]:
* Grouping `2m`-tuples `t : Fin (2 * m) → R` by image cardinality `r = #(univ.image t) ∈ [1, m]`,
  every tuple whose image has a singleton fiber has zero centered expectation, while on every tuple
  where each distinct coordinate appears `c ≥ 2` times we have
  `|𝔼 y, (g z y - 𝔼 y', g z y') ^ c| ≤ 𝔼 y, g z y`.
* Counting `r`-image tuples with product weight via `r ^ r ≤ 3 ^ r * r!`
  (`Nat.pow_self_le_three_pow_mul_factorial`) and summing a geometric factor `(1 / 2) ^ (m - r)`
  when `2 * m ≤ 3 * μ` yields
  `𝔼 i, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * m) ≤ 2 * (3 * m * μ) ^ m`
  (`expect_sum_sub_expect_pow_le`) and tail density at most `2 * (3 * m * μ / a ^ 2) ^ m`
  (`dens_abs_sum_sub_expect_le`).

For centered `[-1, 1]`-valued random variables with heterogeneous per-coordinate variance bounds
`v x` or small total mean where `2 * m ≤ 3 * μ` does not hold, see
`CslibFrontier.Probability.KWiseIndependent.VarianceTail` (`expect_sum_pow_le_of_sq_le`,
`dens_filter_le_abs_sum_of_sq_le`, `dens_filter_le_abs_sum_sub_expect_of_Icc`), which drops the
`1 / r!` symmetry factor and `2 * m ≤ 3 * μ` hypothesis at the cost of an extra factor of `m` inside
the base (`m * (m ^ 2 * max (∑ x ∈ S, v x) 1 / a ^ 2) ^ m`).

## Main results

* `Cslib.Probability.abs_expect_sub_expect_pow_le`: for `g : Y → [0, 1]` and `2 ≤ c`,
  `|𝔼 y, (g y - 𝔼 y', g y') ^ c| ≤ 𝔼 y, g y`.
* `Cslib.Probability.expect_sum_sub_expect_pow_le`: variance-sensitive `2m`-th central moment bound
  for `[0, 1]`-valued sums under `2m`-wise independence.
* `Cslib.Probability.dens_abs_sum_sub_expect_le`: Markov tail bound
  `2 * (3 * m * μ / a ^ 2) ^ m` for `2m`-wise independent `[0, 1]` sums.
* `Cslib.Probability.dens_abs_sum_sub_expect_le_two_pow`: exponential `2 * (1 / 2) ^ m`
  specialization when `6 * m * μ ≤ a ^ 2` and `a ≤ μ`.
* `Cslib.Probability.IsKWiseIndependentHash.dens_miss_target_set_le`: an exponential miss bound
  for sampling a target set with a limited-independence hash family.
* `Cslib.Probability.dens_abs_sum_restrict_sub_expect_le`: `2m`-th moment tail bound for sums of
  `[0, 1]`-valued functions of pairwise disjoint hash restrictions `(B b).restrict (h θ)` of size
  at most `K` under `(2 * m * K)`-wise independence.
* `Cslib.Probability.dens_kWise_heavyBucket_le`: union bound for `t`-element bucket load under
  `k`-wise independence.
* `Cslib.Probability.dens_kWise_weightedBucket_le`: moment-concentration union bound for weighted
  bucket sums under `(2 * m)`-wise independence.

## References

* [J. P. Schmidt, A. Siegel, and A. Srinivasan, *Chernoff–Hoeffding Bounds for Applications with
  Limited Independence*][SchmidtSiegelSrinivasan1995]
* [M. Bellare and J. Rompel, *Randomness-Efficient Oblivious Sampling*][BellareRompel1994]
* [S. P. Vadhan, *Pseudorandomness*, Section 3.5][Vadhan2012]
-/

public section

namespace Cslib.Probability

open Finset Fintype
open scoped BigOperators

/-- For any `[0, 1]`-valued random variable `g : Y → ℝ` on a nonempty finite type `Y` and exponent
`2 ≤ c`, the `c`-th centered moment satisfies `|𝔼 y, (g y - 𝔼 y', g y') ^ c| ≤ 𝔼 y, g y`. -/
theorem abs_expect_sub_expect_pow_le {Y : Type*} [Fintype Y] [Nonempty Y]
    (g : Y → ℝ) (hg : ∀ y, g y ∈ Set.Icc 0 1) {c : ℕ} (hc : 2 ≤ c) :
    |𝔼 y, (g y - 𝔼 y', g y') ^ c| ≤ 𝔼 y, g y := by
  set p : ℝ := 𝔼 y, g y
  have hp0 : 0 ≤ p := expect_nonneg fun y _ => (hg y).1
  have hp1 : p ≤ 1 := expect_le univ_nonempty fun y _ => (hg y).2
  have hz1 (y : Y) : |g y - p| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hg y).1], by linarith [(hg y).2]⟩
  calc |𝔼 y, (g y - p) ^ c|
      ≤ (𝔼 y, (g y - p) ^ 2) * (1 : ℝ) ^ (c - 2) := abs_expect_pow_le_mul_pow hz1 hc
    _ ≤ 𝔼 y, (g y - 2 * p * g y + p ^ 2) := by
        rw [one_pow, mul_one]
        exact expect_le_expect fun y _ => by nlinarith [(hg y).1, (hg y).2]
    _ = p - 2 * p * p + p ^ 2 := by
        rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const]
    _ ≤ p := by nlinarith

/-- **Variance-sensitive `2m`-th central moment bound under `2m`-wise independence**
(cf. [BellareRompel1994]; [SchmidtSiegelSrinivasan1995, Theorem 5]): for `1 ≤ m`, a `2m`-wise
independent family `h : ι → X → Y`, scores `g z : Y → [0, 1]` on `R : Finset X` with total mean at
most `μ`, and `2 * m ≤ 3 * μ`,
`𝔼 i, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * m) ≤ 2 * (3 * m * μ) ^ m`. -/
theorem expect_sum_sub_expect_pow_le {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {m : ℕ} (hm : 1 ≤ m) {h : ι → X → Y}
    (hh : IsKWiseIndependentHash (2 * m) h) (R : Finset X) (g : X → Y → ℝ)
    (hg : ∀ z ∈ R, ∀ y, g z y ∈ Set.Icc 0 1) {μ : ℝ}
    (hmean : ∑ z ∈ R, (𝔼 y, g z y) ≤ μ) (hmμ : 2 * (m : ℝ) ≤ 3 * μ) :
    𝔼 i, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * m) ≤ 2 * (3 * (m : ℝ) * μ) ^ m := by
  let p (z : X) : ℝ := 𝔼 y, g z y
  have hsum_p0 : 0 ≤ ∑ z ∈ R, p z :=
    sum_nonneg fun z hz => expect_nonneg fun y _ => (hg z hz y).1
  have hμ0 : 0 ≤ μ := hsum_p0.trans hmean
  have hbase : 𝔼 i, (∑ z ∈ R, (g z (h i z) - p z)) ^ (2 * m) ≤
      ∑ r ∈ range (m + 1),
        (r : ℝ) ^ (2 * m) / r.factorial * 1 ^ (2 * (m - r)) * (∑ z ∈ R, p z) ^ r :=
    expect_sum_pow_two_mul_le R m (fun z i => g z (h i z) - p z)
      (fun z c => 𝔼 y, (g z y - p z) ^ c) p 1
      (fun _ _ hT c => hh.expect_prod hT fun z y => (g z y - p z) ^ c z)
      (fun z _ => by
        simp only [pow_one, p]
        exact Fintype.expect_balance (g z))
      (fun z hz c hc _ => by
        simpa only [one_pow, mul_one] using abs_expect_sub_expect_pow_le (g z) (hg z hz) hc)
  rw [sum_range_succ'] at hbase
  simp only [one_pow, mul_one, Nat.cast_zero, zero_pow (show 2 * m ≠ 0 by omega),
    zero_div, zero_mul, add_zero] at hbase
  have hr_bound : ∀ k ∈ range m,
      ((k + 1 : ℕ) : ℝ) ^ (2 * m) / ((k + 1).factorial : ℝ) * (∑ z ∈ R, p z) ^ (k + 1) ≤
        ((1 : ℝ) / 2) ^ (m - 1 - k) * (3 * (m : ℝ) * μ) ^ m := fun k hk => by
    have hkm : k + 1 ≤ m := Nat.succ_le_of_lt (mem_range.1 hk)
    have hr_pow : (k + 1) ^ (2 * m) ≤
        3 ^ (k + 1) * (k + 1).factorial * m ^ (2 * m - (k + 1)) := by
      rw [← Nat.add_sub_cancel' (by omega : k + 1 ≤ 2 * m), pow_add, Nat.add_sub_cancel_left]
      gcongr
      exact Nat.pow_self_le_three_pow_mul_factorial (k + 1)
    have hdiv : ((k + 1 : ℕ) : ℝ) ^ (2 * m) / ((k + 1).factorial : ℝ) ≤
        (3 : ℝ) ^ (k + 1) * (m : ℝ) ^ (2 * m - (k + 1)) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k + 1).factorial)]
      calc ((k + 1 : ℕ) : ℝ) ^ (2 * m)
          ≤ ((3 ^ (k + 1) * (k + 1).factorial * m ^ (2 * m - (k + 1)) : ℕ) : ℝ) := by
            exact_mod_cast hr_pow
        _ = _ := by
            push_cast
            ring
    have hmμ' : (m : ℝ) ≤ 1 / 2 * (3 * μ) := by linarith
    have hsub_eq : m - (k + 1) = m - 1 - k := by omega
    calc ((k + 1 : ℕ) : ℝ) ^ (2 * m) / ((k + 1).factorial : ℝ) * (∑ z ∈ R, p z) ^ (k + 1)
        ≤ (3 : ℝ) ^ (k + 1) * (m : ℝ) ^ (2 * m - (k + 1)) * μ ^ (k + 1) := by gcongr
      _ = (m : ℝ) ^ m * ((m : ℝ) ^ (m - (k + 1)) * (3 * μ) ^ (k + 1)) := by
          rw [show 2 * m - (k + 1) = m + (m - (k + 1)) by omega, pow_add, mul_pow]
          ring
      _ ≤ (m : ℝ) ^ m * ((1 / 2 * (3 * μ)) ^ (m - (k + 1)) * (3 * μ) ^ (k + 1)) := by gcongr
      _ = ((1 : ℝ) / 2) ^ (m - 1 - k) * (3 * (m : ℝ) * μ) ^ m := by
          rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hkm, hsub_eq, mul_pow]
          ring
  calc 𝔼 i, (∑ z ∈ R, (g z (h i z) - p z)) ^ (2 * m)
      ≤ ∑ k ∈ range m, ((1 : ℝ) / 2) ^ (m - 1 - k) * (3 * (m : ℝ) * μ) ^ m :=
        hbase.trans (sum_le_sum hr_bound)
    _ = (∑ k ∈ range m, ((1 : ℝ) / 2) ^ k) * (3 * (m : ℝ) * μ) ^ m := by
        rw [← sum_mul, sum_range_reflect (fun k => ((1 : ℝ) / 2) ^ k) m]
    _ ≤ 2 * (3 * (m : ℝ) * μ) ^ m := by
        gcongr
        exact sum_geometric_two_le m

/-- **Markov tail bound for `2m`-wise independent `[0, 1]` sums**
(cf. [SchmidtSiegelSrinivasan1995, Theorem 5]): when `1 ≤ m`, `2 * m ≤ 3 * μ`, and `0 < a`, the sum
`∑ z ∈ R, g z (h i z)` deviates from its mean by at least `a` with seed density at most
`2 * (3 * m * μ / a ^ 2) ^ m`. -/
theorem dens_abs_sum_sub_expect_le {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {m : ℕ} (hm : 1 ≤ m) {h : ι → X → Y}
    (hh : IsKWiseIndependentHash (2 * m) h) (R : Finset X) (g : X → Y → ℝ)
    (hg : ∀ z ∈ R, ∀ y, g z y ∈ Set.Icc 0 1) {μ a : ℝ}
    (hmean : ∑ z ∈ R, (𝔼 y, g z y) ≤ μ) (hmμ : 2 * (m : ℝ) ≤ 3 * μ) (ha : 0 < a) :
    (dens {i | a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)|} : ℝ) ≤
      2 * (3 * (m : ℝ) * μ / a ^ 2) ^ m := by
  calc (dens {i | a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)|} : ℝ)
      ≤ (𝔼 i, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * m)) / a ^ (2 * m) :=
        dens_le_abs_le_expect_pow_two_mul_div _ m ha
    _ ≤ 2 * (3 * (m : ℝ) * μ) ^ m / a ^ (2 * m) :=
        div_le_div_of_nonneg_right
          (expect_sum_sub_expect_pow_le hm hh R g hg hmean hmμ) (pow_pos ha _).le
    _ = 2 * (3 * (m : ℝ) * μ / a ^ 2) ^ m := by
        rw [mul_div_assoc, div_pow, ← pow_mul]

/-- Exponential `2 * (1 / 2) ^ m` specialization of `dens_abs_sum_sub_expect_le` when
`6 * m * μ ≤ a ^ 2` and `a ≤ μ`. -/
theorem dens_abs_sum_sub_expect_le_two_pow {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {m : ℕ} (hm : 1 ≤ m) {h : ι → X → Y}
    (hh : IsKWiseIndependentHash (2 * m) h) (R : Finset X) (g : X → Y → ℝ)
    (hg : ∀ z ∈ R, ∀ y, g z y ∈ Set.Icc 0 1) {μ a : ℝ}
    (hmean : ∑ z ∈ R, (𝔼 y, g z y) ≤ μ) (ha : 0 < a) (haμ : a ≤ μ)
    (h6 : 6 * (m : ℝ) * μ ≤ a ^ 2) :
    (dens {i | a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)|} : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ m := by
  have hμ_pos : 0 < μ := ha.trans_le haμ
  have hmμ : 2 * (m : ℝ) ≤ 3 * μ := by
    have hsq : a ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ ha.le haμ 2
    nlinarith
  have hrat : 3 * (m : ℝ) * μ / a ^ 2 ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (pow_pos ha 2)]
    linarith
  exact (dens_abs_sum_sub_expect_le hm hh R g hg hmean hmμ ha).trans (by gcongr)

/-- A `2m`-wise independent hash family misses a target on all points of `R` with
probability at most `2 / 2^m` when the expected hit count is at least `6m`. -/
theorem IsKWiseIndependentHash.dens_miss_target_set_le {ι X Y : Type*}
    [Fintype ι] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {m : ℕ} {h : ι → X → Y} (hh : IsKWiseIndependentHash (2 * m) h)
    (R : Finset X) (T : Finset Y) (hsize : 6 * m * Fintype.card Y ≤ #R * #T) :
    (dens {i | ∀ x ∈ R, h i x ∉ T} : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ m := by
  by_cases hm : 1 ≤ m
  case neg =>
    rw [show m = 0 by omega, pow_zero, mul_one]
    exact le_trans (by exact_mod_cast dens_le_one : _ ≤ (1 : ℝ)) (by norm_num)
  let g := fun (_ : X) (y : Y) => if y ∈ T then (1 : ℝ) else 0
  let μ : ℝ := ∑ x ∈ R, 𝔼 y, g x y
  have hμ : 6 * (m : ℝ) ≤ μ := by
    simp only [μ, g, Fintype.expect_boole_mem, sum_const, nsmul_eq_mul, nnratCast_dens]
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    exact_mod_cast hsize
  have hp : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have ht := dens_abs_sum_sub_expect_le_two_pow hm hh R g
    (fun _ _ y => by
      unfold g
      split <;> norm_num)
    (μ := μ) le_rfl hp le_rfl (by nlinarith)
  refine le_trans (NNRat.cast_le.mpr (dens_le_dens ?_)) ht
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have hz : ∑ x ∈ R, g x (h i x) = 0 :=
    sum_eq_zero fun x hx => ite_eq_right ((mem_filter.mp hi).2 x hx)
  rw [sum_sub_distrib, hz, zero_sub, abs_neg, abs_of_pos hp]

/-- `2m`-th moment concentration for sums of `[0, 1]`-valued functions of pairwise disjoint hash
restrictions `(B b).restrict (h θ)` of size `≤ K` under `(2 * m * K)`-wise independence. -/
theorem dens_abs_sum_restrict_sub_expect_le {ι α β Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] {m K k_indep : ℕ} (hm : 1 ≤ m)
    {h : ι → α → Y} (hh : IsKWiseIndependentHash k_indep h) (hk : 2 * m * K ≤ k_indep)
    (R : Finset β) (B : β → Finset α) (hB : ∀ b ∈ R, #(B b) ≤ K)
    (hdisj : (R : Set β).Pairwise fun b₁ b₂ => Disjoint (B b₁) (B b₂))
    (score : (b : β) → (B b → Y) → ℝ) (hscore : ∀ b ∈ R, ∀ u, score b u ∈ Set.Icc 0 1)
    {μ a : ℝ} (hmean : ∑ b ∈ R, (𝔼 θ, score b ((B b).restrict (h θ))) ≤ μ)
    (hmμ : 2 * (m : ℝ) ≤ 3 * μ) (ha : 0 < a) :
    (dens {θ : ι | a ≤ |∑ b ∈ R,
      (score b ((B b).restrict (h θ)) - 𝔼 θ', score b ((B b).restrict (h θ')))|} : ℝ) ≤
      2 * (3 * (m : ℝ) * μ / a ^ 2) ^ m := by
  classical
  have : Nonempty ι := hh.nonempty
  let X' := {b : β // b ∈ R}; let Y' := Fin K → Y; let ι' := ι × (X' × Fin K → Y)
  have : Nonempty Y' := ⟨fun _ => Classical.arbitrary Y⟩
  have : Nonempty (X' × Fin K → Y) := ⟨fun _ => Classical.arbitrary Y⟩
  let hSum (s : ι') : α ⊕ (X' × Fin K) → Y := Sum.elim (h s.1) s.2
  have hSum_ind : IsKWiseIndependentHash k_indep hSum := ⟨fun {T} hT w => by
    let T₁ : Finset α := T.toLeft
    let T₂ : Finset (X' × Fin K) := T.toRight
    let w₁ : T₁ → Y := fun ⟨a, ha⟩ => w ⟨Sum.inl a, Finset.mem_toLeft.mp ha⟩
    let w₂ : T₂ → Y := fun ⟨p, hp⟩ => w ⟨Sum.inr p, Finset.mem_toRight.mp hp⟩
    have hiff (s : ι') : T.restrict (hSum s) = w ↔
        T₁.restrict (h s.1) = w₁ ∧ T₂.restrict s.2 = w₂ :=
      ⟨fun hs => ⟨funext fun ⟨a, ha⟩ => congrFun hs ⟨Sum.inl a, Finset.mem_toLeft.mp ha⟩,
          funext fun ⟨p, hp⟩ => congrFun hs ⟨Sum.inr p, Finset.mem_toRight.mp hp⟩⟩,
        fun ⟨h1, h2⟩ => funext fun ⟨u, hu⟩ => by
          rcases u with a | p
          · exact congrFun h1 ⟨a, Finset.mem_toLeft.mpr hu⟩
          · exact congrFun h2 ⟨p, Finset.mem_toRight.mpr hu⟩⟩
    have hd0 := Fintype.expect_boole (𝕜 := ℚ≥0) (fun s : ι' => T.restrict (hSum s) = w)
    rw [NNRat.cast_id] at hd0; rw [← hd0]
    have hprod (s : ι') : (if T.restrict (hSum s) = w then (1 : ℚ≥0) else 0) =
        (if T₁.restrict (h s.1) = w₁ then (1 : ℚ≥0) else 0) *
        (if T₂.restrict s.2 = w₂ then 1 else 0) := by
      by_cases c1 : T₁.restrict (h s.1) = w₁ <;>
        by_cases c2 : T₂.restrict s.2 = w₂ <;> simp [hiff s, c1, c2]
    simp_rw [hprod]; rw [Fintype.expect_prod_type]
    have hpull (θ : ι) : (𝔼 ξ : X' × Fin K → Y,
        (if T₁.restrict (h θ) = w₁ then (1 : ℚ≥0) else 0) *
        (if T₂.restrict ξ = w₂ then 1 else 0)) =
        (if T₁.restrict (h θ) = w₁ then (1 : ℚ≥0) else 0) *
        dens {ξ : X' × Fin K → Y | T₂.restrict ξ = w₂} := by
      rw [← Finset.mul_expect, Fintype.expect_boole]; rfl
    simp_rw [hpull]; rw [← Finset.expect_mul, Fintype.expect_boole]
    have hd1 := (hh.mono (Finset.card_toLeft_le.trans hT)).dens_filter_restrict_eq le_rfl w₁
    have hd2 := (isKWiseIndependentHash_id (X := X' × Fin K) (Y := Y) #T₂).dens_filter_restrict_eq
      le_rfl w₂
    dsimp only [id] at hd2; simp only [NNRat.cast_id]
    rw [hd1, hd2, ← mul_inv, ← pow_add, Finset.card_toLeft_add_card_toRight]⟩
  let e (z : X') : B z.val ≃ Fin #(B z.val) := (B z.val).equivFin
  let emb (p : X' × Fin K) : α ⊕ (X' × Fin K) :=
    if hj : p.2.val < #(B p.1.val) then Sum.inl ((e p.1).symm ⟨p.2.val, hj⟩).val else Sum.inr p
  have hemb : Function.Injective emb := by
    rintro ⟨z₁, j₁⟩ ⟨z₂, j₂⟩ heq
    by_cases h₁ : j₁.val < #(B z₁.val) <;> by_cases h₂ : j₂.val < #(B z₂.val) <;>
      simp only [emb, h₁, h₂, ↓reduceDIte] at heq
    · have ha := Sum.inl.inj heq
      have hz : z₁ = z₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj z₁.property z₂.property (Subtype.coe_ne_coe.mpr hne))
          ((e z₁).symm ⟨j₁.val, h₁⟩).property (ha ▸ ((e z₂).symm ⟨j₂.val, h₂⟩).property)
      subst hz; exact Prod.ext rfl (Fin.ext (Fin.mk.inj ((e z₁).symm.injective (Subtype.ext ha))))
    · cases heq
    · cases heq
    · exact Sum.inr.inj heq
  have hFlat_ind := (hSum_ind.comp hemb).mono hk
  let H (s : ι') (z : X') (j : Fin K) : Y := hSum s (emb (z, j))
  have hH_ind : IsKWiseIndependentHash (2 * m) H :=
    (hFlat_ind.mono (by simp)).curry
  let g' (z : X') (v : Y') : ℝ :=
    score z.val (fun x => v ⟨(e z x).val, (e z x).isLt.trans_le (hB z.val z.property)⟩)
  have hg'_H (s : ι') (z : X') : g' z (H s z) = score z.val ((B z.val).restrict (h s.1)) := by
    dsimp only [g', H, emb, hSum]; congr 1; funext x; simp [(e z x).isLt, Finset.restrict]
  have hexp_g' (z : X') : (𝔼 v : Y', g' z v) = 𝔼 θ : ι, score z.val ((B z.val).restrict (h θ)) := by
    have h1 := (hH_ind.mono (by omega : 1 ≤ 2 * m)).expect_prod (T := {z}) (by simp)
      (fun _ v => g' z v)
    simp only [Finset.prod_singleton] at h1; rw [← h1]; simp_rw [hg'_H]
    exact Fintype.expect_comp_fst (α := ι) (β := X' × Fin K → Y)
      (fun θ => score z.val ((B z.val).restrict (h θ)))
  have hmean' : ∑ z ∈ (Finset.univ : Finset X'), (𝔼 v : Y', g' z v) ≤ μ := by
    simp_rw [hexp_g']
    simpa only [X', Finset.univ_eq_attach,
      Finset.sum_attach R (fun b => 𝔼 θ, score b ((B b).restrict (h θ)))] using hmean
  have hconc := dens_abs_sum_sub_expect_le hm hH_ind Finset.univ g'
    (fun z _ _ => hscore z.val z.property _) hmean' hmμ ha
  have hev : (dens {s : ι' | a ≤ |∑ z : X', (g' z (H s z) - 𝔼 v, g' z v)|} : ℝ) =
      dens {θ : ι | a ≤ |∑ b ∈ R,
        (score b ((B b).restrict (h θ)) - 𝔼 θ', score b ((B b).restrict (h θ')))|} := by
    rw [← Fintype.expect_boole, ← Fintype.expect_boole]
    have hsum_z (s : ι') : (∑ z : X', (g' z (H s z) - 𝔼 v, g' z v)) =
        ∑ b ∈ R, (score b ((B b).restrict (h s.1)) - 𝔼 θ', score b ((B b).restrict (h θ'))) := by
      simp_rw [hg'_H, hexp_g']
      simpa only [X', Finset.univ_eq_attach] using Finset.sum_attach R fun b =>
        score b ((B b).restrict (h s.1)) - 𝔼 θ', score b ((B b).restrict (h θ'))
    simp_rw [hsum_z]
    exact Fintype.expect_comp_fst (α := ι) (β := X' × Fin K → Y) fun θ =>
      if a ≤ |∑ b ∈ R, (score b ((B b).restrict (h θ)) - 𝔼 θ', score b ((B b).restrict (h θ')))|
        then (1 : ℝ) else 0
  rwa [hev] at hconc

/-- Union bound for bucket load under a `k`-wise independent hash family: the fraction of seeds
placing at least `t ≤ k` elements of `H` in any single bucket of `Fin r` is at most
`r * (#H / r) ^ t`. -/
theorem dens_kWise_heavyBucket_le {Ω X : Type*} [Fintype Ω]
    {r k : ℕ} {h : Ω → X → Fin r} (hh : IsKWiseIndependentHash k h)
    (H : Finset X) {t : ℕ} (ht : t ≤ k) :
    (dens {hs : Ω | ∃ j : Fin r, t ≤ #(H.filter fun i => h hs i = j)} : ℝ) ≤
      (r : ℝ) * ((#H : ℝ) / (r : ℝ)) ^ t := by
  classical
  have hsub :
      (Finset.univ.filter fun hs => ∃ j : Fin r, t ≤ #(H.filter fun i => h hs i = j)) ⊆
      (Finset.univ : Finset (Fin r)).biUnion fun j =>
        (H.powersetCard t).biUnion fun T =>
          Finset.univ.filter fun hs => T.restrict (h hs) = fun _ => j := by
    intro hs hhs
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hhs).2
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hj
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr
        ⟨hTsub.trans (Finset.filter_subset _ _), hTcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun ⟨i, hi⟩ =>
          (Finset.mem_filter.mp (hTsub hi)).2⟩⟩⟩
  have hcard_pow : #(H.powersetCard t) ≤ (#H) ^ t := by
    rw [Finset.card_powersetCard]
    have h1 : (#H).choose t * t.factorial ≤ (#H) ^ t := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow #H t
    exact (Nat.le_mul_of_pos_right _ (Nat.factorial_pos t)).trans h1
  have hdens_T (j : Fin r) (T : Finset X) (hT : #T = t) :
      (dens {hs : Ω | T.restrict (h hs) = fun _ => j} : ℝ) = ((r : ℝ) ^ t)⁻¹ := by
    have hd := hh.dens_filter_restrict_eq (hT.le.trans ht) (fun _ => j)
    rw [hT, Fintype.card_fin] at hd
    have hcast : (dens {hs : Ω | T.restrict (h hs) = fun _ => j} : ℝ) =
        (((r : ℚ≥0) ^ t)⁻¹ : ℚ≥0) := by exact_mod_cast hd
    simpa using hcast
  have hreal :
      (dens {hs : Ω | ∃ j : Fin r, t ≤ #(H.filter fun i => h hs i = j)} : ℝ) ≤
      ∑ j : Fin r, ∑ T ∈ H.powersetCard t,
        (dens {hs : Ω | T.restrict (h hs) = fun _ => j} : ℝ) := by
    have hq := (dens_le_dens hsub).trans
      (dens_biUnion_le.trans (Finset.sum_le_sum fun _ _ => dens_biUnion_le))
    simpa only [NNRat.cast_sum] using (NNRat.cast_le (K := ℝ)).mpr hq
  refine hreal.trans ?_
  calc ∑ j : Fin r, ∑ T ∈ H.powersetCard t, (dens {hs : Ω | T.restrict (h hs) = fun _ => j} : ℝ)
      ≤ ∑ _j : Fin r, ((#H : ℝ) / (r : ℝ)) ^ t := Finset.sum_le_sum fun j _ => by
        calc ∑ T ∈ H.powersetCard t, (dens {hs : Ω | T.restrict (h hs) = fun _ => j} : ℝ)
            = (#(H.powersetCard t) : ℝ) * ((r : ℝ) ^ t)⁻¹ := by
              rw [Finset.sum_congr rfl fun T hT => hdens_T j T (Finset.mem_powersetCard.mp hT).2]
              simp
          _ ≤ ((#H : ℝ) ^ t) * ((r : ℝ) ^ t)⁻¹ := by gcongr; exact_mod_cast hcard_pow
          _ = ((#H : ℝ) / (r : ℝ)) ^ t := by rw [div_pow, div_eq_mul_inv]
    _ = (r : ℝ) * ((#H : ℝ) / (r : ℝ)) ^ t := by simp

/-- Moment-concentration union bound for weighted bucket sums under a `(2 * m)`-wise independent
hash family: if weights `w i ≤ W` on `S` have per-bucket mean `(∑ i ∈ S, w i) / (W * r) ≤ μ_mean`,
`μ_mean ≤ μ`, `m ≤ μ`, and `W * (μ_mean + 4 * μ) ≤ cap`, then the fraction of seeds where any
bucket reaches at least `cap` is at most `r * (2 * (1 / 2) ^ m)`. -/
theorem dens_kWise_weightedBucket_le {Ω X : Type*} [Fintype Ω]
    {r m W cap : ℕ} (hW : 1 ≤ W)
    {h : Ω → X → Fin r} (hh : IsKWiseIndependentHash (2 * m) h)
    (S : Finset X) (w : X → ℕ) (hw : ∀ i ∈ S, w i ≤ W)
    {μ_mean μ : ℝ} (hmean : (∑ i ∈ S, (w i : ℝ)) / ((W : ℝ) * (r : ℝ)) ≤ μ_mean)
    (hmean_le : μ_mean ≤ μ) (hm_le : (m : ℝ) ≤ μ)
    (hcap : (W : ℝ) * (μ_mean + 4 * μ) ≤ (cap : ℝ)) :
    (dens {hs : Ω | ∃ j : Fin r, cap ≤ ∑ i ∈ S with h hs i = j, w i} : ℝ) ≤
      (r : ℝ) * (2 * ((1 : ℝ) / 2) ^ m) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [dens]
    · have hd1 : (dens {hs : Ω | ∃ j : Fin r, cap ≤ ∑ i ∈ S with h hs i = j, w i} : ℝ) ≤ 1 := by
        exact_mod_cast dens_le_one
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      simpa only [pow_zero, mul_one] using hd1.trans (by linarith)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hμ_pos : (0 : ℝ) < μ := (by exact_mod_cast hm : (0 : ℝ) < (m : ℝ)).trans_le hm_le
  have hbucket (j : Fin r) :
      (dens {hs : Ω | cap ≤ ∑ i ∈ S with h hs i = j, w i} : ℝ) ≤
        2 * ((1 : ℝ) / 2) ^ m := by
    have : Nonempty (Fin r) := ⟨j⟩
    let g (i : X) (y : Fin r) : ℝ := if y = j then (w i : ℝ) / (W : ℝ) else 0
    have hg : ∀ i ∈ S, ∀ y, g i y ∈ Set.Icc (0 : ℝ) 1 := fun i hi y => by
      dsimp only [g]
      split_ifs
      · exact ⟨by positivity, (div_le_one hW_pos).mpr (by exact_mod_cast hw i hi)⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hexp_g (i : X) : (𝔼 y : Fin r, g i y) = (w i : ℝ) / ((W : ℝ) * (r : ℝ)) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      simp only [g, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, div_div]
    have hmean_g : ∑ i ∈ S, (𝔼 y : Fin r, g i y) ≤ μ_mean := by
      simpa only [hexp_g, ← Finset.sum_div] using hmean
    have hconc := dens_abs_sum_sub_expect_le (m := m) hm hh S g hg
      (μ := μ) (hmean_g.trans hmean_le) (by linarith) (a := 4 * μ) (by positivity)
    have hsub_ev :
        (Finset.univ.filter fun hs => cap ≤ ∑ i ∈ S with h hs i = j, w i) ⊆
        Finset.univ.filter fun hs =>
          4 * μ ≤ |∑ i ∈ S, (g i (h hs i) - 𝔼 y, g i y)| := by
      intro hs hhs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hge : (cap : ℝ) ≤ ((∑ i ∈ S with h hs i = j, w i : ℕ) : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hhs).2
      have hsum_g : ∑ i ∈ S, g i (h hs i) =
          ((∑ i ∈ S with h hs i = j, w i : ℕ) : ℝ) / (W : ℝ) := by
        simp only [g, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_div,
          Nat.cast_sum]
      have hge_div : μ_mean + 4 * μ ≤ ∑ i ∈ S, g i (h hs i) := by
        rw [hsum_g, le_div_iff₀ hW_pos]
        linarith
      rw [Finset.sum_sub_distrib]
      exact (by linarith : 4 * μ ≤ (∑ i ∈ S, g i (h hs i)) - ∑ i ∈ S, 𝔼 y, g i y).trans
        (le_abs_self _)
    refine ((by exact_mod_cast dens_le_dens hsub_ev : _ ≤ _).trans hconc).trans ?_
    have hfrac : 3 * (m : ℝ) * μ / (4 * μ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    gcongr
  have hsub_u :
      (Finset.univ.filter fun hs => ∃ j : Fin r, cap ≤ ∑ i ∈ S with h hs i = j, w i) ⊆
      (Finset.univ : Finset (Fin r)).biUnion fun j =>
        Finset.univ.filter fun hs => cap ≤ ∑ i ∈ S with h hs i = j, w i := by
    intro hs hhs
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hhs).2
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hreal :
      (dens {hs : Ω | ∃ j : Fin r, cap ≤ ∑ i ∈ S with h hs i = j, w i} : ℝ) ≤
      ∑ j : Fin r, (dens {hs : Ω | cap ≤ ∑ i ∈ S with h hs i = j, w i} : ℝ) := by
    simpa only [NNRat.cast_sum] using
      (NNRat.cast_le (K := ℝ)).mpr ((dens_le_dens hsub_u).trans dens_biUnion_le)
  calc _ ≤ ∑ _j : Fin r, (2 * ((1 : ℝ) / 2) ^ m) :=
          hreal.trans (Finset.sum_le_sum fun j _ => hbucket j)
    _ = (r : ℝ) * (2 * ((1 : ℝ) / 2) ^ m) := by simp

end Cslib.Probability
