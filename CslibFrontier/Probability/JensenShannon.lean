/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Karn Seth
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.FDivergence
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jensen–Shannon divergence and squared Hellinger distance

Defines the Jensen–Shannon divergence in bits (`jensenShannon`) for arbitrary finite probability
mass functions, establishes its entropy decomposition (`jensenShannon_eq_entropy_sub`), identifies
it with the Csiszár `f`-divergence for `jensenShannonGen` (`ofReal_jensenShannon_eq_efDiv`), and
derives nonnegativity, definiteness, data processing under Markov kernels, joint convexity under
mixtures, the factor-`1/2` Hellinger comparison `hellingerSq p q / 2 ≤ jensenShannon p q`
(`half_hellingerSq_le_jensenShannon`) from `FDivergence`, the sharp factor-`1` inequality
`hellingerSq p q ≤ jensenShannon p q` (`hellingerSq_le_jensenShannon`) via the exact inflection
split at `t* = √(1 - (log 2)²)` [BarYossefJayramKumarSivakumar2004, Lemma 6.2], and the Boolean
error-to-Hellinger bound `sq_sqrt_sub_le_hellingerSq_bool`
[BarYossefJayramKumarSivakumar2004, Lemma 6.5].

## Main definitions

* `Cslib.Probability.PMF.jensenShannon`: Jensen–Shannon divergence in bits between two finite PMFs.

## Main results

* `Cslib.Probability.PMF.jensenShannon_eq_entropy_sub`: entropy decomposition of `jensenShannon`.
* `Cslib.Probability.PMF.ofReal_jensenShannon_eq_efDiv`: identification as a Csiszár
  `f`-divergence.
* `Cslib.Probability.PMF.jensenShannon_nonneg`, `jensenShannon_self`,
  `jensenShannon_eq_zero_iff`: nonnegativity and definiteness.
* `Cslib.Probability.PMF.jensenShannon_bind_le`: data processing under Markov kernels.
* `Cslib.Probability.PMF.jensenShannon_bind_le_sum`: joint convexity under mixtures.
* `Cslib.Probability.PMF.half_hellingerSq_le_jensenShannon`:
  `hellingerSq p q / 2 ≤ jensenShannon p q`.
* `Cslib.Probability.PMF.hellingerSq_le_jensenShannon`:
  `hellingerSq p q ≤ jensenShannon p q` [BarYossefJayramKumarSivakumar2004, Lemma 6.2].
* `Cslib.Probability.PMF.sq_sqrt_sub_le_hellingerSq_bool`:
  `(√(1 - ε) - √ε)² ≤ hellingerSq p q` for Boolean distributions with error at most `ε ≤ 1 / 2`
  [BarYossefJayramKumarSivakumar2004, Lemma 6.5].

## References

* [Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, *An information statistics approach
  to data stream and communication complexity*][BarYossefJayramKumarSivakumar2004], Lemmas 6.2
  and 6.5.
-/

public section

namespace Cslib.Probability.PMF

open Cslib.Probability Finset
open scoped ENNReal

variable {α β ι : Type*}

/-! ## Jensen–Shannon divergence and squared Hellinger distance -/

/-- The Jensen–Shannon divergence (in bits) between two finite distributions `p` and `q`,
defined as the mutual information `I(B : Z)` when `B ~ Unif(Bool)` selects `p` (`false`) or
`q` (`true`). -/
noncomputable def jensenShannon [Finite α] (p q : PMF α) : ℝ :=
  mutualInfo ((PMF.uniformOfFintype Bool).bind fun b ↦ (cond b q p).map (b, ·))

/-- Unfolding identity for `jensenShannon` in terms of `mutualInfo`. -/
theorem jensenShannon_eq_mutualInfo [Finite α] (p q : PMF α) :
    jensenShannon p q =
      mutualInfo ((PMF.uniformOfFintype Bool).bind fun b ↦ (cond b q p).map (b, ·)) := by
  rw [jensenShannon]

/-- Jensen–Shannon divergence is nonnegative. -/
theorem jensenShannon_nonneg [Finite α] (p q : PMF α) : 0 ≤ jensenShannon p q :=
  mutualInfo_nonneg _

/-- Explicit entropy formula for Jensen–Shannon divergence:
`JS(p, q) = H((p + q) / 2) - (H(p) + H(q)) / 2`. -/
theorem jensenShannon_eq_entropy_sub [Finite α] (p q : PMF α) :
    jensenShannon p q =
      entropy ((PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p) -
        (entropy p + entropy q) / 2 := by
  have hmix : ((PMF.uniformOfFintype Bool).bind fun b ↦ (cond b q p).map (b, ·)).map Prod.snd =
      (PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p := by
    rw [PMF.map_bind]
    refine congrArg _ (funext fun b ↦ ?_)
    rw [PMF.map_comp]
    exact PMF.map_id (cond b q p)
  rw [jensenShannon, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hmix,
    conditionalEntropy_bind_pair]
  simp only [Fintype.sum_bool, PMF.uniformOfFintype_bool_apply_toReal, Bool.cond_true,
    Bool.cond_false]
  ring

private lemma mixBool_apply_toReal (p q : PMF α) (a : α) :
    (((PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p) a).toReal =
      ((p a).toReal + (q a).toReal) / 2 := by
  simp only [PMF.uniformOfFintype_bind_apply_toReal, Fintype.sum_bool, Fintype.card_bool,
    Nat.cast_ofNat, Bool.cond_true, Bool.cond_false, add_comm]

/-- Identification of Jensen–Shannon divergence (in bits) as a Csiszár `f`-divergence with
generator `jensenShannonGen` and recession slope `1 / 2`. -/
theorem ofReal_jensenShannon_eq_efDiv [Finite α] (p q : PMF α) :
    ENNReal.ofReal (jensenShannon p q) = efDiv jensenShannonGen (1 / 2) p q := by
  let := Fintype.ofFinite α
  let term : α → ℝ := fun a =>
    (Real.negMulLog (((p a).toReal + (q a).toReal) / 2) -
      (Real.negMulLog (p a).toReal + Real.negMulLog (q a).toReal) / 2) / Real.log 2
  have hjs_sum : jensenShannon p q = ∑ a, term a := by
    sum_ring [jensenShannon_eq_entropy_sub, entropy_eq_sum, term, mixBool_apply_toReal]
  have hterm (a : α) :
      0 ≤ term a ∧ ENNReal.ofReal (term a) = efDivTerm jensenShannonGen (1 / 2) (p a) (q a) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rcases eq_or_ne (q a) 0 with hqa | hqa
    · rw [hqa, efDivTerm_zero_right]
      have hval : term a = (p a).toReal / 2 := by
        rcases eq_or_ne (p a) 0 with hpa | hpa
        · simp [term, hqa, hpa]
        · have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos hpa (p.apply_ne_top a)
          simp only [term, hqa, ENNReal.toReal_zero, add_zero, Real.negMulLog_zero]
          rw [Real.negMulLog, Real.negMulLog, Real.log_div hp_pos.ne' two_ne_zero]
          field_simp [hlog2.ne']
          ring
      refine ⟨hval ▸ by positivity, ?_⟩
      rw [hval, div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_toReal (p.apply_ne_top a)]
      congr 1
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    · rw [efDivTerm_of_ne_zero _ _ hqa]
      have hq_pos : 0 < (q a).toReal := ENNReal.toReal_pos hqa (q.apply_ne_top a)
      have hval : term a = (q a).toReal * jensenShannonGen ((p a).toReal / (q a).toReal) := by
        simp only [term, jensenShannonGen, Real.negMulLog]
        rcases eq_or_ne (p a) 0 with hpa | hpa
        · simp only [hpa, ENNReal.toReal_zero, zero_add, zero_div, Real.log_zero,
            mul_zero, div_one, neg_zero]
          rw [Real.log_div hq_pos.ne' two_ne_zero]
          field_simp [hlog2.ne']
          ring
        · have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos hpa (p.apply_ne_top a)
          have hpq_pos : 0 < (p a).toReal + (q a).toReal := by linarith
          rw [show 2 * ((p a).toReal / (q a).toReal) / ((p a).toReal / (q a).toReal + 1) =
                2 * (p a).toReal / ((p a).toReal + (q a).toReal) by field_simp [hq_pos.ne'],
            show 2 / ((p a).toReal / (q a).toReal + 1) =
                2 * (q a).toReal / ((p a).toReal + (q a).toReal) by field_simp [hq_pos.ne'],
            Real.log_div (by positivity) hpq_pos.ne', Real.log_mul two_ne_zero hp_pos.ne',
            Real.log_div (by positivity) hpq_pos.ne', Real.log_mul two_ne_zero hq_pos.ne',
            Real.log_div hpq_pos.ne' two_ne_zero]
          field_simp [hlog2.ne', hq_pos.ne']
          ring
      refine ⟨hval ▸ mul_nonneg hq_pos.le (jensenShannonGen_nonneg (by positivity)), ?_⟩
      rw [hval, ENNReal.ofReal_mul hq_pos.le, ENNReal.ofReal_toReal (q.apply_ne_top a)]
  rw [hjs_sum, ENNReal.ofReal_sum_of_nonneg (fun a _ => (hterm a).1), efDiv_eq_tsum, tsum_fintype]
  exact Finset.sum_congr rfl fun a _ => (hterm a).2

/-- A distribution has zero Jensen–Shannon divergence from itself. -/
@[simp]
theorem jensenShannon_self [Finite α] (p : PMF α) : jensenShannon p p = 0 := by
  have h := ofReal_jensenShannon_eq_efDiv p p
  rw [efDiv_self jensenShannonGen_one] at h
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp h) (jensenShannon_nonneg p p)

/-- Jensen–Shannon divergence vanishes if and only if the two distributions are equal. -/
theorem jensenShannon_eq_zero_iff [Finite α] (p q : PMF α) :
    jensenShannon p q = 0 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ jensenShannon_self p⟩
  have hef : efDiv jensenShannonGen (1 / 2) p q = 0 := by
    rw [← ofReal_jensenShannon_eq_efDiv, h, ENNReal.ofReal_zero]
  exact (efDiv_eq_zero_iff_of_strictConvexOn strictConvexOn_jensenShannonGen
    (fun _ ht => jensenShannonGen_nonneg ht) jensenShannonGen_one p q).mp hef

/-- **Data processing inequality** for Jensen–Shannon divergence under a Markov kernel,
derived from `efDiv_bind_le`. -/
theorem jensenShannon_bind_le [Finite α] [Finite β] (p q : PMF α) (K : α → PMF β) :
    jensenShannon (p.bind K) (q.bind K) ≤ jensenShannon p q := by
  have h := efDiv_bind_le isFDivGen_jensenShannonGen p q K
  rw [← ofReal_jensenShannon_eq_efDiv, ← ofReal_jensenShannon_eq_efDiv] at h
  exact (ENNReal.ofReal_le_ofReal_iff (jensenShannon_nonneg p q)).mp h

/-- **Joint convexity** of Jensen–Shannon divergence under finite mixtures, derived from
`efDiv_bind_mixture_le`. -/
theorem jensenShannon_bind_le_sum [Finite ι] [Finite α] (μ : PMF ι) (p q : ι → PMF α) :
    jensenShannon (μ.bind p) (μ.bind q) ≤ ∑' i, (μ i).toReal * jensenShannon (p i) (q i) := by
  let := Fintype.ofFinite ι
  have h := efDiv_bind_mixture_le isFDivGen_jensenShannonGen μ p q
  have : ∀ i, 0 ≤ jensenShannon (p i) (q i) := fun i => jensenShannon_nonneg _ _
  simp only [← ofReal_jensenShannon_eq_efDiv, tsum_fintype] at h ⊢
  ennreal_to_real using h

/-- Jensen–Shannon divergence (in bits) is at least half the squared Hellinger distance:
`hellingerSq p q / 2 ≤ jensenShannon p q`, derived from `efDiv_mono_gen`. -/
theorem half_hellingerSq_le_jensenShannon [Finite α] (p q : PMF α) :
    hellingerSq p q / 2 ≤ jensenShannon p q := by
  have h := efDiv_mono_gen (f := hellingerSqGen) (g := jensenShannonGen)
    (recF := 1 / 2) (recG := 1 / 2) (c := 2) zero_le_two
    (fun t ht => by linarith [half_hellingerSqGen_le_jensenShannonGen ht])
    (by
      ennreal_to_real
      norm_num) p q
  have := jensenShannon_nonneg p q
  rw [← ofReal_hellingerSq_eq_efDiv, ← ofReal_jensenShannon_eq_efDiv] at h
  ennreal_to_real at h
  linarith

private noncomputable def jsGap (x : ℝ) : ℝ :=
  ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) / (2 * Real.log 2) -
    (1 - Real.sqrt (1 - x ^ 2))

private noncomputable def jsGapDeriv (x : ℝ) : ℝ :=
  (Real.log (1 + x) - Real.log (1 - x)) / (2 * Real.log 2) - x / Real.sqrt (1 - x ^ 2)

private lemma hasDerivAt_sqrt_one_sub_sq {x : ℝ} (hsq_pos : 0 < 1 - x ^ 2) :
    HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x := by
  have hd_inner : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
    convert (hasDerivAt_pow 2 x).const_sub 1 using 1
    ring
  convert hd_inner.sqrt hsq_pos.ne' using 1
  field_simp

private lemma hasDerivAt_jsGap {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt jsGap (jsGapDeriv x) x := by
  have h1p : (1 + x) ≠ 0 := by linarith
  have h1m : (1 - x) ≠ 0 := by linarith
  have hsq_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hd1 : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y)) (Real.log (1 + x) + 1) x := by
    have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using hlin.log h1p
    convert hlin.mul hlog using 1
    field_simp
  have hd2 : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y)) (-Real.log (1 - x) - 1) x := by
    have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
      simpa using hlin.log h1m
    convert hlin.mul hlog using 1
    field_simp
    ring
  have hd_log : HasDerivAt (fun y : ℝ =>
      ((1 + y) * Real.log (1 + y) + (1 - y) * Real.log (1 - y)) / (2 * Real.log 2))
      ((Real.log (1 + x) - Real.log (1 - x)) / (2 * Real.log 2)) x := by
    have hd_num : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y) + (1 - y) * Real.log (1 - y))
        (Real.log (1 + x) - Real.log (1 - x)) x := by
      convert hd1.add hd2 using 1
      ring
    exact hd_num.div_const (2 * Real.log 2)
  have hd_sub : HasDerivAt (fun y : ℝ => 1 - Real.sqrt (1 - y ^ 2))
      (x / Real.sqrt (1 - x ^ 2)) x := by
    convert (hasDerivAt_sqrt_one_sub_sq hsq_pos).const_sub 1 using 1
    ring
  exact hd_log.sub hd_sub

private lemma hasDerivAt_jsGapDeriv {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt jsGapDeriv
      (1 / (Real.log 2 * (1 - x ^ 2)) - 1 / ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2))) x := by
  have h1p : (1 + x) ≠ 0 := by linarith
  have h1m : (1 - x) ≠ 0 := by linarith
  have hsq_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hlp : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
    simpa using ((hasDerivAt_id x).const_add 1).log h1p
  have hlm : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
    simpa using ((hasDerivAt_id x).const_sub 1).log h1m
  have hd_l : HasDerivAt (fun y : ℝ => (Real.log (1 + y) - Real.log (1 - y)) / (2 * Real.log 2))
      (1 / (Real.log 2 * (1 - x ^ 2))) x := by
    convert (hlp.sub hlm).div_const (2 * Real.log 2) using 1
    have : (1 + x) * (1 - x) = 1 - x ^ 2 := by ring
    field_simp
    linarith
  have hd_r : HasDerivAt (fun y : ℝ => y / Real.sqrt (1 - y ^ 2))
      (1 / ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2))) x := by
    refine ((hasDerivAt_id x).div (hasDerivAt_sqrt_one_sub_sq hsq_pos) hrt_pos.ne').congr_deriv ?_
    have hrt2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hsq_pos.le
    have hsq_ne : 1 - x ^ 2 ≠ 0 := hsq_pos.ne'
    field_simp
    rw [hrt2]
    simp only [id_eq]
    ring
  exact hd_l.sub hd_r

private lemma one_sub_sqrt_le_jsTerm {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - Real.sqrt (1 - t ^ 2) ≤
      ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) / (2 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_one
  rw [← sub_nonneg]
  change 0 ≤ jsGap t
  have hg0 : jsGap 0 = 0 := by simp [jsGap]
  have hg1 : jsGap 1 = 0 := by
    simp only [jsGap, one_add_one_eq_two, sub_self, zero_mul, add_zero, one_pow, Real.sqrt_zero,
      sub_zero]
    field_simp
    ring
  have hg'0 : jsGapDeriv 0 = 0 := by simp [jsGapDeriv]
  have hg_cont : ContinuousOn jsGap (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun y : ℝ => (1 + y) * Real.log (1 + y)) (Set.Icc 0 1) :=
      Real.continuous_mul_log.comp_continuousOn ((continuous_const.add continuous_id).continuousOn)
    have h2 : ContinuousOn (fun y : ℝ => (1 - y) * Real.log (1 - y)) (Set.Icc 0 1) :=
      Real.continuous_mul_log.comp_continuousOn ((continuous_const.sub continuous_id).continuousOn)
    have h3 : ContinuousOn (fun y : ℝ => 1 - Real.sqrt (1 - y ^ 2)) (Set.Icc 0 1) :=
      continuousOn_const.sub
        (Real.continuous_sqrt.comp_continuousOn
          ((continuous_const.sub (continuous_pow 2)).continuousOn))
    exact ((h1.add h2).div_const (2 * Real.log 2)).sub h3
  set tStar : ℝ := Real.sqrt (1 - Real.log 2 ^ 2)
  have htStar_sq : tStar ^ 2 = 1 - Real.log 2 ^ 2 := Real.sq_sqrt (by nlinarith)
  have htStar_pos : 0 < tStar := Real.sqrt_pos.mpr (by nlinarith)
  have htStar_lt : tStar < 1 := (Real.sqrt_lt' one_pos).mpr (by nlinarith)
  have hg'_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) tStar, 0 ≤ jsGapDeriv x := by
    have hmono : MonotoneOn jsGapDeriv (Set.Icc 0 tStar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 tStar)
        (fun x hx => (hasDerivAt_jsGapDeriv hx.1
          (hx.2.trans_lt htStar_lt)).continuousAt.continuousWithinAt)
        (fun x hx => (hasDerivAt_jsGapDeriv (interior_subset hx).1
          ((interior_subset hx).2.trans_lt htStar_lt)).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      rw [interior_Icc] at hx
      have hxlt : x < 1 := hx.2.trans htStar_lt
      rw [(hasDerivAt_jsGapDeriv hx.1.le hxlt).deriv]
      have hsq_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
      have hrt_ge : Real.log 2 ≤ Real.sqrt (1 - x ^ 2) := by
        rw [Real.le_sqrt hlog2.le hsq_pos.le]
        have : x ^ 2 ≤ tStar ^ 2 := by nlinarith [hx.1, hx.2]
        linarith [htStar_sq]
      rw [sub_nonneg]
      refine one_div_le_one_div_of_le (mul_pos hlog2 hsq_pos) ?_
      linarith [mul_le_mul_of_nonneg_left hrt_ge hsq_pos.le]
    intro x hx
    simpa only [hg'0] using hmono ⟨le_rfl, htStar_pos.le⟩ hx hx.1
  have hg_left : ∀ x ∈ Set.Icc (0 : ℝ) tStar, 0 ≤ jsGap x := by
    have hmono : MonotoneOn jsGap (Set.Icc 0 tStar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 tStar)
        (hg_cont.mono (Set.Icc_subset_Icc_right htStar_lt.le))
        (fun x hx => (hasDerivAt_jsGap (interior_subset hx).1
          ((interior_subset hx).2.trans_lt htStar_lt)).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_jsGap hx.1.le (hx.2.trans htStar_lt)).deriv]
      exact hg'_nonneg x ⟨hx.1.le, hx.2.le⟩
    intro x hx
    simpa only [hg0] using hmono ⟨le_rfl, htStar_pos.le⟩ hx hx.1
  by_cases ht_le : t ≤ tStar
  · exact hg_left t ⟨ht0, ht_le⟩
  · push Not at ht_le
    have hconc : ConcaveOn ℝ (Set.Icc tStar 1) jsGap := by
      refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc tStar 1)
        (hg_cont.mono (Set.Icc_subset_Icc_left htStar_pos.le))
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hasDerivAt_jsGap (htStar_pos.le.trans hx.1.le) hx.2).hasDerivWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hasDerivAt_jsGapDeriv (htStar_pos.le.trans hx.1.le) hx.2).hasDerivWithinAt)
        fun x hx => ?_
      rw [interior_Icc] at hx
      have hsq_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, htStar_pos]
      have hrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hsq_pos
      have hrt_le : Real.sqrt (1 - x ^ 2) ≤ Real.log 2 := by
        rw [Real.sqrt_le_left hlog2.le]
        have : tStar ^ 2 ≤ x ^ 2 := by nlinarith [hx.1, htStar_pos]
        linarith [htStar_sq]
      rw [sub_nonpos]
      refine one_div_le_one_div_of_le (mul_pos hsq_pos hrt_pos) ?_
      linarith [mul_le_mul_of_nonneg_left hrt_le hsq_pos.le]
    have hden : 0 < 1 - tStar := sub_pos.mpr htStar_lt
    set a := (1 - t) / (1 - tStar)
    set b := (t - tStar) / (1 - tStar)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht1) hden.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr ht_le.le) hden.le
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp
      ring
    have hcomb : a • tStar + b • (1 : ℝ) = t := by
      simp only [smul_eq_mul, a, b]
      field_simp
      ring
    have hge := hconc.2 ⟨le_rfl, htStar_lt.le⟩ ⟨htStar_lt.le, le_rfl⟩ ha hb hab
    rw [hcomb, smul_eq_mul, smul_eq_mul, hg1, mul_zero, add_zero] at hge
    exact (mul_nonneg ha (hg_left tStar ⟨htStar_pos.le, le_rfl⟩)).trans hge

private lemma pointwise_hellinger_le_js {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.sqrt u - Real.sqrt v) ^ 2 / 2 ≤
      (Real.negMulLog ((u + v) / 2) - (Real.negMulLog u + Real.negMulLog v) / 2) / Real.log 2 := by
  wlog hvu : v ≤ u generalizing u v
  · have h := this hv hu (le_of_not_ge hvu)
    have hsq : (Real.sqrt u - Real.sqrt v) ^ 2 = (Real.sqrt v - Real.sqrt u) ^ 2 := by ring
    rw [hsq, add_comm u v, add_comm (Real.negMulLog u) (Real.negMulLog v)]
    exact h
  by_cases hsum : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0]
  have hsum_pos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm hsum)
  set s := (u + v) / 2
  have hs_pos : 0 < s := by
    dsimp only [s]
    linarith
  set t := (u - v) / (u + v)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hvu) hsum_pos.le
  have ht1 : t ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu' : u = s * (1 + t) := by
    dsimp only [s, t]
    field_simp
    ring
  have hv' : v = s * (1 - t) := by
    dsimp only [s, t]
    field_simp
    ring
  have hlhs : (Real.sqrt u - Real.sqrt v) ^ 2 / 2 = s * (1 - Real.sqrt (1 - t ^ 2)) := by
    have hmul : u * v = s ^ 2 * (1 - t ^ 2) := by
      rw [hu', hv']
      ring
    have hsq : Real.sqrt (u * v) = s * Real.sqrt (1 - t ^ 2) := by
      rw [hmul, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
    rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv, mul_assoc 2, ← Real.sqrt_mul hu, hsq]
    dsimp only [s]
    ring
  have hrhs : (Real.negMulLog ((u + v) / 2) - (Real.negMulLog u + Real.negMulLog v) / 2) /
      Real.log 2 =
      s * (((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) / (2 * Real.log 2)) := by
    have hnm : Real.negMulLog u + Real.negMulLog v =
        2 * Real.negMulLog s -
          s * ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) := by
      rw [hu', hv', Real.negMulLog_mul, Real.negMulLog_mul]
      simp only [Real.negMulLog]
      ring
    rw [show (u + v) / 2 = s from rfl, hnm]
    field_simp
    ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left (one_sub_sqrt_le_jsTerm ht0 ht1) hs_pos.le

/-- **BJKS Lemma 6.2:** For any two discrete distributions `p, q : PMF α` on a finite type, the
squared Hellinger distance is at most the Jensen–Shannon divergence in bits:
`hellingerSq p q ≤ jensenShannon p q` [BarYossefJayramKumarSivakumar2004, Lemma 6.2]. -/
theorem hellingerSq_le_jensenShannon [Finite α] (p q : PMF α) :
    hellingerSq p q ≤ jensenShannon p q := by
  let := Fintype.ofFinite α
  rw [hellingerSq_eq_sum, jensenShannon_eq_entropy_sub, entropy_eq_sum, entropy_eq_sum,
    entropy_eq_sum]
  simp_rw [mixBool_apply_toReal]
  have hrhs : (∑ a, Real.negMulLog (((p a).toReal + (q a).toReal) / 2)) / Real.log 2 -
      ((∑ a, Real.negMulLog (p a).toReal) / Real.log 2 +
        (∑ a, Real.negMulLog (q a).toReal) / Real.log 2) / 2 =
      ∑ a, (Real.negMulLog (((p a).toReal + (q a).toReal) / 2) -
        (Real.negMulLog (p a).toReal + Real.negMulLog (q a).toReal) / 2) / Real.log 2 := by
    sum_ring
  rw [hrhs, Finset.sum_div]
  exact Finset.sum_le_sum fun a _ =>
    pointwise_hellinger_le_js ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- **BJKS Lemma 6.5 (Boolean error-to-Hellinger bound):** for `0 ≤ ε ≤ 1 / 2` and two Boolean
distributions `p, q : PMF Bool` with `(p false).toReal ≤ ε` and `(q true).toReal ≤ ε`,
`(√(1 - ε) - √ε) ^ 2 ≤ hellingerSq p q`
[BarYossefJayramKumarSivakumar2004, Lemma 6.5]. -/
theorem sq_sqrt_sub_le_hellingerSq_bool {p q : PMF Bool} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hp : (p false).toReal ≤ ε) (hq : (q true).toReal ≤ ε) :
    (Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 ≤ hellingerSq p q := by
  set a := (p false).toReal
  set b := (q true).toReal
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hp_sum : a + (p true).toReal = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using sum_toReal p
  have hq_sum : (q false).toReal + b = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using sum_toReal q
  have hpt : (p true).toReal = 1 - a := by linarith
  have hqf : (q false).toReal = 1 - b := by linarith
  have hbc : bhattacharyya p q =
      Real.sqrt (a * (1 - b)) + Real.sqrt ((1 - a) * b) := by
    rw [bhattacharyya_eq_sum, Fintype.sum_bool, hpt, hqf, add_comm]
  have hsq_le : (Real.sqrt (a * (1 - b)) + Real.sqrt ((1 - a) * b)) ^ 2 ≤
      (2 * Real.sqrt (ε * (1 - ε))) ^ 2 := by
    have hprod_a : a * (1 - a) ≤ ε * (1 - ε) := by nlinarith
    have hprod_b : b * (1 - b) ≤ ε * (1 - ε) := by nlinarith
    have hcross : Real.sqrt (a * (1 - b)) * Real.sqrt ((1 - a) * b) ≤ ε * (1 - ε) := by
      rw [← Real.sqrt_mul (mul_nonneg ha0 (by linarith))]
      have hrearr : a * (1 - b) * ((1 - a) * b) = (a * (1 - a)) * (b * (1 - b)) := by ring
      rw [hrearr]
      refine (Real.sqrt_le_sqrt (mul_le_mul hprod_a hprod_b
        (mul_nonneg hb0 (by linarith)) (mul_nonneg hε0 (by linarith)))).trans_eq ?_
      rw [← sq, Real.sqrt_sq (mul_nonneg hε0 (by linarith))]
    have hlin : a * (1 - b) + (1 - a) * b ≤ 2 * (ε * (1 - ε)) := by nlinarith
    rw [add_sq, Real.sq_sqrt (mul_nonneg ha0 (by linarith)),
      Real.sq_sqrt (mul_nonneg (by linarith) hb0),
      mul_pow, Real.sq_sqrt (mul_nonneg hε0 (by linarith))]
    linarith
  have hbc_le : bhattacharyya p q ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
    rw [hbc]
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hlhs : (Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 = 1 - 2 * Real.sqrt (ε * (1 - ε)) := by
    rw [sub_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt hε0, mul_assoc 2,
      ← Real.sqrt_mul (by linarith), mul_comm (1 - ε) ε]
    ring
  rw [hellingerSq_eq_one_sub_bhattacharyya, hlhs]
  linarith

end Cslib.Probability.PMF
