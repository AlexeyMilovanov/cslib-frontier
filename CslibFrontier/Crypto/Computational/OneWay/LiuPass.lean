/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG.Schedule
public import CslibFrontier.Crypto.Computational.OneWay.LiuPassConverse
public import CslibFrontier.Computability.Complexity.AverageCase
public import CslibFrontier.Computability.Kolmogorov.AverageCase
import CslibFrontier.Computability.Kolmogorov.TimeBounded.PolyTime
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# One-Way Functions and Average-Case Hardness of Time-Bounded Kolmogorov Complexity

[Liu and Pass, Theorem 3.1(a) ↔ (b), §3, p. 9 of arXiv:2009.11514v1][LiuPass2020]
relates the existence of one-way functions to exact average-case hardness of `K^t` for some
polynomial clock. Here descriptions run multi-tape machines with global output. We use
natural-coefficient polynomials satisfying `p(n) ≥ n + 1`, sufficient for the copy program
to print every input. The source uses positive clocks and single-tape machines (§2.2, p. 8).
Hardness is against uniform strict PPT heuristics, with a non-strict success bound that gives
the strict version on enlarging the failure polynomial.

## Threshold reduction

The distinguisher from [Liu and Pass, proof of Theorem 5.2, §5.2, pp. 11–13][LiuPass2020]
tests a heuristic on a truncated generator output. It needs a short description of each
truncation that runs within the clock. This module supplies one by encoding the truncation
count and seed. The universal description charges the described machine's steps and adds a
constant to program length. Polynomial-time generation therefore suffices above a polynomial
threshold that depends on the generator.

These polynomial-threshold results are steps toward Theorem 3.1(c). The near-linear range in
`CslibFrontier.Crypto.Computational.OneWay.LiuPass.NearLinear` uses the same reduction with
a different description. Its printer receives a short header as well as the seed. Rate-one
generation from the seed alone (Theorem 5.6) remains open.

The threshold test gives one-sided hardness. Shifting a heuristic down by the error window
converts this into symmetric hardness for half that window, as in Definition 2.5 (§2.3, p. 8).
For the symmetric window `d (⌊log₂ n⌋ + 1)` this uses stretch coefficient at least `4 d + 3`
in the polynomial-threshold application. Smaller windows follow by monotonicity.

## Main results

* `Cslib.Crypto.exists_oneWay_iff_exists_mildlyHardOnAverage_timeBoundedNat` and
  `Cslib.Crypto.exists_oneWay_iff_exists_mildlyHardOnAverageENat_timeBounded` give the
  exact-hardness equivalence and its extended-natural formulation.
* `Cslib.Crypto.CondEPPRG.exists_mildlyHardOnAverageToApprox_timeBoundedNat_log_succ`
  gives the polynomial threshold from a conditional generator.
* `Cslib.Crypto.OneWay.exists_mildlyHardOnAverageToApprox_timeBoundedNat_log_succ` and
  `Cslib.Crypto.OneWay.exists_eventually_real_abs_sub_le_timeBoundedNat` give polynomial
  thresholds for rounded and real logarithmic windows from a one-way function.

## References

* [Y. Liu and R. Pass, *On One-Way Functions and Kolmogorov Complexity*][LiuPass2020],
  full version `arXiv:2009.11514v1` (Sections 3, 4, and 5).
-/

public section

namespace Cslib.Crypto

open Cslib.Complexity Probability Probability.PMF BitString Filter Kolmogorov Turing.MultiTapeTM

/-! ### Truncated generator and threshold distinguisher for Theorem 5.2 -/

private def truncGen (G : List Bool → List Bool) (p : ℕ × List Bool) : List Bool :=
  (G p.2).take ((G p.2).length - p.1)

private theorem computableInPolyTime_truncGen {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) :
    ComputableInPolyTime (truncGen G) (encProd encUnary encBits) encBits := by
  realize_ppt [truncGen]

private def thresholdValue (γ d c n : ℕ) : ℕ :=
  let m := n + γ * Nat.log 2 n - c
  m - (2 * Nat.log 2 n + 3) - d * (Nat.log 2 m + 1)

private noncomputable def thresholdDistinguisher (γ d c : ℕ) (H : List Bool → ProbComp ℕ) :
    Distinguisher := fun n y =>
  (fun v => decide (thresholdValue γ d c n ≤ v)) <$>
    H (y.take (n + γ * Nat.log 2 n - c))

private theorem isPPT_thresholdDistinguisher (γ d c : ℕ) {H : List Bool → ProbComp ℕ}
    (hH : IsPPTOn encBits encNat H) :
    IsPPT encBool (thresholdDistinguisher γ d c H) := by
  realize_ppt [thresholdDistinguisher, thresholdValue]

/-! ### Threshold reduction from short descriptions of truncated outputs -/

private theorem threshold_arith_bounds {γ d a b n c m : ℕ}
    (hγ : 2 * d + a + 3 ≤ γ) (hc_le : c ≤ γ + 1)
    (hn_4γ : 4 * (γ + 1) + 4 ≤ n) (hlog_n_ge : γ + 2 * d + b + 6 ≤ Nat.log 2 n)
    (hm_def : m = n + γ * Nat.log 2 n - c) :
    n ≤ m ∧
      n + a * Nat.log 2 n + b < m - (2 * Nat.log 2 n + 3) - d * (Nat.log 2 m + 1) ∧
      4 * (m : ℝ) ≤ (n : ℝ) ^ 2 := by
  have hm : m ≤ n + γ * Nat.log 2 n := by omega
  have hsq : 4 * m ≤ n ^ 2 := calc
    _ ≤ 4 * ((γ + 1) * n) := by nlinarith only [hm, Nat.log_le_self 2 n]
    _ ≤ n ^ 2 := by rw [← Nat.mul_assoc, sq]; exact Nat.mul_le_mul_right _ (by omega)
  have hlog_m_le : Nat.log 2 m ≤ 2 * Nat.log 2 n + 1 := by
    have h := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    apply Nat.le_of_lt_succ
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [show (2 * Nat.log 2 n + 1).succ = (Nat.log 2 n + 1) * 2 by omega, pow_mul]
    exact lt_of_le_of_lt (by omega : m ≤ n ^ 2) (Nat.pow_lt_pow_left h (by decide))
  have hbound_log :
      n + a * Nat.log 2 n + b + (2 * Nat.log 2 n + 3) +
        d * (Nat.log 2 m + 1) + c < n + γ * Nat.log 2 n := by
    nlinarith only [hγ, hc_le, hlog_n_ge, hlog_m_le]
  exact ⟨by omega, by omega, by exact_mod_cast hsq⟩

private theorem condEPPRG_real_threshold_accept_le_of_take_le
    {G : List Bool → List Bool} {γ α d : ℕ}
    (hG_len : ∀ z : List Bool, (G z).length = z.length + γ * Nat.log 2 z.length)
    {a b n c m : ℕ} {t : ℕ → ℕ}
    (hwit_n : ∀ z : List Bool, z.length = n →
      timeBoundedNat t ((G z).take ((G z).length - c)) ≤ n + a * Nat.log 2 n + b)
    (E_n : Finset (BitString n)) (hE_n : E_n.Nonempty)
    (hn_ent : (n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) ≤
      PMF.entropy ((PMF.uniformOfFinset E_n hE_n).map fun x =>
        BitString.ofList (n + γ * Nat.log 2 n) (G (List.ofFn x))))
    (hlog_bound : (γ + 5) + α * Nat.log 2 n ≤ n)
    (hc_le : c ≤ γ + 1) (hm_def : m = n + γ * Nat.log 2 n - c)
    (hm_le_m₀ : m ≤ n + γ * Nat.log 2 n) (hm_pos : 1 ≤ m)
    (hKt_low : n + a * Nat.log 2 n + b <
      m - (2 * Nat.log 2 n + 3) - d * (Nat.log 2 m + 1))
    (H : List Bool → ProbComp ℕ) :
    ((((PMF.uniformOfFinset E_n hE_n).map List.ofFn).map G).bind
      (fun y => ProbComp.eval (thresholdDistinguisher γ d c H n y)) true).toReal ≤
      1 - 1 / (m : ℝ) +
      (2 : ℝ) ^ ((m : ℝ) - (((n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) - (c : ℝ)) - 3)) *
        (1 - (((BitString.uniformList m).bind fun x =>
          (ProbComp.eval (H x)).map fun v =>
            decide (timeBoundedNat t x - d * (Nat.log 2 m + 1) ≤ v ∧
              v ≤ timeBoundedNat t x)) true).toReal) := by
  set m₀ := n + γ * Nat.log 2 n with hm₀_def
  set k := 2 * Nat.log 2 n + 3 with hk_def
  set g_err := d * (Nat.log 2 m + 1) with hg_err_def
  have hthr_eq : thresholdValue γ d c n = m - k - g_err := by
    simp only [thresholdValue, ← hm₀_def, ← hm_def, ← hk_def, ← hg_err_def]
  let p_full : PMF (BitString m₀) :=
    (PMF.uniformOfFinset E_n hE_n).map fun x => BitString.ofList m₀ (G (List.ofFn x))
  let pG_dist : PMF (BitString m) :=
    p_full.map fun y => BitString.ofList m ((List.ofFn y).take m)
  have hpG_map :
      pG_dist.map List.ofFn =
        (((PMF.uniformOfFinset E_n hE_n).map List.ofFn).map G).map (List.take m) := by
    simp only [pG_dist, p_full, PMF.map_comp, Function.comp_def]
    congr 1 with x : 1
    simp [BitString.ofFn_ofList, hG_len, ← hm₀_def, hm_le_m₀]
  have hreal_eq :
      ((((PMF.uniformOfFinset E_n hE_n).map List.ofFn).map G).bind fun y =>
        ProbComp.eval (thresholdDistinguisher γ d c H n y)) =
      (pG_dist.map List.ofFn).bind fun y =>
        (ProbComp.eval (H y)).map fun v => decide (m - k - g_err ≤ v) := by
    simp only [hpG_map, pmf_norm, thresholdDistinguisher, ← hm₀_def, ← hm_def, hthr_eq]
  set B : ℝ := (n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) - (c : ℝ) with hB_def
  have hB3 : 3 ≤ B := by cast_linarith [hB_def, hlog_bound, hc_le]
  have hent_pG : B ≤ PMF.entropy pG_dist := by
    have htake := entropy_ofList_take_ge hm_le_m₀ p_full
    cast_linarith [hB_def, hn_ent, htake, show m₀ - m = c by omega]
  have hlow : ∀ y ∈ pG_dist.support, timeBoundedNat t (List.ofFn y) < m - k - g_err := by
    intro y hy
    have hy' : List.ofFn y ∈ (pG_dist.map List.ofFn).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩
    rw [hpG_map] at hy'
    supp_cases hy' with ⟨_, ⟨_, ⟨x, -, rfl⟩, rfl⟩, hwy⟩
    have hKt := hwit_n (List.ofFn x) List.length_ofFn
    rw [hG_len, List.length_ofFn, ← hm₀_def, ← hm_def, hwy] at hKt
    exact hKt.trans_lt hKt_low
  rw [hreal_eq]
  exact generator_threshold_accept_le hm_pos hB3 hent_pG k g_err hlow (fun y => ProbComp.eval (H y))

private theorem oneSided_succ_le_of_threshold_bounds
    {γ α n c m : ℕ} (hn_pos : 1 ≤ n) (hm_ge_n : n ≤ m)
    (hm_le_nsq : 4 * (m : ℝ) ≤ (n : ℝ) ^ 2) (hm_add : m + c = n + γ * Nat.log 2 n)
    {p_succ p_ideal p_real : ℝ} (hp_succ_le : p_succ ≤ 1)
    (hclaim1 : p_succ - (2 : ℝ) ^ (-((2 * Nat.log 2 n + 3 : ℕ) : ℝ)) ≤ p_ideal)
    (hclaim2 : p_real ≤ 1 - 1 / (m : ℝ) +
      (2 : ℝ) ^ ((m : ℝ) - (((n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) - (c : ℝ)) - 3)) *
        (1 - p_succ))
    (hadv_diff : p_ideal - p_real ≤ 1 / (n : ℝ) ^ 2) :
    p_succ ≤ 1 - 1 / ((16 * (m + 1) ^ (γ + α + 2) : ℕ) : ℝ) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (hn_pos.trans hm_ge_n)
  -- Both the uniform counting error and the distinguishing advantage cost at most 1/n².
  have hk : (2 : ℝ) ^ (-((2 * Nat.log 2 n + 3 : ℕ) : ℝ)) ≤ 1 / (n : ℝ) ^ 2 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    refine inv_anti₀ (by positivity) ?_
    have h := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le 2
    rw [← Nat.pow_mul] at h
    exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide)
      (by omega : (Nat.log 2 n + 1) * 2 ≤ 2 * Nat.log 2 n + 3))
  let B := (n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) - (c : ℝ)
  have hgap : 4 / (n : ℝ) ^ 2 ≤ 1 / (m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hm, one_mul]
    exact hm_le_nsq
  have hfail : 1 / (n : ℝ) ^ 2 ≤ (1 + (2 : ℝ) ^ ((m : ℝ) - (B - 3))) * (1 - p_succ) := by
    unfold B
    rw [show 4 / (n : ℝ) ^ 2 = 4 * (1 / (n : ℝ) ^ 2) by ring] at hgap
    linarith only [hclaim1, hclaim2, hadv_diff, hk, hgap, show 0 < 1 / (n : ℝ) ^ 2 by positivity]
  -- Bound the entropy amplification and cancel the two remaining powers of m + 1.
  have hamp : 1 + (2 : ℝ) ^ ((m : ℝ) - (B - 3)) ≤ 16 * ((m : ℝ) + 1) ^ (γ + α) := by
    have hexp : (m : ℝ) - (B - 3) = (((γ + α) * Nat.log 2 n + 3 : ℕ) : ℝ) := by
      unfold B
      cast_linarith
    rw [hexp, Real.rpow_natCast, pow_add, Nat.mul_comm, pow_mul]
    have hbase : 2 ^ Nat.log 2 n ≤ m + 1 :=
      (Nat.pow_log_le_self 2 (by omega : n ≠ 0)).trans (by omega)
    have hpow : ((2 : ℝ) ^ Nat.log 2 n) ^ (γ + α) ≤ ((m : ℝ) + 1) ^ (γ + α) := by
      exact_mod_cast Nat.pow_le_pow_left hbase (γ + α)
    linarith only [hpow, one_le_pow₀ (show (1 : ℝ) ≤ m + 1 by linarith) (n := γ + α)]
  rw [le_sub_comm]
  push_cast
  have h : 1 / ((m : ℝ) + 1) ^ 2 ≤ 16 * ((m : ℝ) + 1) ^ (γ + α) * (1 - p_succ) :=
    calc
      _ ≤ 1 / (n : ℝ) ^ 2 := by gcongr; exact_mod_cast hm_ge_n.trans (Nat.le_succ m)
      _ ≤ _ := hfail.trans (mul_le_mul_of_nonneg_right hamp (sub_nonneg.mpr hp_succ_le))
  rw [pow_add]
  field_simp at h ⊢
  linarith

private theorem CondEPPRG.mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le
    {G : List Bool → List Bool} {γ α : ℕ} (d a b : ℕ) (hγ : 2 * d + a + 3 ≤ γ)
    (hG : CondEPPRG G (fun n => 1 / (n : ℝ) ^ 2) γ α) {t : ℕ → ℕ}
    (ht : ∀ᶠ m : ℕ in atTop, m + 1 ≤ t m)
    (hwit : ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, c ≤ γ + 1 → ∀ z : List Bool, z.length = n →
      timeBoundedNat t ((G z).take ((G z).length - c)) ≤ n + a * Nat.log 2 n + b) :
    MildlyHardOnAverageToOneSidedApprox
      (fun n => d * (Nat.log 2 n + 1)) (timeBoundedNat t) := by
  obtain ⟨_, hG_len, E, hE, hG_sec, hG_ent⟩ := hG
  let q : Polynomial ℕ := Polynomial.C 16 * (Polynomial.X + 1) ^ (γ + α + 2)
  have hq_eval (m : ℕ) : q.eval m = 16 * (m + 1) ^ (γ + α + 2) := by simp [q]
  have hq_pos (m : ℕ) : 0 < q.eval m := by rw [hq_eval]; positivity
  refine ⟨q, hq_pos, fun H hH => ?_⟩
  let A (c : Fin (γ + 2)) := thresholdDistinguisher γ d c.val H
  have hsec : ∀ᶠ n : ℕ in atTop, ∀ c,
      (Game.advantage (condEPPRGRealGame G E hE (A c) n)
        (condEPPRGIdealGame γ (A c) n) : ℝ) ≤ 1 / (n : ℝ) ^ 2 :=
    Filter.eventually_all.mpr fun c => hG_sec _ (isPPT_thresholdDistinguisher γ d c.val hH)
  -- Choose the first stretch reaching m. Successive stretches differ by at most γ + 1.
  let L (n : ℕ) := n + γ * Nat.log 2 n + 1
  let seed (m : ℕ) := GeneratorReindex.parameter L m + 1
  have hs : Tendsto seed atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (GeneratorReindex.parameter_tendsto L)
  filter_upwards [ht, eventually_ge_atTop 1, hs.eventually hsec, hs.eventually hG_ent,
    hs.eventually hwit, hs.eventually_ge_atTop (4 * (γ + 1) + 4),
    hs.eventually (Nat.eventually_le_log (γ + 2 * d + b + 6) Nat.one_lt_two),
    hs.eventually (Nat.eventually_add_mul_log_le (γ + 5) α Nat.one_lt_two)]
    with m ht_m hm hn_sec hn_ent hn_wit hn hlog hlog_bound
  let n := seed m
  have hreach : m ≤ n + γ * Nat.log 2 n :=
    Nat.le_of_lt_succ (GeneratorReindex.lt_length_succ_parameter
      (length := L) (fun j => by unfold L; omega) m)
  let c := n + γ * Nat.log 2 n - m
  have hc : c ≤ γ + 1 := by
    have hfit := GeneratorReindex.parameter_fits (show L 0 ≤ m by simpa [L])
    have := Nat.mul_le_mul_left γ (Nat.log_add_one_le 2 (GeneratorReindex.parameter L m))
    rw [Nat.mul_add, Nat.mul_one] at this
    dsimp only [c, n, seed, L] at hfit this ⊢
    omega
  have heq : m = n + γ * Nat.log 2 n - c := (Nat.sub_sub_self hreach).symm
  obtain ⟨hnm, hlow, hsq⟩ := threshold_arith_bounds hγ hc hn hlog heq
  have hreal := condEPPRG_real_threshold_accept_le_of_take_le hG_len (hn_wit c hc)
    (E n) (hE n) hn_ent hlog_bound hc heq hreach hm hlow H
  have hideal :
      condEPPRGIdealGame γ (thresholdDistinguisher γ d c H) n =
      (BitString.uniformList m).bind fun y =>
        (ProbComp.eval (H y)).map fun v =>
          decide (m - (2 * Nat.log 2 n + 3) - d * (Nat.log 2 m + 1) ≤ v) := by
    simp only [condEPPRGIdealGame, distinguishingGame, Game.withSetup, thresholdDistinguisher,
      thresholdValue, ProbComp.eval_map, ← heq, ← BitString.uniformList_take hreach, PMF.bind_map]
    rfl
  have hadv := hn_sec ⟨c, by omega⟩
  rw [hideal, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    abs_sub_comm] at hadv
  rw [hq_eval]
  exact oneSided_succ_le_of_threshold_bounds (by omega) hnm hsq (Nat.add_sub_of_le hreach)
    (toReal_apply_le_one _ _) (uniformList_threshold_accept_ge ht_m
      (2 * Nat.log 2 n + 3) (d * (Nat.log 2 m + 1)) (fun y => ProbComp.eval (H y)))
    hreal ((le_abs_self _).trans hadv)

/-- The rounded window is computable, so shifting the heuristic converts a one-sided error
of twice that size to a symmetric error. -/
private theorem mildlyHardOnAverageToApprox_log_succ_of_oneSided (d : ℕ)
    {f : List Bool → ℕ}
    (h : MildlyHardOnAverageToOneSidedApprox (fun n => 2 * d * (Nat.log 2 n + 1)) f) :
    MildlyHardOnAverageToApprox (fun n => d * (Nat.log 2 n + 1)) f :=
  MildlyHardOnAverageToOneSidedApprox.mildlyHardOnAverageToApprox (by realize_ppt)
    (by simpa only [Nat.mul_assoc] using h)

/-- Polynomial-threshold step based on [Liu and Pass, proof of Theorem 5.2, §5.2][LiuPass2020].
If $G$ is a $(1 / n^2, \gamma)$-condEP-PRG with entropy-loss constant $\alpha$ and stretch factor
$\gamma \ge 2 d + 3$, then there exists a polynomial $p_G$ (with $n + 1 \le p_G(n)$ for all $n$)
such that for every time bound $t : \mathbb{N} \to \mathbb{N}$ dominating $p_G$,
`Kolmogorov.timeBoundedNat t` is mildly hard on average to one-sidedly approximate within the
upper-rounded log window $d (\lfloor \log_2 n \rfloor + 1)$ (`d * (Nat.log 2 n + 1)`) against
uniform strict PPT heuristics. -/
theorem CondEPPRG.exists_mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_log_succ
    {G : List Bool → List Bool} {γ α : ℕ} (d : ℕ) (hγ : 2 * d + 3 ≤ γ)
    (hG : CondEPPRG G (fun n => 1 / (n : ℝ) ^ 2) γ α) :
    ∃ pG : Polynomial ℕ, (∀ n, n + 1 ≤ pG.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, pG.eval n ≤ t n) →
        MildlyHardOnAverageToOneSidedApprox
          (fun n => d * (Nat.log 2 n + 1)) (timeBoundedNat t) := by
  have hG_len := hG.2.1
  obtain ⟨p₀, c_sim, hp₀_ge, hp₀_mono, hbound₀⟩ :=
    exists_timeBounded_of_computableInPolyTime (computableInPolyTime_truncGen hG.1)
  let pG : Polynomial ℕ := p₀.comp (Polynomial.X + Polynomial.C (2 * γ + 3))
  have hpG_eval (m : ℕ) : pG.eval m = p₀.eval (m + (2 * γ + 3)) := by simp [pG]
  have hpG_ge (m : ℕ) : m + 1 ≤ pG.eval m :=
    (Nat.succ_le_succ (Nat.le_add_right m _)).trans ((hp₀_ge _).trans_eq (hpG_eval m).symm)
  refine ⟨pG, hpG_ge, fun {t} ht => ?_⟩
  have hclock (m : ℕ) := (hpG_ge m).trans (ht m)
  refine hG.mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le d 0
    (2 * γ + 3 + c_sim) (by omega) (.of_forall hclock) ?_
  filter_upwards [eventually_ge_atTop 4] with n hn c hc z hz
  let y := truncGen G (c, z)
  have hyn : n ≤ y.length := by
    have hlog : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
    have := Nat.mul_le_mul_left γ hlog
    simp only [y, truncGen, List.length_take, hG_len, hz]
    omega
  have hlen : (encProd encUnary encBits (c, z)).length ≤ n + (2 * γ + 3) := by
    enc_len [hz]
  have hpoly : p₀.eval (encProd encUnary encBits (c, z)).length ≤ t y.length :=
    (hp₀_mono (hlen.trans (Nat.add_le_add_right hyn _))).trans
      ((hpG_eval _).symm.le.trans (ht _))
  exact ((timeBoundedNat_le_iff (timeBounded_ne_top (hclock y.length))).mpr
    (hbound₀ (c, z) hpoly)).trans (by omega)

/-- One-sided $(d \lfloor \log_2 n \rfloor)$-approximation corollary of
`CondEPPRG.exists_mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_log_succ`
($\gamma \ge 2 d + 3$). -/
theorem CondEPPRG.exists_mildlyHardOnAverageToOneSidedApprox_timeBoundedNat
    {G : List Bool → List Bool} {γ α : ℕ} (d : ℕ) (hγ : 2 * d + 3 ≤ γ)
    (hG : CondEPPRG G (fun n => 1 / (n : ℝ) ^ 2) γ α) :
    ∃ pG : Polynomial ℕ, (∀ n, n + 1 ≤ pG.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, pG.eval n ≤ t n) →
        MildlyHardOnAverageToOneSidedApprox (fun n => d * Nat.log 2 n) (timeBoundedNat t) :=
  let ⟨pG, hpG, h⟩ :=
    hG.exists_mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_log_succ d hγ
  ⟨pG, hpG, fun ht => (h ht).mono fun _ => Nat.mul_le_mul_left d (Nat.le_succ _)⟩

/-- Polynomial-threshold step based on [Liu and Pass, proof of Theorem 5.2, §5.2][LiuPass2020].
If $G$ is a $(1 / n^2, \gamma)$-condEP-PRG with entropy-loss constant $\alpha$ and stretch factor
$\gamma \ge 4 d + 3$, then there exists a polynomial $p_G$ (with $n + 1 \le p_G(n)$ for all $n$)
such that for every time bound $t : \mathbb{N} \to \mathbb{N}$ dominating $p_G$,
`Kolmogorov.timeBoundedNat t` is mildly hard on average to symmetrically approximate within the
upper-rounded log window $d (\lfloor \log_2 n \rfloor + 1)$ (`d * (Nat.log 2 n + 1)`) against
uniform strict PPT heuristics. -/
theorem CondEPPRG.exists_mildlyHardOnAverageToApprox_timeBoundedNat_log_succ
    {G : List Bool → List Bool} {γ α : ℕ} (d : ℕ) (hγ : 4 * d + 3 ≤ γ)
    (hG : CondEPPRG G (fun n => 1 / (n : ℝ) ^ 2) γ α) :
    ∃ pG : Polynomial ℕ, (∀ n, n + 1 ≤ pG.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, pG.eval n ≤ t n) →
        MildlyHardOnAverageToApprox
          (fun n => d * (Nat.log 2 n + 1)) (timeBoundedNat t) := by
  obtain ⟨pG, hpG, h⟩ :=
    hG.exists_mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_log_succ (2 * d) (by omega)
  exact ⟨pG, hpG, fun ht => mildlyHardOnAverageToApprox_log_succ_of_oneSided d (h ht)⟩

/-- Symmetric $(d \lceil \log_2 n \rceil)$-approximation corollary of
`CondEPPRG.exists_mildlyHardOnAverageToApprox_timeBoundedNat_log_succ` ($\gamma \ge 4 d + 3$). -/
theorem CondEPPRG.exists_mildlyHardOnAverageToApprox_timeBoundedNat_clog
    {G : List Bool → List Bool} {γ α : ℕ} (d : ℕ) (hγ : 4 * d + 3 ≤ γ)
    (hG : CondEPPRG G (fun n => 1 / (n : ℝ) ^ 2) γ α) :
    ∃ pG : Polynomial ℕ, (∀ n, n + 1 ≤ pG.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, pG.eval n ≤ t n) →
        MildlyHardOnAverageToApprox (fun n => d * Nat.clog 2 n) (timeBoundedNat t) :=
  let ⟨pG, hpG, h⟩ := hG.exists_mildlyHardOnAverageToApprox_timeBoundedNat_log_succ d hγ
  ⟨pG, hpG, fun ht =>
    (h ht).mono fun n => Nat.mul_le_mul_left d (nat_clog_two_le_log_two_succ n)⟩

/-- Symmetric $(d \lfloor \log_2 n \rfloor)$-approximation corollary of
`CondEPPRG.exists_mildlyHardOnAverageToApprox_timeBoundedNat_log_succ` ($\gamma \ge 4 d + 3$). -/
theorem CondEPPRG.exists_mildlyHardOnAverageToApprox_timeBoundedNat
    {G : List Bool → List Bool} {γ α : ℕ} (d : ℕ) (hγ : 4 * d + 3 ≤ γ)
    (hG : CondEPPRG G (fun n => 1 / (n : ℝ) ^ 2) γ α) :
    ∃ pG : Polynomial ℕ, (∀ n, n + 1 ≤ pG.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, pG.eval n ≤ t n) →
        MildlyHardOnAverageToApprox (fun n => d * Nat.log 2 n) (timeBoundedNat t) :=
  let ⟨pG, hpG, h⟩ := hG.exists_mildlyHardOnAverageToApprox_timeBoundedNat_log_succ d hγ
  ⟨pG, hpG, fun ht => (h ht).mono fun _ => Nat.mul_le_mul_left d (Nat.le_succ _)⟩

/-- Exact hardness above the generator-dependent polynomial threshold for `γ ≥ 3`.
This uses the zero-error case of the symmetric approximation bound. -/
theorem CondEPPRG.exists_mildlyHardOnAverage_timeBoundedNat
    {G : List Bool → List Bool} {γ α : ℕ} (hγ : 3 ≤ γ)
    (hG : CondEPPRG G (fun n => 1 / (n : ℝ) ^ 2) γ α) :
    ∃ pG : Polynomial ℕ, (∀ n, n + 1 ≤ pG.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, pG.eval n ≤ t n) →
        MildlyHardOnAverage (timeBoundedNat t) :=
  let ⟨pG, hpG, h⟩ :=
    hG.exists_mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_log_succ 0 (by omega)
  ⟨pG, hpG, fun ht => (h ht).mildlyHardOnAverage⟩

/-- **Library corollary:** deterministic polynomial-time heuristic specialization of
`CondEPPRG.exists_mildlyHardOnAverageToApprox_timeBoundedNat` ($\gamma \ge 4 d + 3$). -/
theorem CondEPPRG.exists_mildlyHardOnAverageToApproxDet_timeBoundedNat
    {G : List Bool → List Bool} {γ α : ℕ} (d : ℕ) (hγ : 4 * d + 3 ≤ γ)
    (hG : CondEPPRG G (fun n => 1 / (n : ℝ) ^ 2) γ α) :
    ∃ pG : Polynomial ℕ, (∀ n, n + 1 ≤ pG.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, pG.eval n ≤ t n) →
        MildlyHardOnAverageToApproxDet (fun n => d * Nat.log 2 n) (timeBoundedNat t) :=
  let ⟨pG, hpG, h⟩ := hG.exists_mildlyHardOnAverageToApprox_timeBoundedNat d hγ
  ⟨pG, hpG, fun ht => (h ht).mildlyHardOnAverageToApproxDet⟩

/-- **Library corollary:** deterministic polynomial-time heuristic specialization of
`CondEPPRG.exists_mildlyHardOnAverage_timeBoundedNat` ($\gamma \ge 3$). -/
theorem CondEPPRG.exists_mildlyHardOnAverageDet_timeBoundedNat
    {G : List Bool → List Bool} {γ α : ℕ} (hγ : 3 ≤ γ)
    (hG : CondEPPRG G (fun n => 1 / (n : ℝ) ^ 2) γ α) :
    ∃ pG : Polynomial ℕ, (∀ n, n + 1 ≤ pG.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, pG.eval n ≤ t n) →
        MildlyHardOnAverageDet (timeBoundedNat t) :=
  let ⟨pG, hpG, h⟩ := hG.exists_mildlyHardOnAverage_timeBoundedNat hγ
  ⟨pG, hpG, fun ht => (h ht).mildlyHardOnAverageDet⟩

/-- **Library corollary:** `ℕ∞`-valued `Kolmogorov.timeBounded` version of
`CondEPPRG.exists_mildlyHardOnAverage_timeBoundedNat`. -/
theorem CondEPPRG.exists_mildlyHardOnAverageENat_timeBounded
    {G : List Bool → List Bool} {γ α : ℕ} (hγ : 3 ≤ γ)
    (hG : CondEPPRG G (fun n => 1 / (n : ℝ) ^ 2) γ α) :
    ∃ pG : Polynomial ℕ, (∀ n, n + 1 ≤ pG.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, pG.eval n ≤ t n) →
        MildlyHardOnAverageENat (timeBounded t) :=
  let ⟨pG, hpG, h⟩ := hG.exists_mildlyHardOnAverage_timeBoundedNat hγ
  ⟨pG, hpG, fun ht =>
    (mildlyHardOnAverageENat_timeBounded_iff (fun n => (hpG n).trans (ht n))).mpr (h ht)⟩

/-! ### Hardness above a polynomial threshold from one-way functions -/

/-- Approximation hardness above a polynomial threshold depending on the error scale.
If $f$ is a one-way function, then for every approximation constant $d \in \mathbb{N}$ there exists
a polynomial $p \in \mathbb{N}[X]$ with $p(n) \ge n + 1$ such that for every time bound
$t : \mathbb{N} \to \mathbb{N}$ satisfying $t(n) \ge p(n)$ for all $n$, `timeBoundedNat t` is
mildly hard on average to symmetrically approximate within the upper-rounded integer log window
$d (\lfloor \log_2 n \rfloor + 1)$ (`d * (Nat.log 2 n + 1)`) against uniform strict PPT
heuristics. -/
theorem OneWay.exists_mildlyHardOnAverageToApprox_timeBoundedNat_log_succ
    {f : List Bool → List Bool} (hf : OneWay f) (d : ℕ) :
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
        MildlyHardOnAverageToApprox
          (fun n => d * (Nat.log 2 n + 1)) (timeBoundedNat t) :=
  let ⟨_, _, hG⟩ := hf.exists_condEPPRG 2 (4 * d + 3)
  hG.exists_mildlyHardOnAverageToApprox_timeBoundedNat_log_succ d le_rfl

/-- Approximation hardness above a polynomial threshold depending on the error scale.
If $f$ is a one-way function, then for every $d \in \mathbb{N}$ there exists a polynomial
$p \in \mathbb{N}[X]$ with $p(n) \ge n + 1$ such that for every time bound $t(n) \ge p(n)$,
`timeBoundedNat t` is mildly hard on average to symmetrically approximate within
$d \lceil \log_2 n \rceil$ (`d * Nat.clog 2 n`) against uniform strict PPT heuristics. -/
theorem OneWay.exists_mildlyHardOnAverageToApprox_timeBoundedNat_clog
    {f : List Bool → List Bool} (hf : OneWay f) (d : ℕ) :
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
        MildlyHardOnAverageToApprox (fun n => d * Nat.clog 2 n) (timeBoundedNat t) :=
  let ⟨p, hp, h⟩ := hf.exists_mildlyHardOnAverageToApprox_timeBoundedNat_log_succ d
  ⟨p, hp, fun ht =>
    (h ht).mono fun n => Nat.mul_le_mul_left d (nat_clog_two_le_log_two_succ n)⟩

/-- Approximation hardness above a polynomial threshold depending on the error scale.
If $f$ is a one-way function, then for every $d \in \mathbb{N}$ there exists a polynomial
$p \in \mathbb{N}[X]$ with $p(n) \ge n + 1$ such that for every time bound $t(n) \ge p(n)$,
`timeBoundedNat t` is mildly hard on average to symmetrically approximate within
$d \lfloor \log_2 n \rfloor$ (`d * Nat.log 2 n`) against uniform strict PPT heuristics. -/
theorem OneWay.exists_mildlyHardOnAverageToApprox_timeBoundedNat
    {f : List Bool → List Bool} (hf : OneWay f) (d : ℕ) :
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
        MildlyHardOnAverageToApprox (fun n => d * Nat.log 2 n) (timeBoundedNat t) :=
  let ⟨p, hp, h⟩ := hf.exists_mildlyHardOnAverageToApprox_timeBoundedNat_log_succ d
  ⟨p, hp, fun ht => (h ht).mono fun _ => Nat.mul_le_mul_left d (Nat.le_succ _)⟩

/-- Approximation hardness above a polynomial threshold depending on the error scale.
If $f$ is a one-way function, then for every $d \in \mathbb{N}$ there exists a polynomial
$p \in \mathbb{N}[X]$ with $p(n) \ge n + 1$ such that for every time bound $t(n) \ge p(n)$,
there exists a positive polynomial $q$ such that for every uniform strict PPT heuristic
$\mathcal{H} : \{0, 1\}^* \to \mathrm{ProbComp}\ \mathbb{N}$ and all sufficiently large $n$,
$$\Pr_{x \leftarrow \{0, 1\}^n, v \leftarrow \mathcal{H}(x)}[|(v : \mathbb{R}) - K^t(x)| \le
  d \log_2 n] \le 1 - \frac{1}{q(n)}.$$ -/
theorem OneWay.exists_eventually_real_abs_sub_le_timeBoundedNat
    {f : List Bool → List Bool} (hf : OneWay f) (d : ℕ) :
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
        ∃ q : Polynomial ℕ, (∀ n, 0 < q.eval n) ∧
          ∀ H : List Bool → ProbComp ℕ, IsPPTOn encBits encNat H →
            ∀ᶠ n in atTop,
              (((BitString.uniformList n).bind fun x =>
                (ProbComp.eval (H x)).map fun v : ℕ =>
                  decide (|(v : ℝ) - (timeBoundedNat t x : ℝ)| ≤
                    (d : ℝ) * Real.logb 2 (n : ℝ))) true).toReal ≤
                1 - 1 / ((q.eval n : ℕ) : ℝ) :=
  let ⟨p, hp, h⟩ := hf.exists_mildlyHardOnAverageToApprox_timeBoundedNat_log_succ d
  ⟨p, hp, fun ht => (h ht).eventually_real_abs_sub_le⟩

/-- Exact hardness above a polynomial threshold, implying [Liu and Pass, Theorem 3.1(b),
§3, p. 9][LiuPass2020] in the multi-tape model.
If $f$ is a one-way function, then there exists a polynomial $p \in \mathbb{N}[X]$ with
$p(n) \ge n + 1$ such that for every time bound $t(n) \ge p(n)$, `timeBoundedNat t` is mildly hard
on average against uniform strict PPT heuristics. -/
theorem OneWay.exists_mildlyHardOnAverage_timeBoundedNat
    {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
        MildlyHardOnAverage (timeBoundedNat t) :=
  let ⟨_, _, hG⟩ := hf.exists_condEPPRG 2 3
  hG.exists_mildlyHardOnAverage_timeBoundedNat le_rfl

/-- **Library corollary:** deterministic polynomial-time heuristic specialization of
`OneWay.exists_mildlyHardOnAverageToApprox_timeBoundedNat`. -/
theorem OneWay.exists_mildlyHardOnAverageToApproxDet_timeBoundedNat
    {f : List Bool → List Bool} (hf : OneWay f) (d : ℕ) :
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
        MildlyHardOnAverageToApproxDet (fun n => d * Nat.log 2 n) (timeBoundedNat t) :=
  let ⟨p, hp, h⟩ := hf.exists_mildlyHardOnAverageToApprox_timeBoundedNat d
  ⟨p, hp, fun ht => (h ht).mildlyHardOnAverageToApproxDet⟩

/-- **Library corollary:** deterministic polynomial-time heuristic specialization of
`OneWay.exists_mildlyHardOnAverage_timeBoundedNat`. -/
theorem OneWay.exists_mildlyHardOnAverageDet_timeBoundedNat
    {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
        MildlyHardOnAverageDet (timeBoundedNat t) :=
  let ⟨p, hp, h⟩ := hf.exists_mildlyHardOnAverage_timeBoundedNat
  ⟨p, hp, fun ht => (h ht).mildlyHardOnAverageDet⟩

/-- **Library corollary:** `ℕ∞`-valued `Kolmogorov.timeBounded` version of
`OneWay.exists_mildlyHardOnAverage_timeBoundedNat`. -/
theorem OneWay.exists_mildlyHardOnAverageENat_timeBounded
    {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
        MildlyHardOnAverageENat (timeBounded t) :=
  let ⟨_, _, hG⟩ := hf.exists_condEPPRG 2 3
  hG.exists_mildlyHardOnAverageENat_timeBounded le_rfl

/-- Approximation hardness above a polynomial threshold depending on the error scale.
If one-way functions exist, then for every $d \in \mathbb{N}$ there exists a polynomial
$p \in \mathbb{N}[X]$ with $p(n) \ge n + 1$ such that for every time bound $t(n) \ge p(n)$,
`timeBoundedNat t` is mildly hard on average to symmetrically approximate within
$d (\lfloor \log_2 n \rfloor + 1)$ (`d * (Nat.log 2 n + 1)`) against uniform strict PPT
heuristics. -/
theorem exists_mildlyHardOnAverageToApprox_log_succ_of_exists_oneWay
    (h : ∃ f : List Bool → List Bool, OneWay f) (d : ℕ) :
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
        MildlyHardOnAverageToApprox
          (fun n => d * (Nat.log 2 n + 1)) (timeBoundedNat t) :=
  let ⟨_, hf⟩ := h
  hf.exists_mildlyHardOnAverageToApprox_timeBoundedNat_log_succ d

/-- Approximation hardness above a polynomial threshold depending on the error scale.
If one-way functions exist, then for every $d \in \mathbb{N}$ there exists a polynomial
$p \in \mathbb{N}[X]$ with $p(n) \ge n + 1$ such that for every time bound $t(n) \ge p(n)$,
`timeBoundedNat t` is mildly hard on average to symmetrically approximate within
$d \lceil \log_2 n \rceil$ (`d * Nat.clog 2 n`) against uniform strict PPT heuristics. -/
theorem exists_mildlyHardOnAverageToApprox_clog_of_exists_oneWay
    (h : ∃ f : List Bool → List Bool, OneWay f) (d : ℕ) :
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
        MildlyHardOnAverageToApprox (fun n => d * Nat.clog 2 n) (timeBoundedNat t) :=
  let ⟨_, hf⟩ := h
  hf.exists_mildlyHardOnAverageToApprox_timeBoundedNat_clog d

/-- Approximation hardness above a polynomial threshold depending on the error scale.
If one-way functions exist, then for every $d \in \mathbb{N}$ there exists a polynomial
$p \in \mathbb{N}[X]$ with $p(n) \ge n + 1$ such that for every time bound $t(n) \ge p(n)$,
`timeBoundedNat t` is mildly hard on average to symmetrically approximate within
$d \lfloor \log_2 n \rfloor$ (`d * Nat.log 2 n`) against uniform strict PPT heuristics. -/
theorem exists_mildlyHardOnAverageToApprox_of_exists_oneWay
    (h : ∃ f : List Bool → List Bool, OneWay f) (d : ℕ) :
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
        MildlyHardOnAverageToApprox (fun n => d * Nat.log 2 n) (timeBoundedNat t) :=
  let ⟨_, hf⟩ := h
  hf.exists_mildlyHardOnAverageToApprox_timeBoundedNat d

/-- Exact hardness above a polynomial threshold, implying [Liu and Pass, Theorem 3.1(b),
§3, p. 9][LiuPass2020] in the multi-tape model.
If one-way functions exist, then there exists a polynomial $p \in \mathbb{N}[X]$ with
$p(n) \ge n + 1$ such that for every time bound $t(n) \ge p(n)$, `timeBoundedNat t` is mildly hard
on average against uniform strict PPT heuristics. -/
theorem exists_mildlyHardOnAverage_of_exists_oneWay
    (h : ∃ f : List Bool → List Bool, OneWay f) :
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
        MildlyHardOnAverage (timeBoundedNat t) :=
  let ⟨_, hf⟩ := h
  hf.exists_mildlyHardOnAverage_timeBoundedNat

/-! ### Exact hardness for some polynomial clock -/

/-- **[Liu and Pass, Theorem 3.1 (a) $\Leftrightarrow$ (b), §3, p. 9 of
arXiv:2009.11514v1][LiuPass2020]:**
One-way functions exist if and only if there exists a polynomial $p \in \mathbb{N}[X]$ with
$p(n) \ge n + 1$ for all $n$ (a sufficient clock hypothesis in the native model ensuring finite
$K^t$ via `timeBoundedNat_le_length_add`, where the source writes $t(n) > 0$) such that
`timeBoundedNat (fun n => p.eval n)` is mildly hard on average against uniform strict PPT
heuristics (`MildlyHardOnAverage`). Descriptions run the library's multi-tape machines with global
output rather than the source's single-tape machines (§2.2, p. 8). -/
theorem exists_oneWay_iff_exists_mildlyHardOnAverage_timeBoundedNat :
    (∃ f : List Bool → List Bool, OneWay f) ↔
      (∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
        MildlyHardOnAverage (timeBoundedNat fun n => p.eval n)) :=
  ⟨fun h =>
    let ⟨p, hp, hhard⟩ := exists_mildlyHardOnAverage_of_exists_oneWay h
    ⟨p, hp, hhard fun _ => le_rfl⟩,
    exists_oneWay_of_exists_mildlyHardOnAverage_timeBoundedNat⟩

/-- **`ℕ∞`-valued `Kolmogorov.timeBounded` corollary of Theorem 3.1 (a) $\Leftrightarrow$ (b):**
One-way functions exist if and only if there exists a polynomial $p \in \mathbb{N}[X]$ with
$p(n) \ge n + 1$ for all $n$ such that `timeBounded (fun n => p.eval n)` is mildly hard on
average against uniform strict PPT heuristics (`MildlyHardOnAverageENat`), in the same multi-tape
description model. -/
theorem exists_oneWay_iff_exists_mildlyHardOnAverageENat_timeBounded :
    (∃ f : List Bool → List Bool, OneWay f) ↔
      (∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
        MildlyHardOnAverageENat (timeBounded fun n => p.eval n)) :=
  ⟨fun ⟨_, hf⟩ =>
    let ⟨p, hp, hhard⟩ := hf.exists_mildlyHardOnAverageENat_timeBounded
    ⟨p, hp, hhard fun _ => le_rfl⟩,
    exists_oneWay_of_exists_mildlyHardOnAverageENat_timeBounded⟩

/-! ### Polynomial-threshold equivalences

The near-linear bounds of [Liu and Pass, Theorem 3.1(c), §3, p. 9][LiuPass2020] require
the faster printer in `LiuPass.NearLinearWitness`. -/

/-- Exact hardness above an existential polynomial threshold.
One-way functions exist if and only if there exists a polynomial $p \in \mathbb{N}[X]$ with
$p(n) \ge n + 1$ for all $n$ such that for every time bound $t(n) \ge p(n)$, `timeBoundedNat t`
is mildly hard on average against uniform strict PPT heuristics (`MildlyHardOnAverage`). -/
theorem exists_oneWay_iff_exists_forall_mildlyHardOnAverage_timeBoundedNat :
    (∃ f : List Bool → List Bool, OneWay f) ↔
      (∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
        ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
          MildlyHardOnAverage (timeBoundedNat t)) :=
  ⟨exists_mildlyHardOnAverage_of_exists_oneWay, fun ⟨p, hp, hhard⟩ =>
    exists_oneWay_of_exists_mildlyHardOnAverage_timeBoundedNat ⟨p, hp, hhard fun _ => le_rfl⟩⟩

/-- Approximation hardness above a polynomial threshold depending on the error scale.
One-way functions exist if and only if for every $d \in \mathbb{N}$ there exists a polynomial
$p \in \mathbb{N}[X]$ with $p(n) \ge n + 1$ for all $n$ such that for every time bound
$t(n) \ge p(n)$, `timeBoundedNat t` is mildly hard on average to symmetrically approximate within
$d (\lfloor \log_2 n \rfloor + 1)$ (`d * (Nat.log 2 n + 1)`) against uniform strict PPT heuristics
(`MildlyHardOnAverageToApprox`). -/
theorem exists_oneWay_iff_forall_exists_mildlyHardOnAverageToApprox_log_succ_timeBoundedNat :
    (∃ f : List Bool → List Bool, OneWay f) ↔
      (∀ d : ℕ, ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
        ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
          MildlyHardOnAverageToApprox
            (fun n => d * (Nat.log 2 n + 1)) (timeBoundedNat t)) :=
  ⟨exists_mildlyHardOnAverageToApprox_log_succ_of_exists_oneWay, fun h =>
    let ⟨p, hp, hhard⟩ := h 0
    exists_oneWay_of_exists_mildlyHardOnAverage_timeBoundedNat
      ⟨p, hp, (hhard fun _ => le_rfl).mildlyHardOnAverage⟩⟩

/-- Approximation hardness above a polynomial threshold depending on the error scale.
One-way functions exist if and only if for every $d \in \mathbb{N}$ there exists a polynomial
$p \in \mathbb{N}[X]$ with $p(n) \ge n + 1$ for all $n$ such that for every time bound
$t(n) \ge p(n)$, `timeBoundedNat t` is mildly hard on average to symmetrically approximate within
$d \lceil \log_2 n \rceil$ (`d * Nat.clog 2 n`) against uniform strict PPT heuristics
(`MildlyHardOnAverageToApprox`). -/
theorem exists_oneWay_iff_forall_exists_mildlyHardOnAverageToApprox_clog_timeBoundedNat :
    (∃ f : List Bool → List Bool, OneWay f) ↔
      (∀ d : ℕ, ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
        ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
          MildlyHardOnAverageToApprox (fun n => d * Nat.clog 2 n) (timeBoundedNat t)) :=
  ⟨exists_mildlyHardOnAverageToApprox_clog_of_exists_oneWay, fun h =>
    let ⟨p, hp, hhard⟩ := h 0
    exists_oneWay_of_exists_mildlyHardOnAverage_timeBoundedNat
      ⟨p, hp, (hhard fun _ => le_rfl).mildlyHardOnAverage⟩⟩

/-- Approximation hardness above a polynomial threshold depending on the error scale.
One-way functions exist if and only if for every $d \in \mathbb{N}$ there exists a polynomial
$p \in \mathbb{N}[X]$ with $p(n) \ge n + 1$ for all $n$ such that for every time bound
$t(n) \ge p(n)$, `timeBoundedNat t` is mildly hard on average to symmetrically approximate within
$d \lfloor \log_2 n \rfloor$ (`d * Nat.log 2 n`) against uniform strict PPT heuristics
(`MildlyHardOnAverageToApprox`). -/
theorem exists_oneWay_iff_forall_exists_mildlyHardOnAverageToApprox_timeBoundedNat :
    (∃ f : List Bool → List Bool, OneWay f) ↔
      (∀ d : ℕ, ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
        ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
          MildlyHardOnAverageToApprox (fun n => d * Nat.log 2 n) (timeBoundedNat t)) :=
  ⟨exists_mildlyHardOnAverageToApprox_of_exists_oneWay, fun h =>
    let ⟨p, hp, hhard⟩ := h 0
    exists_oneWay_of_exists_mildlyHardOnAverage_timeBoundedNat
      ⟨p, hp, (hhard fun _ => le_rfl).mildlyHardOnAverage⟩⟩

end Cslib.Crypto
