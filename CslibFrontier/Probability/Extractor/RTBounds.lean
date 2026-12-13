/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Extractor.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Foundations.BooleanAnalysis.KhintchineKahane
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Extractor.RTBounds.Basic
import CslibFrontier.Probability.PMF.Chebyshev
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.L2Uniformity
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radhakrishnan–Ta-Shma lower bounds for dispersers and seeded extractors

Non-asymptotic lower bounds for dispersers and seeded weak/strong randomness extractors
corresponding to Radhakrishnan and Ta-Shma [RadhakrishnanTaShma2000] (*SIAM J. Discrete Math.*
13(1), 2–24, 2000):

1. **Disperser predicate, seed bounds, and entropy-loss bound (`IsDisperser`,
   `isExtractor_isDisperser`, `disperser_choose_bound`, `disperser_seed_lower_bound_t`,
   `disperser_seed_lower_bound`, `disperser_seed_lower_bound_high_error`,
   `disperser_entropy_loss_lower_bound`):**
   `IsDisperser` uses non-strict `(1 - ε) * M ≤ |Γ(A)|` over `Input → Seed → Output` (`D = |Seed|`,
   `M = |Output|`) to match `Cslib.Probability.IsExtractor`'s non-strict `dist ≤ ε` (whereas
   [RadhakrishnanTaShma2000, Def. 1.2, p. 3] uses strict `>` and [Prop. 1.4, p. 4] sets
   `K = 2 ^ k`). Setting `t = ⌊ε * M⌋₊ + 1` gives `N * C(M - D, t) ≤ (K - 1) * C(M, t)`
   ([eq. (2.2), p. 6]). For [Theorem 1.5(a), p. 4; App. A, pp. 15–16],
   `disperser_seed_lower_bound` gives `D ≥ log (N / K) / (32 * ε)` on the full `1 / M ≤ ε < 1 / 2`
   branch under `2 * D ≤ M` (`disperser_seed_lower_bound_t` keeps the stronger guard
   `2 * (⌊ε * M⌋₊ + 1) ≤ M`, forcing `ε < ⌊M / 2⌋ / M`), and
   `disperser_seed_lower_bound_high_error` gives `D > log (N / K) / log (2 / (1 - ε))` for all
   `0 ≤ ε < 1` under `D ≤ (1 - ε) * M / 2` (covering the entire `1 / 2 ≤ ε < 1` branch, where
   `log (2 / (1 - ε)) ≤ 2 * log (1 / (1 - ε))`). For [Theorem 1.5(b), p. 4; §2.1, p. 6],
   `disperser_entropy_loss_lower_bound` reverses the bipartite graph on the Markov low-degree
   sub-output set `H` (`|H| ≥ M / 2`) to give `D * K / M ≥ log (1 / ε) / 64` under `2 * K ≤ N`
   and `4 * D ≤ M` (`0 < ε` is derived).
2. **Extractor seed lower bound (`extractor_seed_lower_bound`):**
   Formalizes [Theorem 1.9(a), p. 5] over the full open range **`0 < ε < 1 / 2`**: for
   `ε ≤ 1 / 16` via a Rademacher / KL change-of-measure proof, and for `1 / 16 < ε < 1 / 2`
   via `disperser_choose_bound` (showing any `(k, ε)`-extractor with `1 ≤ K`, `k ≤ log₂ K`,
   `2 * K ≤ N`, `2 * D ≤ M`, and `ε < 1 / 2` satisfies `D ≥ log (N / K) / (864 * ε²)`; `ε = 1 / 2`
   itself fails under non-strict `IsExtractor`, witnessed by `ext x () = true` with
   `D = 1`, `M = 2`).
3. **Extractor entropy-loss lower bound (`extractor_entropy_loss_lower_bound`,
   `extractor_entropy_loss_log_lower_bound`):**
   Formalizes [Theorem 1.9(b), p. 5] for all **`1 ≤ K`** (`0 ≤ k` in the base-2 logarithmic form)
   under `4 * K ≤ N` (respectively `8 * 2 ^ k ≤ N`), `2 * D ≤ M`, and `ε ≤ 1 / 2`, giving
   `M ≤ 262144 * K * D * ε²` (and `log₂ M ≤ k + log₂ D - 2 log₂ (1 / ε) + 19`). For `24 ≤ K`,
   the proof combines Bernoulli symmetrization, Khintchine–Kahane, and the exponential Chernoff
   under-half-mean bound `(2 / e)^K`; for `1 ≤ K < 24`, single-element swaps yield
   `1 / 2 ≤ (2 * K - 1) * ε`.
4. **Strong-extractor corollaries (`strongExtractor_seed_lower_bound`,
   `strongExtractor_entropy_loss_lower_bound`, `strongExtractor_entropy_loss_log_lower_bound`):**
   Immediate corollaries derived from the weak-extractor theorems via the revealed-seed map
   `s ↦ (s, ext x s)` (`[RadhakrishnanTaShma2000]` treats only weak extractors), replacing
   `2 * D ≤ M` by `2 ≤ M` and cancelling `D`.
5. **Seed-length and threshold sharpness (inline boundary examples):**
   `ext x s = s` (`M = D`) is a `(0, 0)`-extractor, showing `D < M` is necessary for weak bounds,
   and `ext x () = true` (`D = 1`, `M = 2`, where `2 * D ≤ M` holds while `D ≤ (1 - ε) * M / 2`
   and `4 * D ≤ M` fail) shows non-strict `ε = 1 / 2` escapes the `2 * D ≤ M` seed bounds.

## Main definitions

* `Cslib.Probability.IsDisperser`: `(K, ε)`-dispersers.

## Main results

* `Cslib.Probability.isExtractor_isDisperser`: every `(k, ε)`-extractor with `k ≤ log₂ K` is a
  `(K, ε)`-disperser.
* `Cslib.Probability.disperser_choose_bound`, `Cslib.Probability.disperser_seed_lower_bound_t`,
  `Cslib.Probability.disperser_seed_lower_bound`,
  `Cslib.Probability.disperser_seed_lower_bound_high_error`: binomial and logarithmic disperser
  seed lower bounds covering both the `1 / M ≤ ε < 1 / 2` and `0 ≤ ε < 1` (`ε ≥ 1 / 2`) regimes
  of Theorem 1.5(a).
* `Cslib.Probability.disperser_entropy_loss_lower_bound`: disperser entropy-loss lower bound
  `D * K / M ≥ log (1 / ε) / 64` (Theorem 1.5(b)).
* `Cslib.Probability.extractor_seed_lower_bound`,
  `Cslib.Probability.strongExtractor_seed_lower_bound`: seed lower bounds for weak extractors
  (`ε < 1 / 2`) and their strong-extractor corollaries.
* `Cslib.Probability.extractor_entropy_loss_lower_bound`,
  `Cslib.Probability.strongExtractor_entropy_loss_lower_bound`,
  `Cslib.Probability.extractor_entropy_loss_log_lower_bound`,
  `Cslib.Probability.strongExtractor_entropy_loss_log_lower_bound`: polynomial and base-2
  logarithmic entropy-loss lower bounds for all `1 ≤ K` (`0 ≤ k`) and their strong-extractor
  corollaries.

## References

* [J. Radhakrishnan, A. Ta-Shma, *Bounds for Dispersers, Extractors, and Depth-Two
  Superconcentrators*, SIAM J. Discrete Math. 13(1), 2–24, 2000][RadhakrishnanTaShma2000]
-/

public section

namespace Cslib.Probability

open Cslib.BitString Cslib.Probability.PMF Cslib.Probability.RTBounds Finset
open scoped BigOperators

section InternalHelpers

variable {Input Seed Output : Type*}

private def extDeg [Fintype Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) : ℕ :=
  (Finset.univ.filter fun s : Seed => ext x s = y).card

private noncomputable def extProb [Fintype Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) : ℝ :=
  (extDeg ext x y : ℝ) / Fintype.card Seed

private noncomputable def extBias [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) : ℝ :=
  extProb ext x y - (Fintype.card Output : ℝ)⁻¹

private noncomputable def radTest [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (r : Output → Bool) : ℝ :=
  ∑ y : Output, extBias ext x y * signVal (r y)

private noncomputable def subsetDev [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] (ext : Input → Seed → Output) (y : Output) (f : Input → Bool) : ℝ :=
  ∑ x : Input, ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) *
    bitVal ℝ (f x)

private lemma extProb_eq_map_toReal [Fintype Seed] [Nonempty Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) :
    (((PMF.uniformOfFintype Seed).map fun s => ext x s) y).toReal = extProb ext x y := by
  classical
  rw [toReal_uniformOfFintype_map_apply, Finset.dens_eq_card_div_card, NNRat.cast_div,
    NNRat.cast_natCast, NNRat.cast_natCast, extProb, extDeg]

private lemma sum_extDeg [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) :
    ∑ y : Output, extDeg ext x y = Fintype.card Seed := by
  simp only [extDeg, Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]

private lemma sum_extProb [Fintype Seed] [Nonempty Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) :
    ∑ y : Output, extProb ext x y = 1 := by
  have hD : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [extProb, ← Finset.sum_div, ← Nat.cast_sum, sum_extDeg, div_self hD]

private lemma sum_extProb_image [Fintype Seed] [Nonempty Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) :
    ∑ y ∈ Finset.univ.image (ext x), extProb ext x y = 1 := by
  have hD : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ y ∈ Finset.univ.image (ext x), extDeg ext x y = Fintype.card Seed := by
    simp only [extDeg, Finset.card_filter]
    rw [Finset.sum_comm]
    have h1 (s : Seed) :
        (∑ y ∈ Finset.univ.image (ext x), if ext x s = y then 1 else 0) = 1 := by
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ s)) h
    simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  simp only [extProb, ← Finset.sum_div, ← Nat.cast_sum, hsum, div_self hD]

open Classical in
private lemma extDist_apply_toReal [Fintype Seed] [Nonempty Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (A : Finset Input) (hA : A.Nonempty) (y : Output) :
    (((PMF.uniformOfFinset A hA).bind fun x =>
        (PMF.uniformOfFintype Seed).map fun s => ext x s) y).toReal =
      (A.card : ℝ)⁻¹ * ∑ x ∈ A, extProb ext x y := by
  rw [PMF.bind_apply, tsum_eq_sum (s := A) fun x hx => by
      simp only [PMF.uniformOfFinset_apply, ite_eq_right hx, zero_mul]]
  have hfin (x : Input) :
      (PMF.uniformOfFinset A hA x * ((PMF.uniformOfFintype Seed).map fun s => ext x s) y) ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ x) (PMF.apply_ne_top _ y)
  ennreal_to_real
  have hterm : ∑ x ∈ A, ((PMF.uniformOfFinset A hA) x).toReal *
        (((PMF.uniformOfFintype Seed).map fun s => ext x s) y).toReal =
      ∑ x ∈ A, (A.card : ℝ)⁻¹ * extProb ext x y :=
    Finset.sum_congr rfl fun x hx => by
      rw [PMF.uniformOfFinset_apply, ite_eq_left hx, extProb_eq_map_toReal]
      ennreal_to_real
  rw [hterm, ← Finset.mul_sum]

private lemma subsetDev_eq_sum_filter [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] (ext : Input → Seed → Output) (y : Output) (f : Input → Bool) :
    subsetDev ext y f = ∑ x ∈ Finset.univ.filter (fun x : Input => f x = true),
      ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) := by
  rw [subsetDev]
  have hpt (x : Input) :
      ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) * bitVal ℝ (f x) =
      if f x = true then
        (extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output else 0 := by
    cases f x <;> simp only [bitVal_true, bitVal_false, mul_one, mul_zero, ↓reduceIte,
      Bool.false_eq_true]
  simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero]

private lemma sqrt_extDeg_le_two_mul_centered [Fintype Input] [Fintype Seed] [Fintype Output]
    [Nonempty Output] [DecidableEq Output] (ext : Input → Seed → Output)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) (y : Output) (z : Input → Bool) :
    (1 / 2 : ℝ) * Real.sqrt (∑ x : Input, (extDeg ext x y : ℝ) ^ 2 * bitVal ℝ (z x)) ≤
      Real.sqrt (∑ x : Input,
        ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) ^ 2 *
          bitVal ℝ (z x)) := by
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  have hc_le : (Fintype.card Seed : ℝ) / Fintype.card Output ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hMpos (by norm_num)]; cast_linarith
  have hpt (x : Input) :
      ((1 / 4 : ℝ) * (extDeg ext x y : ℝ) ^ 2) * bitVal ℝ (z x) ≤
        ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) ^ 2 *
          bitVal ℝ (z x) := by
    refine mul_le_mul_of_nonneg_right ?_ (by cases z x <;> simp)
    rcases Nat.eq_zero_or_pos (extDeg ext x y) with h0 | hpos
    · rw [h0]; norm_num; positivity
    · cast_nlinarith
  have hsum : (1 / 4 : ℝ) * ∑ x : Input, (extDeg ext x y : ℝ) ^ 2 * bitVal ℝ (z x) ≤
      ∑ x : Input, ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) ^ 2 *
        bitVal ℝ (z x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    calc (1 / 4 : ℝ) * ((extDeg ext x y : ℝ) ^ 2 * bitVal ℝ (z x))
        = ((1 / 4 : ℝ) * (extDeg ext x y : ℝ) ^ 2) * bitVal ℝ (z x) := by ring
      _ ≤ _ := hpt x
  have hsqrt := Real.sqrt_le_sqrt hsum
  rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
    show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsqrt

private lemma min_ge_sqrt_div_sqrt_two {u : ℝ} (hu : 1 / 2 ≤ u) :
    Real.sqrt u / Real.sqrt 2 ≤ min u (Real.sqrt u) :=
  le_min ((div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
    ((Real.sqrt_le_sqrt (by nlinarith : u ≤ u ^ 2 * 2)).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq (by linarith)])))
    (div_le_self (Real.sqrt_nonneg u) (Real.one_le_sqrt.mpr (by norm_num)))

private lemma two_mul_card_le_card_prod (Seed Output : Type*) [Fintype Seed] [Fintype Output]
    (hM : 2 ≤ Fintype.card Output) :
    2 * Fintype.card Seed ≤ Fintype.card (Seed × Output) := by
  rw [Fintype.card_prod, mul_comm (Fintype.card Seed)]
  exact Nat.mul_le_mul_right _ hM

private lemma extractor_uniformFinset_dist_le [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    {A : Finset Input} (hA : K ≤ A.card)
    (hAne : A.Nonempty := Finset.card_pos.mp (by omega)) :
    dist ((PMF.uniformOfFinset A hAne).bind fun x =>
        (PMF.uniformOfFintype Seed).map fun s => ext x s)
      (PMF.uniformOfFintype Output) ≤ ε := by
  have hent : k ≤ minEntropy (PMF.uniformOfFinset A hAne) := by
    rw [minEntropy_uniformOfFinset]
    exact hk.trans (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hK)
      (by exact_mod_cast hA))
  exact hext _ hent

private lemma extractor_uniformFintype_dist_le [Fintype Input] [Nonempty Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : K ≤ Fintype.card Input) :
    dist ((PMF.uniformOfFintype Input).bind fun x =>
        (PMF.uniformOfFintype Seed).map fun s => ext x s)
      (PMF.uniformOfFintype Output) ≤ ε := by
  have hu : PMF.uniformOfFintype Input = PMF.uniformOfFinset Finset.univ Finset.univ_nonempty := by
    rw [PMF.uniformOfFintype]
  rw [hu]
  exact extractor_uniformFinset_dist_le hext hK hk
    (by simpa only [Finset.card_univ] using hKN) Finset.univ_nonempty

end InternalHelpers

section Dispersers

variable {Input Seed Output : Type*}

/-- A **`(K, ε)`-disperser** over `Input → Seed → Output` (graph-style non-strict version of
[RadhakrishnanTaShma2000, Def. 1.2, p. 3]): every set `A` of at least `K` inputs has image of size
at least `(1 - ε) * |Output|` under all seeds. -/
@[expose] def IsDisperser [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (disp : Input → Seed → Output) (K : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Finset Input, K ≤ A.card →
    (1 - ε) * Fintype.card Output ≤ (A.biUnion fun x => Finset.univ.image (disp x)).card

private lemma extractor_eps_nonneg [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : K ≤ Fintype.card Input) : 0 ≤ ε := by
  have : Nonempty Input := Fintype.card_pos_iff.mp (by omega)
  exact dist_nonneg.trans (extractor_uniformFintype_dist_le hext hK hk hKN)

/-- Every `(k, ε)`-extractor with `k ≤ log₂ K` (`1 ≤ K`) is a `(K, ε)`-disperser. -/
theorem isExtractor_isDisperser [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    [DecidableEq Output] {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K) :
    IsDisperser ext K ε := by
  classical
  intro A hA
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  let outDist := (PMF.uniformOfFinset A hAne).bind fun x =>
    (PMF.uniformOfFintype Seed).map fun s => ext x s
  have hdist : dist outDist (PMF.uniformOfFintype Output) ≤ ε :=
    extractor_uniformFinset_dist_le hext hK hk hA hAne
  let S : Finset Output := A.biUnion fun x => Finset.univ.image (ext x)
  have hzero : ∀ y ∉ S, (outDist y).toReal = 0 := fun y hy => by
    have h0 : outDist y = 0 := by
      simp only [outDist, PMF.bind_apply, tsum_eq_zero_iff]
      intro x
      by_cases hx : x ∈ A
      · have hmap : ((PMF.uniformOfFintype Seed).map (ext x)) y = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro s
          have hne : y ≠ ext x s := fun heq =>
            hy (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr
              ⟨s, Finset.mem_univ s, heq.symm⟩⟩)
          simp only [hne, ↓reduceIte]
        simp only [hmap, mul_zero]
      · simp only [PMF.uniformOfFinset_apply, hx, ↓reduceIte, zero_mul]
    simp only [h0, ENNReal.toReal_zero]
  have hsum_out : ∑ y ∈ S, (outDist y).toReal = 1 := by
    rw [← sum_toReal outDist]
    exact Finset.sum_subset (Finset.subset_univ S) fun y _ hy => hzero y hy
  have hlb := (le_abs_self _).trans ((abs_sum_sub_le_dist_finset outDist
    (PMF.uniformOfFintype Output) S).trans hdist)
  simp only [Finset.sum_sub_distrib, hsum_out, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.sum_const, nsmul_eq_mul] at hlb
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  exact (le_div_iff₀ hMpos).mp (by rw [div_eq_mul_inv]; linarith)

open Classical in
private theorem disperser_avoid_card_lt [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) (T : Finset Output)
    (hT : T.card = ⌊ε * Fintype.card Output⌋₊ + 1) :
    (Finset.univ.filter fun x : Input =>
      Disjoint (Finset.univ.image (disp x)) T).card < K := by
  by_contra hge
  push Not at hge
  set A := Finset.univ.filter fun x : Input => Disjoint (Finset.univ.image (disp x)) T
  have hU := hdisp A hge
  set U := A.biUnion fun x => Finset.univ.image (disp x)
  have hdisj : Disjoint U T := by
    rw [Finset.disjoint_biUnion_left]
    exact fun x hx => (Finset.mem_filter.mp hx).2
  have hcard_le : U.card + T.card ≤ Fintype.card Output := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hlt_t : ε * Fintype.card Output < (T.card : ℝ) := by
    rw [hT]; push_cast; exact Nat.lt_floor_add_one (ε * Fintype.card Output)
  have hcard_leR : (U.card : ℝ) + T.card ≤ Fintype.card Output := by
    simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr hcard_le
  dsimp only [U] at hcard_leR
  rw [sub_mul, one_mul] at hU
  linarith

/-- **Exact binomial disperser bound** [RadhakrishnanTaShma2000, §2.1, eq. (2.2), p. 6]:
any `(K, ε)`-disperser satisfies `N * C(M - D, t) ≤ (K - 1) * C(M, t)` where
`t = ⌊ε * M⌋₊ + 1`. -/
theorem disperser_choose_bound [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) :
    Fintype.card Input *
        Nat.choose (Fintype.card Output - Fintype.card Seed) (⌊ε * Fintype.card Output⌋₊ + 1) ≤
      (K - 1) * Nat.choose (Fintype.card Output) (⌊ε * Fintype.card Output⌋₊ + 1) := by
  classical
  set t := ⌊ε * Fintype.card Output⌋₊ + 1
  set M := Fintype.card Output
  set D := Fintype.card Seed
  set P := (Finset.univ : Finset Output).powersetCard t
  have hsum_le :
      ∑ T ∈ P, (Finset.univ.filter fun x : Input =>
          Disjoint (Finset.univ.image (disp x)) T).card ≤ (K - 1) * Nat.choose M t := by
    calc ∑ T ∈ P, (Finset.univ.filter fun x : Input =>
            Disjoint (Finset.univ.image (disp x)) T).card
        ≤ ∑ _T ∈ P, (K - 1) := Finset.sum_le_sum fun T hT => by
          have := disperser_avoid_card_lt hdisp T (Finset.mem_powersetCard.mp hT).2
          omega
      _ = (K - 1) * Nat.choose M t := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, mul_comm]
  have hdouble :
      ∑ T ∈ P, (Finset.univ.filter fun x : Input =>
          Disjoint (Finset.univ.image (disp x)) T).card =
      ∑ x : Input, (P.filter fun T => Disjoint (Finset.univ.image (disp x)) T).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hrow_ge (x : Input) :
      Nat.choose (M - D) t ≤ (P.filter fun T => Disjoint (Finset.univ.image (disp x)) T).card := by
    set Nx := Finset.univ.image (disp x)
    have hNx_le : Nx.card ≤ D :=
      Finset.card_image_le.trans (by simp only [Finset.card_univ, le_refl, D])
    have hfilt : (P.filter fun T => Disjoint Nx T) = Nxᶜ.powersetCard t := by
      ext T
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.subset_compl_iff_disjoint_left, and_comm]
    rw [hfilt, Finset.card_powersetCard, Finset.card_compl]
    exact Nat.choose_le_choose t (Nat.sub_le_sub_left hNx_le M)
  have hlb : Fintype.card Input * Nat.choose (M - D) t ≤
      ∑ x : Input, (P.filter fun T => Disjoint (Finset.univ.image (disp x)) T).card := by
    calc Fintype.card Input * Nat.choose (M - D) t
        = ∑ _x : Input, Nat.choose (M - D) t := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun x _ => hrow_ge x
  omega

private lemma disperser_ratio_lt [Fintype Input] [Nonempty Input] [Fintype Seed]
    [Fintype Output] [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε)
    (htD : ⌊ε * Fintype.card Output⌋₊ + 1 ≤ Fintype.card Output - Fintype.card Seed) :
    2 ≤ K ∧ (Fintype.card Input : ℝ) / K <
      (Nat.choose (Fintype.card Output) (⌊ε * Fintype.card Output⌋₊ + 1) : ℝ) /
        (Nat.choose (Fintype.card Output - Fintype.card Seed)
          (⌊ε * Fintype.card Output⌋₊ + 1) : ℝ) := by
  set t := ⌊ε * Fintype.card Output⌋₊ + 1
  set M := Fintype.card Output
  set D := Fintype.card Seed
  set N := Fintype.card Input
  have hch := disperser_choose_bound hdisp
  have hNpos_nat : 1 ≤ N := Fintype.card_pos
  have hden_pos_nat : 1 ≤ Nat.choose (M - D) t := Nat.choose_pos htD
  have hMch_pos_nat : 1 ≤ Nat.choose M t := Nat.choose_pos (by omega : t ≤ M)
  have hK_ge2 : 2 ≤ K := by
    by_contra hlt
    have hK0 : K - 1 = 0 := by omega
    rw [hK0, zero_mul] at hch
    nlinarith
  have hch_strict : N * Nat.choose (M - D) t < K * Nat.choose M t := by
    have hlt : (K - 1) * Nat.choose M t < K * Nat.choose M t := by
      rw [Nat.sub_mul, one_mul]
      exact Nat.sub_lt (by nlinarith) hMch_pos_nat
    exact lt_of_le_of_lt hch hlt
  have hKpos : (0 : ℝ) < K := by cast_linarith
  have hden_pos : (0 : ℝ) < Nat.choose (M - D) t := by exact_mod_cast hden_pos_nat
  refine ⟨hK_ge2, ?_⟩
  rw [div_lt_div_iff₀ hKpos hden_pos]
  exact_mod_cast (by simpa only [mul_comm] using hch_strict :
    N * Nat.choose (M - D) t < Nat.choose M t * K)

/-- Non-asymptotic logarithmic seed lower bound for dispersers (`t`-form) for the
`ε < ⌊M / 2⌋ / M` guard of [RadhakrishnanTaShma2000, Theorem 1.5(a), p. 4; App. A, pp. 15–16].
Note that `htM : 2 * (⌊ε * M⌋₊ + 1) ≤ M` requires `ε < ⌊M / 2⌋ / M` (strictly stronger than
`ε < 1 / 2` for odd `M`; `disperser_seed_lower_bound` covers the full `1 / M ≤ ε < 1 / 2`
branch). -/
theorem disperser_seed_lower_bound_t [Fintype Input] [Nonempty Input] [Fintype Seed]
    [Fintype Output] [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (htM : 2 * (⌊ε * Fintype.card Output⌋₊ + 1) ≤ Fintype.card Output) :
    Real.log ((Fintype.card Input : ℝ) / K) <
      16 * (Fintype.card Seed : ℝ) * (⌊ε * Fintype.card Output⌋₊ + 1 : ℕ) /
        Fintype.card Output := by
  obtain ⟨hK_ge2, hratio_lt⟩ := disperser_ratio_lt hdisp (by omega)
  have hNpos : (0 : ℝ) < Fintype.card Input := by cast_linarith [Fintype.card_pos (α := Input)]
  have hKpos : (0 : ℝ) < K := by cast_linarith
  have hexp := choose_div_choose_le_exp hDM htM
  have hlog := Real.log_lt_log (div_pos hNpos hKpos) (hratio_lt.trans_le hexp)
  rwa [Real.log_exp] at hlog

/-- Explicit non-asymptotic disperser seed lower bound `D ≥ log (N / K) / (32 * ε)` for the full
`1 / M ≤ ε < 1 / 2` branch of [RadhakrishnanTaShma2000, Theorem 1.5(a), p. 4; App. A, pp. 15–16],
assuming `1 ≤ ε * M`, `2 * D ≤ M`, and `ε < 1 / 2` (for the complementary `1 / 2 ≤ ε < 1` regime
under `D ≤ (1 - ε) * M / 2`, see `disperser_seed_lower_bound_high_error`). -/
theorem disperser_seed_lower_bound [Fintype Input] [Nonempty Input] [Fintype Seed]
    [Fintype Output] [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) (hεM : 1 ≤ ε * Fintype.card Output)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) (hε1 : ε < 1 / 2) :
    Real.log ((Fintype.card Input : ℝ) / K) / (32 * ε) ≤ Fintype.card Seed := by
  set M := Fintype.card Output
  set D := Fintype.card Seed
  set t := ⌊ε * M⌋₊ + 1
  have hMpos_nat : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    have hMR : (Fintype.card Output : ℝ) = 0 := by exact_mod_cast hM0
    rw [hMR, mul_zero] at hεM
    linarith
  have hMpos : (0 : ℝ) < M := by cast_linarith
  have hε0 : 0 < ε := by
    by_contra hle
    have : ε * M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hMpos.le
    linarith
  have ht0_lt : 2 * (t - 1) < M := by
    have hltR : (2 : ℝ) * (⌊ε * M⌋₊ : ℝ) < M := by
      nlinarith [Nat.floor_le (show (0 : ℝ) ≤ ε * M by positivity)]
    have hltN : 2 * ⌊ε * M⌋₊ < M := by exact_mod_cast hltR
    simpa [t] using hltN
  by_cases htM : 2 * t ≤ M
  · have hlt := disperser_seed_lower_bound_t hdisp hDM htM
    have ht_le : ((⌊ε * M⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * ε * M := by
      cast_linarith [Nat.floor_le (show (0 : ℝ) ≤ ε * M by positivity)]
    have hupper : 16 * (D : ℝ) * (⌊ε * M⌋₊ + 1 : ℕ) / M ≤ 32 * ε * D := by
      rw [div_le_iff₀ hMpos]
      have hDnn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      nlinarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 32 * ε)).mpr (by linarith)
  · obtain ⟨hK_ge2, hratio_lt⟩ := disperser_ratio_lt hdisp (by omega : t ≤ M - D)
    have hNpos : (0 : ℝ) < Fintype.card Input := by cast_linarith [Fintype.card_pos (α := Input)]
    have hKpos : (0 : ℝ) < K := by cast_linarith
    have hexp9 := choose_div_choose_odd_le_exp hDM (not_le.mp htM) ht0_lt
    have ht1_nat : 1 ≤ t - 1 :=
      show 1 ≤ ⌊ε * M⌋₊ from Nat.le_floor (by simpa only [Nat.cast_one] using hεM)
    have hM_le_3d : (M : ℝ) ≤ 3 * ((t - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M ≤ 3 * (t - 1))
    have hfl_ge : ((t - 1 : ℕ) : ℝ) ≤ ε * M := by
      simpa [t] using Nat.floor_le (by positivity : (0 : ℝ) ≤ ε * M)
    have hε3 : 1 / 3 ≤ ε := by nlinarith
    have hexp : (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ) ≤ Real.exp (32 * ε * D) :=
      hexp9.trans (Real.exp_le_exp.mpr
        (by have hDnn : (0 : ℝ) ≤ D := Nat.cast_nonneg D; nlinarith))
    have hlog := Real.log_lt_log (div_pos hNpos hKpos) (hratio_lt.trans_le hexp)
    rw [Real.log_exp] at hlog
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 32 * ε)).mpr (by linarith)

private lemma disperser_one_sub_mul_le [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) (hKN : K ≤ Fintype.card Input) :
    (1 - ε) * Fintype.card Output ≤ (K : ℝ) * Fintype.card Seed := by
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq
    (by simpa only [Finset.card_univ] using hKN : K ≤ (Finset.univ : Finset Input).card)
  have hlb := hdisp A hAcard.ge
  have hub_nat : (A.biUnion fun x => Finset.univ.image (disp x)).card ≤ K * Fintype.card Seed := by
    calc (A.biUnion fun x => Finset.univ.image (disp x)).card
        ≤ ∑ x ∈ A, (Finset.univ.image (disp x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ A, Fintype.card Seed :=
          Finset.sum_le_sum fun x _ => Finset.card_image_le.trans
            (by simp only [Finset.card_univ, le_refl])
      _ = K * Fintype.card Seed := by rw [Finset.sum_const, hAcard, smul_eq_mul]
  exact hlb.trans (by exact_mod_cast hub_nat)

/-- Non-asymptotic disperser seed lower bound `log (N / K) / log (2 / (1 - ε)) < D` for the
`0 ≤ ε < 1` regime under `D ≤ (1 - ε) * M / 2`, covering the `1 / 2 ≤ ε < 1` high-error branch of
[RadhakrishnanTaShma2000, Theorem 1.5(a), p. 4; App. A, pp. 15–16] (where
`log (2 / (1 - ε)) ≤ 2 * log (1 / (1 - ε))`). -/
theorem disperser_seed_lower_bound_high_error [Fintype Input] [Nonempty Input] [Fintype Seed]
    [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hDM : (Fintype.card Seed : ℝ) ≤ (1 - ε) * Fintype.card Output / 2) :
    Real.log ((Fintype.card Input : ℝ) / K) / Real.log (2 / (1 - ε)) < Fintype.card Seed := by
  set M := Fintype.card Output
  set D := Fintype.card Seed
  set N := Fintype.card Input
  have hMpos : (0 : ℝ) < M := by cast_linarith [Fintype.card_pos (α := Output)]
  have hNpos : (0 : ℝ) < N := by cast_linarith [Fintype.card_pos (α := Input)]
  have h1sub : 0 < 1 - ε := by linarith
  have hden_pos : 0 < Real.log (2 / (1 - ε)) :=
    Real.log_pos ((one_lt_div h1sub).mpr (by linarith))
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · have hNK : N < K := by
      by_contra hle
      have h := disperser_one_sub_mul_le hdisp (not_lt.mp hle)
      rw [show Fintype.card Seed = 0 from hD0, Nat.cast_zero, mul_zero] at h
      nlinarith [mul_pos h1sub hMpos]
    have hlog_neg : Real.log ((N : ℝ) / K) < 0 :=
      Real.log_neg (div_pos hNpos (by cast_linarith))
        ((div_lt_one (by cast_linarith)).mpr (by exact_mod_cast hNK))
    rw [hD0, Nat.cast_zero]
    exact div_neg_of_neg_of_pos hlog_neg hden_pos
  · set t := ⌊ε * M⌋₊ + 1
    have hfl_le : (⌊ε * M⌋₊ : ℝ) ≤ ε * M := Nat.floor_le (mul_nonneg hε0 hMpos.le)
    have hDtM : D + t ≤ M := by
      have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hDpos
      have ht_eq : (t : ℝ) = (⌊ε * M⌋₊ : ℝ) + 1 := by
        push_cast [t]
        rfl
      exact_mod_cast (by linarith : (D : ℝ) + t ≤ M)
    obtain ⟨hK_ge2, hratio_lt⟩ := disperser_ratio_lt hdisp (by omega : t ≤ M - D)
    have hKpos : (0 : ℝ) < K := by cast_linarith
    have hpow := choose_div_choose_le_pow_of_sub hDtM
    have hsub_ge : (1 - ε) * M / 2 ≤ ((M - t + 1 - D : ℕ) : ℝ) := by
      have hcast : ((M - t + 1 - D : ℕ) : ℝ) = (M : ℝ) - (⌊ε * M⌋₊ : ℝ) - D := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
        push_cast [t]
        ring
      linarith
    have hbase : (M : ℝ) / ((M - t + 1 - D : ℕ) : ℝ) ≤ 2 / (1 - ε) := by
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < M - t + 1 - D)) h1sub]
      linarith
    have hlt_pow : (N : ℝ) / K < (2 / (1 - ε)) ^ D :=
      (hratio_lt.trans_le hpow).trans_le
        (pow_le_pow_left₀ (by positivity) hbase D)
    have hlog := Real.log_lt_log (div_pos hNpos hKpos) hlt_pow
    rw [Real.log_pow] at hlog
    exact (div_lt_iff₀ hden_pos).mpr hlog

private lemma disperser_dual_choose_bound [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) (hMpos : 1 ≤ Fintype.card Output) :
    Fintype.card Output *
        Nat.choose (Fintype.card Input - 2 * Fintype.card Input * Fintype.card Seed /
          Fintype.card Output) K ≤
      2 * ⌊ε * Fintype.card Output⌋₊ * Nat.choose (Fintype.card Input) K := by
  classical
  set N := Fintype.card Input
  set D := Fintype.card Seed
  set M := Fintype.card Output
  set D' := 2 * N * D / M
  let nbr : Output → Finset Input := fun y =>
    Finset.univ.filter fun x : Input => y ∈ Finset.univ.image (disp x)
  have hedge : ∑ y : Output, (nbr y).card ≤ N * D := by
    simp only [nbr, Finset.card_filter]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ D fun x _ => ?_).trans_eq (by simp [N])
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.card_image_le.trans (by simp only [Finset.card_univ, le_refl, D])
  set H := Finset.univ.filter fun y : Output => (nbr y).card ≤ D'
  have hcomp : Hᶜ.card * (D' + 1) ≤ N * D := by
    have h := Finset.card_nsmul_le_sum Hᶜ (fun y => (nbr y).card) (D' + 1)
      fun y hy => not_le.mp (by simpa [H] using hy)
    rw [smul_eq_mul] at h
    exact h.trans ((Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hedge)
  have hlt : 2 * N * D < M * (D' + 1) := Nat.lt_mul_div_succ _ (by omega)
  have hH_ge : M ≤ 2 * H.card := by nlinarith [Finset.card_add_card_compl H]
  set P := (Finset.univ : Finset Input).powersetCard K
  have hupper : ∑ T ∈ P, (H.filter fun y => Disjoint (nbr y) T).card ≤
      ⌊ε * M⌋₊ * Nat.choose N K := by
    refine (Finset.sum_le_card_nsmul _ _ ⌊ε * M⌋₊ fun T hT => ?_).trans_eq
      (by simp [P, N, mul_comm])
    refine ((Finset.card_le_card (fun y hy => by
      rw [Finset.mem_compl, Finset.mem_biUnion]
      rintro ⟨x, hxT, hxy⟩
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hy).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩) hxT :
      _ ⊆ (T.biUnion fun x => Finset.univ.image (disp x))ᶜ)).trans_eq
      (Finset.card_compl _)).trans (Nat.le_floor ?_)
    rw [Nat.cast_sub (Finset.card_le_univ _)]
    linarith [hdisp T (Finset.mem_powersetCard.mp hT).2.ge]
  have hlower : H.card * Nat.choose (N - D') K ≤
      ∑ T ∈ P, (H.filter fun y => Disjoint (nbr y) T).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun y hy => ?_
    rw [← Finset.card_filter, show (P.filter fun T => Disjoint (nbr y) T) =
        (nbr y)ᶜ.powersetCard K by
      ext T
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.subset_compl_iff_disjoint_left, and_comm],
      Finset.card_powersetCard, Finset.card_compl]
    exact Nat.choose_le_choose K (Nat.sub_le_sub_left (Finset.mem_filter.mp hy).2 N)
  nlinarith

/-- Non-asymptotic disperser entropy-loss lower bound `log (1 / ε) / 64 ≤ D * K / M` for any
`(K, ε)`-disperser with `2 * K ≤ N` and `4 * D ≤ M` ([RadhakrishnanTaShma2000, Theorem 1.5(b),
p. 4; §2.1, p. 6]; `0 < ε` is derived). -/
theorem disperser_entropy_loss_lower_bound [Fintype Input] [Fintype Seed] [Fintype Output]
    [Nonempty Output] [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) (hKN : 2 * K ≤ Fintype.card Input)
    (hDM : 4 * Fintype.card Seed ≤ Fintype.card Output) :
    Real.log (1 / ε) / 64 ≤ (Fintype.card Seed : ℝ) * K / Fintype.card Output := by
  set N := Fintype.card Input
  set D := Fintype.card Seed
  set M := Fintype.card Output
  have hMpos_nat : 1 ≤ M := Fintype.card_pos
  have hMpos : (0 : ℝ) < M := by cast_linarith
  by_cases hε4 : 1 / 4 < ε
  · rcases le_or_gt 1 ε with hε1 | hε1
    · have := Real.log_nonpos (by positivity) ((div_le_one (by linarith)).mpr hε1)
      linarith [show (0 : ℝ) ≤ D * K / M by positivity]
    have h1sub_le : 1 - ε ≤ (D : ℝ) * K / M :=
      (le_div_iff₀ hMpos).mpr (by linarith [disperser_one_sub_mul_le hdisp (by omega)])
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / ε by positivity)
    have h2 : 1 / ε - 1 ≤ 4 * (1 - ε) := by
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hKpos_nat : 1 ≤ K := by
    by_contra h0
    have h := hdisp ∅ (by omega)
    simp only [Finset.biUnion_empty, Finset.card_empty, Nat.cast_zero] at h
    nlinarith
  set D' := 2 * N * D / M
  have hMD' : M * D' ≤ 2 * N * D := Nat.mul_div_le (2 * N * D) M
  have h2D' : 2 * D' ≤ N := Nat.le_of_mul_le_mul_left (by nlinarith) hMpos_nat
  have hdual : (M : ℝ) * Nat.choose (N - D') K ≤ 2 * ⌊ε * M⌋₊ * Nat.choose N K := by
    exact_mod_cast disperser_dual_choose_bound hdisp hMpos_nat
  have hden_pos : (0 : ℝ) < Nat.choose (N - D') K := by exact_mod_cast Nat.choose_pos (by omega)
  have hε0 : 0 < ε := by
    by_contra h
    rw [Nat.floor_eq_zero.mpr (by nlinarith)] at hdual
    simp only [Nat.cast_zero, mul_zero, zero_mul] at hdual
    nlinarith [mul_pos hMpos hden_pos]
  have hfl_le : (⌊ε * M⌋₊ : ℝ) ≤ ε * M := Nat.floor_le (by positivity)
  have hratio : 1 / ε ≤ Real.exp (32 * ((D : ℝ) * K / M)) ^ 2 := by
    refine (show 1 / ε ≤ (1 / (2 * ε)) ^ 2 by
      rw [div_pow, one_pow, div_le_div_iff₀ hε0 (by positivity)]
      nlinarith).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    refine (show 1 / (2 * ε) ≤ (Nat.choose N K : ℝ) / Nat.choose (N - D') K by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose N K)]).trans
      ((choose_div_choose_le_exp h2D' hKN).trans (Real.exp_le_exp.mpr ?_))
    rw [show 32 * ((D : ℝ) * K / M) = 32 * (D : ℝ) * K / M by ring,
      div_le_div_iff₀ (by cast_linarith) hMpos]
    cast_nlinarith [hMD']
  have hlog := Real.log_le_log (by positivity) hratio
  rw [Real.log_pow, Real.log_exp, Nat.cast_ofNat] at hlog
  linarith

end Dispersers

section SeedLowerBounds

variable {Input Seed Output : Type*}

private noncomputable def tiltedRadCoin [Fintype Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 16) :
    Output → unitInterval := fun y =>
  ⟨if y ∈ Finset.univ.image (ext x) then 1 / 2 - 6 * ε else 1 / 2, by
    split_ifs <;> constructor <;> linarith⟩

private lemma extractor_radTest_sum_le [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    {A : Finset Input} (hA : K ≤ A.card) (r : Output → Bool) :
    |∑ x ∈ A, radTest ext x r| ≤ 2 * ε * A.card := by
  classical
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  set qA := (PMF.uniformOfFinset A hAne).bind fun x =>
    (PMF.uniformOfFintype Seed).map fun s => ext x s
  have hdist : dist qA (PMF.uniformOfFintype Output) ≤ ε :=
    extractor_uniformFinset_dist_le hext hK hk hA hAne
  have hsum_eq : ∑ x ∈ A, radTest ext x r = (A.card : ℝ) *
      ((∑ y : Output, (qA y).toReal * signVal (r y)) -
        ∑ y : Output, ((PMF.uniformOfFintype Output) y).toReal * signVal (r y)) := by
    have hA0 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hAne.card_pos.ne'
    simp_rw [radTest, extBias, sub_mul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [extDist_apply_toReal, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul]
    field_simp [hA0]
  have habs := (abs_sum_mul_sub_le qA (PMF.uniformOfFintype Output) (fun y => signVal (r y))
    (bound := 1) fun y => by cases r y <;> simp).trans (by linarith :
      2 * (1 : ℝ) * dist qA (PMF.uniformOfFintype Output) ≤ 2 * ε)
  rw [hsum_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc (A.card : ℝ) * |(∑ y, (qA y).toReal * signVal (r y)) -
          ∑ y, ((PMF.uniformOfFintype Output) y).toReal * signVal (r y)|
      ≤ (A.card : ℝ) * (2 * ε) := mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg _)
    _ = 2 * ε * A.card := by ring

private lemma extractor_one_le_mul_eps_sq [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 2 * K ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) :
    1 ≤ 144 * (Fintype.card Seed : ℝ) * ε ^ 2 := by
  classical
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  have hNpos : (0 : ℝ) < Fintype.card Input := by cast_linarith
  have hε_nn : 0 ≤ ε := extractor_eps_nonneg hext hK hk (by omega)
  have hkh (x : Input) : (Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹ ≤
      ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal *
        |radTest ext x r| := by
    have hkk := sum_sq_le_two_mul_expect_abs_sum_mul_signVal_sq (extBias ext x)
    rw [← sum_uniformOfFintype_toReal_mul] at hkk
    set L := ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal *
      |radTest ext x r|
    have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
    have h2 : (2 * (Fintype.card Seed : ℝ))⁻¹ ≤ ∑ y : Output, (extBias ext x y) ^ 2 := by
      simpa only [extBias, one_div] using inv_two_mul_le_sum_sq_sub_uniform (extProb ext x)
        (Finset.univ.image (ext x)) (sum_extProb ext x) (sum_extProb_image ext x)
        (Finset.card_image_le.trans (by simp only [Finset.card_univ, le_refl])) hDM
    have hsq : (4 * (Fintype.card Seed : ℝ))⁻¹ ≤ L ^ 2 := by
      have hkk' : ∑ y : Output, (extBias ext x y) ^ 2 ≤ 2 * L ^ 2 := hkk
      linarith [show (4 * (Fintype.card Seed : ℝ))⁻¹ = (2 * (Fintype.card Seed : ℝ))⁻¹ / 2 by
        field_simp [hDpos.ne']; norm_num]
    rw [← Real.sqrt_inv, ← Real.sqrt_sq hL]
    exact Real.sqrt_le_sqrt hsq
  have habs_rad (r : Output → Bool) :
      ∑ x : Input, |radTest ext x r| ≤ 6 * ε * Fintype.card Input := by
    simpa only [show (3 : ℝ) * (2 * ε) * Fintype.card Input = 6 * ε * Fintype.card Input by ring]
      using sum_abs_le_three_mul_of_subset_sum_le (u := fun x => radTest ext x r) hKN
        fun A hA => extractor_radTest_sum_le hext hK hk hA r
  have havg : (Fintype.card Input : ℝ) * (Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹ ≤
      6 * ε * Fintype.card Input := by
    calc (Fintype.card Input : ℝ) * (Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹
        = ∑ _x : Input, (Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ x : Input, ∑ r : Output → Bool,
            ((PMF.uniformOfFintype (Output → Bool)) r).toReal * |radTest ext x r| :=
          Finset.sum_le_sum fun x _ => hkh x
      _ = ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal *
            ∑ x : Input, |radTest ext x r| := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal *
            (6 * ε * Fintype.card Input) :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (habs_rad r) ENNReal.toReal_nonneg
      _ = 6 * ε * Fintype.card Input := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  have hinv_le : (Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹ ≤ 6 * ε := by nlinarith
  have hsq : (4 * (Fintype.card Seed : ℝ))⁻¹ ≤ (6 * ε) ^ 2 := by
    simpa only [inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * Fintype.card Seed)] using
      pow_le_pow_left₀ (by positivity) hinv_le 2
  linarith [(inv_le_iff_one_le_mul₀' (by positivity : (0 : ℝ) < 4 * Fintype.card Seed)).mp hsq]

private lemma radTest_tilted_mean_eq [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 16) :
    let q := tiltedRadCoin ext x hε0 hε1
    ∑ r : Output → Bool, ((PMF.pi fun y => PMF.coin (q y)) r).toReal * radTest ext x r =
      ∑ y : Output, extBias ext x y * (if y ∈ Finset.univ.image (ext x) then 12 * ε else 0) := by
  intro q
  have hmean_y (y : Output) : ∑ b : Bool, (PMF.coin (q y) b).toReal * signVal b =
      if y ∈ Finset.univ.image (ext x) then 12 * ε else 0 := by
    rw [Fintype.sum_bool]
    by_cases hy : y ∈ Finset.univ.image (ext x) <;> simp only [hy, ↓reduceIte,
      PMF.coin_apply_toReal, signVal_true, signVal_false, Bool.false_eq_true, q, tiltedRadCoin] <;>
      ring
  change ∑ r, ((PMF.pi fun y => PMF.coin (q y)) r).toReal *
    ∑ y, extBias ext x y * signVal (r y) = _
  rw [sum_pi_mul_sum (fun y => PMF.coin (q y)) (fun y b => extBias ext x y * signVal b)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hmean_y y, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring

private lemma radTest_tilted_mean_var [Fintype Seed] [Nonempty Seed] [Fintype Output]
    [Nonempty Output] [DecidableEq Output] (ext : Input → Seed → Output) (x : Input)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 16) :
    let q := tiltedRadCoin ext x hε0 hε1
    let Q := PMF.pi fun y => PMF.coin (q y)
    let μ := ∑ r : Output → Bool, (Q r).toReal * radTest ext x r
    6 * ε ≤ μ ∧ ∑ r : Output → Bool, (Q r).toReal * (radTest ext x r - μ) ^ 2 ≤
      ∑ y : Output, (extBias ext x y) ^ 2 := by
  intro q Q μ
  set Sx : Finset Output := Finset.univ.image (ext x)
  have hμ_sum : μ = ∑ y : Output, extBias ext x y * (if y ∈ Sx then 12 * ε else 0) :=
    radTest_tilted_mean_eq ext x hε0 hε1
  have hmean_ge : 6 * ε ≤ μ := by
    have hμ_eq : μ = 12 * ε * (1 - (Sx.card : ℝ) / Fintype.card Output) := by
      rw [hμ_sum]
      have hite (y : Output) : extBias ext x y * (if y ∈ Sx then 12 * ε else 0) =
          if y ∈ Sx then 12 * ε * extBias ext x y else 0 := by split_ifs <;> ring
      simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        show Finset.univ.filter (· ∈ Sx) = Sx by ext; simp, ← Finset.mul_sum]
      simp only [extBias, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [show ∑ y ∈ Sx, extProb ext x y = 1 from sum_extProb_image ext x]
    rw [hμ_eq]
    have hSx_le : (Sx.card : ℝ) ≤ Fintype.card Seed := by
      exact_mod_cast Finset.card_image_le.trans (by simp only [Finset.card_univ, le_refl])
    have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
    have hfrac : (Sx.card : ℝ) / Fintype.card Output ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hMpos (by norm_num)]; cast_linarith
    nlinarith
  refine ⟨hmean_ge, ?_⟩
  let f : Output → Bool → ℝ := fun y b =>
    extBias ext x y * (signVal b - (if y ∈ Sx then 12 * ε else 0))
  have hfm (y : Output) : ∑ b : Bool, (PMF.coin (q y) b).toReal * f y b = 0 := by
    rw [Fintype.sum_bool]
    by_cases hy : y ∈ Finset.univ.image (ext x) <;>
      simp only [f, Sx, hy, ↓reduceIte, PMF.coin_apply_toReal, signVal_true, signVal_false,
        Bool.false_eq_true, q, tiltedRadCoin] <;> ring
  have hdiff (r : Output → Bool) : radTest ext x r - μ = ∑ y, f y (r y) := by
    rw [hμ_sum, radTest, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by dsimp [f]; ring
  simp_rw [hdiff]
  rw [sum_pi_mul_sum_sq_of_mean_zero (fun y => PMF.coin (q y)) f hfm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Fintype.sum_bool]
  by_cases hy : y ∈ Finset.univ.image (ext x)
  · simp only [f, Sx, hy, ↓reduceIte, PMF.coin_apply_toReal, signVal_true, signVal_false, q,
      tiltedRadCoin, Bool.false_eq_true]
    have hfac :
        (1 / 2 - 6 * ε) * (extBias ext x y * (-1 - 12 * ε)) ^ 2 +
          (1 - (1 / 2 - 6 * ε)) * (extBias ext x y * (1 - 12 * ε)) ^ 2 =
        (extBias ext x y) ^ 2 * (1 - 144 * ε ^ 2) := by ring
    rw [hfac]; nlinarith [sq_nonneg (extBias ext x y), sq_nonneg ε]
  · simp only [f, Sx, hy, ↓reduceIte, PMF.coin_apply_toReal, signVal_true, signVal_false, q,
      tiltedRadCoin, Bool.false_eq_true]
    linarith [show (1 / 2 : ℝ) * (extBias ext x y * (-1 - 0)) ^ 2 +
        (1 - 1 / 2) * (extBias ext x y * (1 - 0)) ^ 2 = (extBias ext x y) ^ 2 by ring]

private lemma radTest_tilted_prob_ge_half [Fintype Seed] [Nonempty Seed] [Fintype Output]
    [Nonempty Output] [DecidableEq Output] (ext : Input → Seed → Output) (x : Input)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (hV : ∑ y : Output, (extBias ext x y) ^ 2 < 8 * ε ^ 2) :
    let q := tiltedRadCoin ext x hε0.le hε1
    (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r),
      ((PMF.pi fun y => PMF.coin (q y)) r).toReal := by
  intro q
  set Q := PMF.pi fun y => PMF.coin (q y)
  set μ := ∑ r : Output → Bool, (Q r).toReal * radTest ext x r
  obtain ⟨hmean_ge, hvar⟩ := radTest_tilted_mean_var ext x hDM hε0.le hε1
  have hcheb := sum_mul_ite_le_sum_mul_sq_div Q (radTest ext x) μ
    (by positivity : (0 : ℝ) < 4 * ε) (fun r => ¬ 2 * ε < radTest ext x r) fun r hr => by
      rw [not_lt] at hr; exact le_trans (by linarith) (neg_le_abs _)
  have hcompl_lt : ∑ r : Output → Bool, (Q r).toReal *
      (if ¬ 2 * ε < radTest ext x r then (1 : ℝ) else 0) < 1 / 2 := by
    have hlt : (∑ r : Output → Bool, (Q r).toReal * (radTest ext x r - μ) ^ 2) / (4 * ε) ^ 2 <
        (8 * ε ^ 2) / (4 * ε) ^ 2 := div_lt_div_of_pos_right (hvar.trans_lt hV) (by positivity)
    exact hcheb.trans_lt (hlt.trans_eq (by field_simp [hε0.ne']; ring))
  have htot : ∑ r ∈ Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r),
        (Q r).toReal +
      ∑ r : Output → Bool, (Q r).toReal *
        (if ¬ 2 * ε < radTest ext x r then (1 : ℝ) else 0) = 1 := by
    simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_filter_add_sum_filter_not, sum_toReal]
  linarith

private lemma radTest_tail_small_var [Fintype Seed] [Nonempty Seed] [Fintype Output]
    [Nonempty Output] [DecidableEq Output] (ext : Input → Seed → Output) (x : Input)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (hV : ∑ y : Output, (extBias ext x y) ^ 2 < 8 * ε ^ 2) :
    (1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) ≤
      ∑ r ∈ Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r),
        ((PMF.uniformOfFintype (Output → Bool)) r).toReal := by
  let q := tiltedRadCoin ext x hε0.le hε1
  set Q := PMF.pi fun y => PMF.coin (q y)
  set P := PMF.uniformOfFintype (Output → Bool)
  set E := Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r)
  have hQE : (1 / 2 : ℝ) ≤ ∑ r ∈ E, (Q r).toReal :=
    radTest_tilted_prob_ge_half ext x hDM hε0 hε1 hV
  have hsupp : Q.support ⊆ P.support := fun r _ => PMF.mem_support_uniformOfFintype r
  have hkl : ∑ r, (Q r).toReal * Real.log ((Q r).toReal / (P r).toReal) ≤
      144 * (Fintype.card Seed : ℝ) * ε ^ 2 := by
    have h1 := kl_pi_coin_uniform (Finset.univ.image (ext x)) (δ := 6 * ε)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hSx_le : ((Finset.univ.image (ext x)).card : ℝ) ≤ Fintype.card Seed := by
      exact_mod_cast Finset.card_image_le.trans (by simp only [Finset.card_univ, le_refl])
    calc ∑ r, (Q r).toReal * Real.log ((Q r).toReal / (P r).toReal)
        ≤ 4 * (Finset.univ.image (ext x)).card * (6 * ε) ^ 2 := h1
      _ ≤ 4 * (Fintype.card Seed : ℝ) * (6 * ε) ^ 2 := by gcongr
      _ = 144 * (Fintype.card Seed : ℝ) * ε ^ 2 := by ring
  have hcm := kl_change_of_measure_lower Q P hsupp E (c := 1 / 2) (by norm_num) hQE
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hcm_eq : Real.exp (-((∑ r, (Q r).toReal * Real.log ((Q r).toReal / (P r).toReal)) +
      Real.log 2) / (1 / 2)) =
      (1 / 4 : ℝ) * Real.exp (-2 * ∑ r, (Q r).toReal * Real.log ((Q r).toReal / (P r).toReal)) := by
    rw [show -((∑ r, (Q r).toReal * Real.log ((Q r).toReal / (P r).toReal)) + Real.log 2) /
        (1 / 2) = -Real.log 4 +
          (-2 * ∑ r, (Q r).toReal * Real.log ((Q r).toReal / (P r).toReal)) by linarith,
      Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [hcm_eq] at hcm
  have hexp_mono : Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) ≤
      Real.exp (-2 * ∑ r, (Q r).toReal * Real.log ((Q r).toReal / (P r).toReal)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact (show (1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) ≤
      (1 / 4 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) by
    have := (Real.exp_pos (-288 * (Fintype.card Seed : ℝ) * ε ^ 2)).le; linarith).trans
    ((mul_le_mul_of_nonneg_left hexp_mono (by norm_num)).trans hcm)

private lemma extractor_double_count_lt [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    (Fintype.card Input : ℝ) *
        ((1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2)) < K := by
  classical
  have htail (x : Input) :
      (1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) ≤
        ∑ r ∈ Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r),
          ((PMF.uniformOfFintype (Output → Bool)) r).toReal := by
    have hdens_eq (S : Finset (Output → Bool)) : (S.dens : ℝ) =
        ∑ r ∈ S, ((PMF.uniformOfFintype (Output → Bool)) r).toReal := by
      rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
      simp only [Finset.sum_const, nsmul_eq_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, div_eq_mul_inv]
    by_cases hV : 8 * ε ^ 2 ≤ ∑ y : Output, (extBias ext x y) ^ 2
    · have hexp_le : Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : (0 : ℝ) ≤ 288 * Fintype.card Seed * ε ^ 2 := by positivity
        linarith
      exact (show (1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) ≤ 1 / 24 by
          linarith).trans
        ((rademacher_one_sided_tail_ge (extBias ext x) hε0 hV).trans_eq (hdens_eq _))
    · exact radTest_tail_small_var ext x hDM hε0 hε1 (not_le.mp hV)
  have hbad_lt (r : Output → Bool) :
      ((Finset.univ.filter fun x : Input => 2 * ε < radTest ext x r).card : ℝ) < K := by
    set A := Finset.univ.filter fun x : Input => 2 * ε < radTest ext x r
    by_contra hge; push Not at hge
    have hA_nat : K ≤ A.card := by exact_mod_cast hge
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hup := extractor_radTest_sum_le hext hK hk hA_nat r
    have hlo : 2 * ε * A.card < ∑ x ∈ A, radTest ext x r := by
      calc 2 * ε * A.card = ∑ _x ∈ A, (2 * ε) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ < _ := Finset.sum_lt_sum_of_nonempty hAne fun x hx => (Finset.mem_filter.mp hx).2
    linarith [(abs_le.mp hup).2]
  calc (Fintype.card Input : ℝ) *
          ((1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2))
      = ∑ _x : Input, (1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ x : Input, ∑ r ∈ Finset.univ.filter
          (fun r : Output → Bool => 2 * ε < radTest ext x r),
          ((PMF.uniformOfFintype (Output → Bool)) r).toReal :=
        Finset.sum_le_sum fun x _ => htail x
    _ = ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal *
          ((Finset.univ.filter fun x : Input => 2 * ε < radTest ext x r).card : ℝ) := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by
          split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero]
    _ < ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal * K :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ =>
          mul_lt_mul_of_pos_left (hbad_lt r) (by simp [PMF.uniformOfFintype_apply])
    _ = K := by rw [← Finset.sum_mul, sum_toReal, one_mul]

private lemma extractor_seed_lower_bound_small_eps [Fintype Input] [Nonempty Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (h1 : 1 ≤ 144 * (Fintype.card Seed : ℝ) * ε ^ 2) :
    Real.log ((Fintype.card Input : ℝ) / K) / (864 * ε ^ 2) ≤ Fintype.card Seed := by
  classical
  have hdouble := extractor_double_count_lt hext hK hk hDM hε0 hε1
  have hKpos : (0 : ℝ) < K := by cast_linarith
  have hNpos : (0 : ℝ) < Fintype.card Input := by cast_linarith [Fintype.card_pos (α := Input)]
  have hNK_lt : (Fintype.card Input : ℝ) / K <
      24 * Real.exp (288 * (Fintype.card Seed : ℝ) * ε ^ 2) := by
    rw [div_lt_iff₀ hKpos]
    have hexp : Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) =
        (Real.exp (288 * (Fintype.card Seed : ℝ) * ε ^ 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hmul := mul_lt_mul_of_pos_right hdouble
      (show 0 < 24 * Real.exp (288 * (Fintype.card Seed : ℝ) * ε ^ 2) by positivity)
    calc (Fintype.card Input : ℝ)
        = (Fintype.card Input : ℝ) * ((1 / 24 : ℝ) *
            Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2)) *
            (24 * Real.exp (288 * (Fintype.card Seed : ℝ) * ε ^ 2)) := by
          rw [hexp]; field_simp [(Real.exp_pos _).ne']
      _ < K * (24 * Real.exp (288 * (Fintype.card Seed : ℝ) * ε ^ 2)) := hmul
      _ = 24 * Real.exp (288 * (Fintype.card Seed : ℝ) * ε ^ 2) * K := mul_comm _ _
  have hlog_lt : Real.log ((Fintype.card Input : ℝ) / K) <
      Real.log 24 + 288 * (Fintype.card Seed : ℝ) * ε ^ 2 := by
    have h := Real.log_lt_log (div_pos hNpos hKpos) hNK_lt
    rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
  have hlog24 : Real.log 24 < 4 := by
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < 24) (by norm_num : (24 : ℝ) < 2 ^ 5)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 864 * ε ^ 2)).mpr (by linarith)

private lemma disperser_seed_lower_bound_large_eps [Fintype Input] [Nonempty Input] [Fintype Seed]
    [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (hε16 : 1 / 16 < ε) (hε1 : ε < 1 / 2) :
    Real.log ((Fintype.card Input : ℝ) / K) / (864 * ε ^ 2) ≤ Fintype.card Seed := by
  classical
  set M := Fintype.card Output
  set D := Fintype.card Seed
  have hdisp : IsDisperser ext K ε := isExtractor_isDisperser hext hK hk
  by_cases hεM : 1 ≤ ε * M
  · have hlog := (div_le_iff₀ (by positivity : (0 : ℝ) < 32 * ε)).mp
      (disperser_seed_lower_bound hdisp hεM hDM hε1)
    have hsq : 1 / 16 * ε ≤ ε ^ 2 := by nlinarith
    have hDnn : (0 : ℝ) ≤ Fintype.card Seed := Nat.cast_nonneg _
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 864 * ε ^ 2)).mpr (by nlinarith)
  · have hDpos : 1 ≤ D := Fintype.card_pos
    have hNpos : (0 : ℝ) < Fintype.card Input := by cast_linarith [Fintype.card_pos (α := Input)]
    have hKpos : (0 : ℝ) < K := by cast_linarith
    have ht1 : ⌊ε * M⌋₊ + 1 = 1 := by simp [Nat.floor_eq_zero.mpr (not_le.mp hεM)]
    have htD : ⌊ε * Fintype.card Output⌋₊ + 1 ≤ Fintype.card Output - Fintype.card Seed := by
      change ⌊ε * M⌋₊ + 1 ≤ M - D; omega
    obtain ⟨_, hratio_lt⟩ := disperser_ratio_lt hdisp htD
    rw [ht1, Nat.choose_one_right, Nat.choose_one_right] at hratio_lt
    have h2 : (M : ℝ) / ((M - D : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < M - D)), Nat.cast_sub (by omega)]
      cast_linarith
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp : (M : ℝ) / ((M - D : ℕ) : ℝ) ≤ Real.exp (864 * D * ε ^ 2) :=
      h2.trans (he2.trans (Real.exp_le_exp.mpr (by cast_nlinarith [hDpos])))
    have hlog := Real.log_lt_log (div_pos hNpos hKpos) (hratio_lt.trans_le hexp)
    rw [Real.log_exp] at hlog
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 864 * ε ^ 2)).mpr (by linarith)

/-- Explicit non-asymptotic seed lower bound `D ≥ log (N / K) / (864 * ε²)` for any
`(k, ε)`-extractor with `1 ≤ K`, `k ≤ log₂ K`, `2 * K ≤ N`, `2 * D ≤ M`, and `ε < 1 / 2`
([RadhakrishnanTaShma2000, Theorem 1.9(a), p. 5; §2.2.2, p. 8]; `ε > 0` is derived, and `ε = 1 / 2`
fails under non-strict `IsExtractor`). -/
theorem extractor_seed_lower_bound [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 2 * K ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (hε1 : ε < 1 / 2) :
    Real.log ((Fintype.card Input : ℝ) / K) / (864 * ε ^ 2) ≤ Fintype.card Seed := by
  have : Nonempty Input := Fintype.card_pos_iff.mp (by omega)
  have hε_nn := extractor_eps_nonneg hext hK hk (by omega)
  have h1 := extractor_one_le_mul_eps_sq hext hK hk hKN hDM
  have hε0 : 0 < ε := lt_of_le_of_ne hε_nn fun h0 => by rw [← h0] at h1; norm_num at h1
  by_cases hε16 : ε ≤ 1 / 16
  · exact extractor_seed_lower_bound_small_eps hext hK hk hDM hε0 hε16 h1
  · exact disperser_seed_lower_bound_large_eps hext hK hk hDM (not_le.mp hε16) hε1

/-- **Strong-extractor seed lower bound corollary**: applying `extractor_seed_lower_bound` to the
revealed-seed weak extractor `s ↦ (s, ext x s)` (`2 ≤ |Output|`, `1 ≤ K`, `k ≤ log₂ K`,
`2 * K ≤ N`, `ε < 1 / 2`) gives `D ≥ log (N / K) / (864 * ε²)`. -/
theorem strongExtractor_seed_lower_bound [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsStrongExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 2 * K ≤ Fintype.card Input) (hM : 2 ≤ Fintype.card Output) (hε1 : ε < 1 / 2) :
    Real.log ((Fintype.card Input : ℝ) / K) / (864 * ε ^ 2) ≤ Fintype.card Seed :=
  extractor_seed_lower_bound (ext := fun x s => (s, ext x s)) hext hK hk hKN
    (two_mul_card_le_card_prod Seed Output hM) hε1

end SeedLowerBounds

section EntropyLossBounds

variable {Input Seed Output : Type*}

private lemma extractor_output_le_two_mul [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : K ≤ Fintype.card Input) (hε1 : ε ≤ 1 / 2) :
    (Fintype.card Output : ℝ) ≤ 2 * K * Fintype.card Seed := by
  classical
  have h := disperser_one_sub_mul_le (isExtractor_isDisperser hext hK hk) hKN
  have hMnn : (0 : ℝ) ≤ Fintype.card Output := Nat.cast_nonneg _
  nlinarith

private lemma extractor_one_le_mul_eps_of_small [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : K + 1 ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) :
    1 / 2 ≤ (2 * (K : ℝ) - 1) * ε := by
  classical
  have hKpos : (0 : ℝ) < K := by cast_linarith
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq
    (by simpa only [Finset.card_univ] using (by omega : K ≤ Fintype.card Input) :
      K ≤ (Finset.univ : Finset Input).card)
  obtain ⟨x₀, hx₀A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  set S₀ := Finset.univ.image (ext x₀)
  set g : Input → ℝ := fun x => radTest ext x fun y => decide (y ∉ S₀)
  have hg₀ : 1 ≤ g x₀ := by
    have hpt (y : Output) : extBias ext x₀ y * signVal (decide (y ∉ S₀)) = extProb ext x₀ y +
        (1 - 2 * if y ∈ S₀ then 1 else 0) / Fintype.card Output := by
      by_cases hy : y ∈ S₀
      · simp only [extBias, hy, not_true_eq_false, decide_false, signVal_false, ↓reduceIte]
        ring
      · have h0 : extDeg ext x₀ y = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun s _ h => hy (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s)))
        simp only [extBias, extProb, h0, hy, not_false_eq_true, decide_true, signVal_true,
          ↓reduceIte]
        ring
    have hS₀ : (S₀.card : ℝ) ≤ Fintype.card Seed := by
      exact_mod_cast Finset.card_image_le.trans (by simp only [Finset.card_univ, le_refl])
    have hg : g x₀ = 1 + (Fintype.card Output - 2 * S₀.card) / Fintype.card Output := by
      simp only [g, radTest, hpt, Finset.sum_add_distrib, sum_extProb, ← Finset.sum_div,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hg ▸ le_add_of_nonneg_right (div_nonneg (by cast_linarith) hMpos.le)
  have hsum (B : Finset Input) (hB : B.card = K) : |∑ x ∈ B, g x| ≤ 2 * ε * K := by
    have h := extractor_radTest_sum_le hext hK hk hB.ge fun y => decide (y ∉ S₀)
    rwa [hB] at h
  have hpair (x : Input) (hx : x ≠ x₀) : g x₀ - g x ≤ 4 * ε * K := by
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
      (show K - 1 ≤ ((Finset.univ.erase x₀).erase x).card by finset_card)
    have hx₀S : x₀ ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hSsub h)).2).1 rfl
    have hxS : x ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
    have h₁ := hsum _ ((Finset.card_insert_of_notMem hx₀S).trans (hScard ▸ Nat.sub_add_cancel hK))
    have h₂ := hsum _ ((Finset.card_insert_of_notMem hxS).trans (hScard ▸ Nat.sub_add_cancel hK))
    rw [Finset.sum_insert hx₀S] at h₁
    rw [Finset.sum_insert hxS] at h₂
    linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
  have hdiff : ∑ x ∈ A, (g x₀ - g x) ≤ ((K : ℝ) - 1) * (4 * ε * K) := by
    rw [← Finset.add_sum_erase A _ hx₀A, sub_self, zero_add]
    refine (Finset.sum_le_sum fun x hx => hpair x (Finset.mem_erase.mp hx).1).trans_eq ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem hx₀A, hAcard, nsmul_eq_mul, Nat.cast_sub hK,
      Nat.cast_one]
  rw [Finset.sum_sub_distrib, Finset.sum_const, hAcard, nsmul_eq_mul] at hdiff
  nlinarith [(abs_le.mp (hsum A hAcard)).2]

private lemma mul_two_div_exp_pow_le {K : ℕ} (hK : 24 ≤ K) :
    2 * (K : ℝ) * (2 / Real.exp 1) ^ K ≤ (1 / 128 : ℝ) * Real.sqrt (2 * (K : ℝ)) := by
  have hstep : ∀ n : ℕ, 24 ≤ n → 32768 * (n : ℝ) * (9 / 16 : ℝ) ^ n ≤ 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
        rw [pow_succ]
        nlinarith [show ((m + 1 : ℕ) : ℝ) * (9 / 16 : ℝ) ≤ m by cast_linarith,
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 16) m]
  have hpow : ((2 / Real.exp 1) ^ K) ^ 2 ≤ (9 / 16 : ℝ) ^ K := by
    rw [← pow_mul, mul_comm, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ K
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_one_gt_d9]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, mul_pow (1 / 128 : ℝ), Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (hstep K hK) (Nat.cast_nonneg (α := ℝ) K),
    mul_le_mul_of_nonneg_left hpow (sq_nonneg (2 * (K : ℝ)))]

private lemma sum_abs_subsetDev_le [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K) (hε_nn : 0 ≤ ε)
    (f : Input → Bool) :
    ∑ y : Output, |subsetDev ext y f| ≤
      2 * ε * Fintype.card Seed * (∑ x : Input, bitVal ℝ (f x)) +
        (if (Finset.univ.filter fun x => f x = true).card < K then
          2 * (Fintype.card Seed : ℝ) * K else 0) := by
  classical
  set A := Finset.univ.filter fun x : Input => f x = true
  have hAcard : (∑ x : Input, bitVal ℝ (f x)) = (A.card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ => by
      cases f x <;> simp only [bitVal_true, bitVal_false] <;> norm_num
  by_cases hAne : A.Nonempty
  · set qA := (PMF.uniformOfFinset A hAne).bind fun x =>
      (PMF.uniformOfFintype Seed).map fun s => ext x s
    have hAD : (0 : ℝ) < (A.card : ℝ) * Fintype.card Seed :=
      mul_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    have hscale (y : Output) : |subsetDev ext y f| =
        ((A.card : ℝ) * Fintype.card Seed) *
          |(qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal| := by
      rw [subsetDev_eq_sum_filter, extDist_apply_toReal, PMF.uniformOfFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, ← abs_of_pos hAD, ← abs_mul]
      congr 1
      have hA0 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hAne.card_pos.ne'
      have hD0 : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [extProb, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
      field_simp [hA0, hD0]; dsimp only [A]; ring
    have hsum_dist : ∑ y : Output, |subsetDev ext y f| =
        2 * (A.card : ℝ) * Fintype.card Seed * dist qA (PMF.uniformOfFintype Output) := by
      simp_rw [hscale, ← Finset.mul_sum]
      rw [show ∑ y : Output, |(qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal| =
          2 * dist qA (PMF.uniformOfFintype Output) by rw [dist_eq]; ring]
      ring
    rw [hsum_dist, hAcard]
    by_cases hlt : A.card < K
    · rw [ite_eq_left hlt]
      have h1 : 2 * (A.card : ℝ) * Fintype.card Seed * dist qA (PMF.uniformOfFintype Output) ≤
          2 * (Fintype.card Seed : ℝ) * A.card := by
        nlinarith [dist_le_one qA (PMF.uniformOfFintype Output)]
      cast_nlinarith [hlt.le, hAD.le]
    · rw [ite_eq_right hlt, add_zero]
      have hdist := extractor_uniformFinset_dist_le hext hK hk (Nat.le_of_not_lt hlt) hAne
      nlinarith [hAD.le]
  · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
    have hlt : A.card < K := by rw [hA0, Finset.card_empty]; omega
    have hsub0 (y : Output) : subsetDev ext y f = 0 := by
      rw [subsetDev_eq_sum_filter,
        show Finset.univ.filter (fun x : Input => f x = true) = ∅ from hA0, Finset.sum_empty]
    simp only [hsub0, abs_zero, Finset.sum_const_zero, ite_eq_left hlt, hAcard]
    positivity

private lemma entropyLoss_upper_expectation [Fintype Input] [DecidableEq Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 4 * K ≤ Fintype.card Input) :
    let p := halfMeanCoin Input hK hKN
    ∑ f : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) f).toReal *
        ∑ y : Output, |subsetDev ext y f| ≤
      4 * ε * Fintype.card Seed * K +
        2 * Fintype.card Seed * K * (2 / Real.exp 1) ^ K := by
  intro p
  set π := PMF.pi fun _ : Input => PMF.coin p
  have hε_nn := extractor_eps_nonneg hext hK hk (by omega)
  have hpN := halfMeanCoin_mul_card hK hKN
  have hmean : ∑ f : Input → Bool, (π f).toReal * ∑ x : Input, bitVal ℝ (f x) = 2 * K := by
    have h := sum_pi_coin_bitVal_mean p (fun _ : Input => (1 : ℝ))
    simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    rw [h, hpN]
  have hprob_le := bernoulli_card_lt_half_mean_prob (Input := Input) hK hKN
  calc ∑ f, (π f).toReal * ∑ y : Output, |subsetDev ext y f|
      ≤ ∑ f, (π f).toReal * (2 * ε * Fintype.card Seed * (∑ x : Input, bitVal ℝ (f x)) +
          (if (Finset.univ.filter fun x => f x = true).card < K then
            2 * (Fintype.card Seed : ℝ) * K else 0)) :=
        Finset.sum_le_sum fun f _ =>
          mul_le_mul_of_nonneg_left (sum_abs_subsetDev_le hext hK hk hε_nn f) ENNReal.toReal_nonneg
    _ = 2 * ε * Fintype.card Seed * (∑ f, (π f).toReal * ∑ x : Input, bitVal ℝ (f x)) +
          (2 * (Fintype.card Seed : ℝ) * K) * ∑ f, (π f).toReal *
            (if (Finset.univ.filter fun x => f x = true).card < K then (1 : ℝ) else 0) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ => by ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ => by
            by_cases h : (Finset.univ.filter fun x => f x = true).card < K
            · simp only [h, ↓reduceIte]
              ring
            · simp only [h, ↓reduceIte, mul_zero]
    _ ≤ 4 * ε * Fintype.card Seed * K +
          2 * Fintype.card Seed * K * (2 / Real.exp 1) ^ K := by
        rw [hmean]
        have hDK : (0 : ℝ) ≤ 2 * (Fintype.card Seed : ℝ) * K := by positivity
        nlinarith

private lemma entropyLoss_coord_lower [Fintype Input] [DecidableEq Input]
    [Fintype Seed] [Fintype Output] [Nonempty Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (p : unitInterval) (hp_half : (p : ℝ) ≤ 1 / 2) (y : Output) :
    let μ := (p : ℝ) * ∑ x : Input, (extDeg ext x y : ℝ)
    (1 / (16 * Real.sqrt 2)) * min μ (Real.sqrt μ) ≤
      ∑ f : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) f).toReal *
        |subsetDev ext y f| := by
  intro μ
  let c : Input → ℝ := fun x => (extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output
  have hsym := symmetrize_bernoulli_khintchine p c
  let q2 : unitInterval := ⟨2 * (p : ℝ) * (1 - (p : ℝ)), by
    have h0 := p.property.1; have h1 := p.property.2; constructor <;> nlinarith⟩
  have hhl := heavy_light_sqrt_lower q2 (fun x => extDeg ext x y)
  have hq2_ge : (p : ℝ) ≤ (q2 : ℝ) := by dsimp [q2]; nlinarith [p.property.1]
  have hμ_le : μ ≤ ∑ x : Input, (q2 : ℝ) * (extDeg ext x y : ℝ) := by
    have hμ_eq : μ = ∑ x : Input, (p : ℝ) * (extDeg ext x y : ℝ) := by
      dsimp only [μ]; rw [Finset.mul_sum]
    rw [hμ_eq]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right hq2_ge (Nat.cast_nonneg _)
  have hmin_le : min μ (Real.sqrt μ) ≤
      min (∑ x : Input, (q2 : ℝ) * (extDeg ext x y : ℝ))
        (Real.sqrt (∑ x : Input, (q2 : ℝ) * (extDeg ext x y : ℝ))) :=
    min_le_min hμ_le (Real.sqrt_le_sqrt hμ_le)
  have hcomb : (1 / 8 : ℝ) * min μ (Real.sqrt μ) ≤
      ∑ z : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin q2) z).toReal *
        Real.sqrt (∑ x, (c x) ^ 2 * bitVal ℝ (z x)) := by
    calc (1 / 8 : ℝ) * min μ (Real.sqrt μ)
        ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) * min (∑ x, (q2 : ℝ) * (extDeg ext x y : ℝ))
            (Real.sqrt (∑ x, (q2 : ℝ) * (extDeg ext x y : ℝ)))) := by linarith
      _ ≤ (1 / 2 : ℝ) * ∑ z, ((PMF.pi fun _ : Input => PMF.coin q2) z).toReal *
            Real.sqrt (∑ x, (extDeg ext x y : ℝ) ^ 2 * bitVal ℝ (z x)) :=
          mul_le_mul_of_nonneg_left hhl (by norm_num)
      _ = ∑ z, ((PMF.pi fun _ : Input => PMF.coin q2) z).toReal *
            ((1 / 2 : ℝ) * Real.sqrt (∑ x, (extDeg ext x y : ℝ) ^ 2 * bitVal ℝ (z x))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (sqrt_extDeg_le_two_mul_centered ext hDM y z)
            ENNReal.toReal_nonneg
  have h16 : (1 / (16 * Real.sqrt 2)) * min μ (Real.sqrt μ) =
      (1 / (2 * Real.sqrt 2)) * ((1 / 8 : ℝ) * min μ (Real.sqrt μ)) := by ring
  rw [h16]
  exact (mul_le_mul_of_nonneg_left hcomb (by positivity)).trans hsym

private lemma entropyLoss_good_outputs [Fintype Input] [Nonempty Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : K ≤ Fintype.card Input) (hε1 : ε ≤ 1 / 4) :
    (Fintype.card Output : ℝ) / 2 ≤
      ((Finset.univ.filter fun y : Output =>
        (K : ℝ) * Fintype.card Seed / Fintype.card Output ≤
          (2 * (K : ℝ) / Fintype.card Input) * ∑ x : Input, (extDeg ext x y : ℝ)).card : ℝ) := by
  set qU := (PMF.uniformOfFintype Input).bind fun x =>
    (PMF.uniformOfFintype Seed).map fun s => ext x s
  have hdist : dist qU (PMF.uniformOfFintype Output) ≤ ε :=
    extractor_uniformFintype_dist_le hext hK hk hKN
  set G := Finset.univ.filter fun y : Output =>
    (K : ℝ) * Fintype.card Seed / Fintype.card Output ≤
      (2 * (K : ℝ) / Fintype.card Input) * ∑ x : Input, (extDeg ext x y : ℝ)
  have hNpos : (0 : ℝ) < Fintype.card Input := by cast_linarith [Fintype.card_pos (α := Input)]
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  have hKpos : (0 : ℝ) < K := by cast_linarith
  have hgap (y : Output) (hy : y ∈ Gᶜ) :
      (2 * (Fintype.card Output : ℝ))⁻¹ ≤
        ((PMF.uniformOfFintype Output) y).toReal - (qU y).toReal := by
    have hlt : (2 * (K : ℝ) / Fintype.card Input) * ∑ x : Input, (extDeg ext x y : ℝ) <
        (K : ℝ) * Fintype.card Seed / Fintype.card Output := by
      simpa [G] using Finset.mem_compl.mp hy
    have hqU_eq : (qU y).toReal =
        ((Fintype.card Input : ℝ) * Fintype.card Seed)⁻¹ *
          ∑ x : Input, (extDeg ext x y : ℝ) := by
      dsimp only [qU]
      rw [PMF.uniformOfFintype, extDist_apply_toReal ext Finset.univ Finset.univ_nonempty y]
      simp only [Finset.card_univ, extProb, div_eq_mul_inv, ← Finset.sum_mul]; ring
    have hq_lt : (qU y).toReal < (2 * (Fintype.card Output : ℝ))⁻¹ := by
      have hrel : (2 * (K : ℝ) / Fintype.card Input) * ∑ x : Input, (extDeg ext x y : ℝ) =
          (2 * K * Fintype.card Seed) * (qU y).toReal := by
        rw [hqU_eq]; field_simp [hNpos.ne', hDpos.ne']
      have hrhs : (K : ℝ) * Fintype.card Seed / Fintype.card Output =
          (2 * K * Fintype.card Seed) * (2 * (Fintype.card Output : ℝ))⁻¹ := by
        field_simp [hMpos.ne']
      rw [hrel, hrhs] at hlt
      exact lt_of_mul_lt_mul_left hlt (by positivity)
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hhalf : (Fintype.card Output : ℝ)⁻¹ - (2 * (Fintype.card Output : ℝ))⁻¹ =
        (2 * (Fintype.card Output : ℝ))⁻¹ := by field_simp [hMpos.ne']; ring
    linarith
  have hbad : (Gᶜ.card : ℝ) / (2 * Fintype.card Output) ≤ ε :=
    calc (Gᶜ.card : ℝ) / (2 * Fintype.card Output)
        = ∑ _y ∈ Gᶜ, (2 * (Fintype.card Output : ℝ))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ y ∈ Gᶜ, (((PMF.uniformOfFintype Output) y).toReal - (qU y).toReal) :=
          Finset.sum_le_sum hgap
      _ ≤ dist qU (PMF.uniformOfFintype Output) := by
          have h1 := abs_sum_sub_le_dist_finset (PMF.uniformOfFintype Output) qU Gᶜ
          rw [dist_comm] at h1
          exact (le_abs_self _).trans h1
      _ ≤ ε := hdist
  have hGc_le : (Gᶜ.card : ℝ) ≤ (Fintype.card Output : ℝ) / 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Fintype.card Output)] at hbad
    nlinarith
  cast_linarith [Finset.card_add_card_compl G]

private lemma entropyLoss_good_sum_lower [Fintype Input] [Nonempty Input] [DecidableEq Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 4 * K ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (hε1 : ε ≤ 1 / 4) :
    let p := halfMeanCoin Input hK hKN
    let G := Finset.univ.filter fun y : Output =>
      (K : ℝ) * Fintype.card Seed / Fintype.card Output ≤
        (2 * (K : ℝ) / Fintype.card Input) * ∑ x : Input, (extDeg ext x y : ℝ)
    (1 / 64 : ℝ) * Real.sqrt ((Fintype.card Output : ℝ) * K * Fintype.card Seed) ≤
      ∑ y ∈ G, ∑ f : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) f).toReal *
        |subsetDev ext y f| := by
  intro p G
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  have hp_half : (p : ℝ) ≤ 1 / 2 := by
    dsimp [p, halfMeanCoin]
    rw [div_le_div_iff₀ (by cast_linarith) (by norm_num)]
    cast_linarith
  have hM_le_2KD := extractor_output_le_two_mul hext hK hk (by omega) (by linarith)
  have hgood := entropyLoss_good_outputs hext hK hk (by omega) hε1
  set M := (Fintype.card Output : ℝ)
  set D := (Fintype.card Seed : ℝ)
  set KR := (K : ℝ)
  have h1 : (G.card : ℝ) * ((1 / (16 * Real.sqrt 2)) * (Real.sqrt (KR * D / M) / Real.sqrt 2)) ≤
      ∑ y ∈ G, ∑ f : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) f).toReal *
        |subsetDev ext y f| := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y hy => ?_
    have hμ_ge : KR * D / M ≤ (p : ℝ) * ∑ x : Input, (extDeg ext x y : ℝ) :=
      (Finset.mem_filter.mp hy).2
    have hhalf : (1 / 2 : ℝ) ≤ KR * D / M := by rw [le_div_iff₀ hMpos]; linarith
    have hmin := (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hμ_ge)
      (Real.sqrt_nonneg 2)).trans (min_ge_sqrt_div_sqrt_two (hhalf.trans hμ_ge))
    exact (mul_le_mul_of_nonneg_left hmin (by positivity)).trans
      (entropyLoss_coord_lower ext hDM p hp_half y)
  have hM_mul : M * Real.sqrt (KR * D / M) = Real.sqrt (M * KR * D) := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq hMpos.le]
    rw [← Real.sqrt_mul (sq_nonneg M)]; congr 1; field_simp [hMpos.ne']
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hstep := mul_le_mul_of_nonneg_right hgood
    (by positivity : (0 : ℝ) ≤ (1 / (16 * Real.sqrt 2)) * (Real.sqrt (KR * D / M) / Real.sqrt 2))
  have hsimp : M / 2 * ((1 / (16 * Real.sqrt 2)) * (Real.sqrt (KR * D / M) / Real.sqrt 2)) =
      (1 / 64 : ℝ) * Real.sqrt (M * KR * D) := by
    calc M / 2 * ((1 / (16 * Real.sqrt 2)) * (Real.sqrt (KR * D / M) / Real.sqrt 2))
        = (M * Real.sqrt (KR * D / M)) / (32 * (Real.sqrt 2 * Real.sqrt 2)) := by ring
      _ = (1 / 64 : ℝ) * Real.sqrt (M * KR * D) := by rw [hM_mul, h2sq]; ring
  linarith

/-- Explicit non-asymptotic entropy-loss lower bound `M ≤ 262144 * K * D * ε²` for any
`(k, ε)`-extractor with `1 ≤ K`, `k ≤ log₂ K`, `4 * K ≤ N`, `2 * D ≤ M`, and `ε ≤ 1 / 2`
([RadhakrishnanTaShma2000, Theorem 1.9(b), p. 5; §2.2.3, pp. 9–10]). -/
theorem extractor_entropy_loss_lower_bound [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 4 * K ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (hε1 : ε ≤ 1 / 2) :
    (Fintype.card Output : ℝ) ≤ 262144 * K * Fintype.card Seed * ε ^ 2 := by
  classical
  have hM_le_2KD := extractor_output_le_two_mul hext hK hk (by omega) hε1
  by_cases hε_big : 1 / 4 < ε
  · have hKD_nn : (0 : ℝ) ≤ K * Fintype.card Seed := by positivity
    nlinarith [show (2 : ℝ) ≤ 262144 * ε ^ 2 by nlinarith]
  · by_cases hK24 : K < 24
    · have hsm := extractor_one_le_mul_eps_of_small hext hK hk (by omega) hDM
      have hε_nn := extractor_eps_nonneg hext hK hk (by omega)
      have hle : 2 * (K : ℝ) - 1 ≤ 45 := by cast_linarith
      have hKD_nn : (0 : ℝ) ≤ K * Fintype.card Seed := by positivity
      have h2_le : (2 : ℝ) ≤ 262144 * ε ^ 2 := by nlinarith
      nlinarith
    · have hε_le : ε ≤ 1 / 4 := not_lt.mp hε_big
      have : Nonempty Input := Fintype.card_pos_iff.mp (by omega)
      have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
      have hKpos : (0 : ℝ) < K := by cast_linarith
      have hup := entropyLoss_upper_expectation hext hK hk hKN
      have hG := entropyLoss_good_sum_lower hext hK hk hKN hDM hε_le
      set p := halfMeanCoin Input hK hKN
      set π := PMF.pi fun _ : Input => PMF.coin p
      have hlo : (1 / 64 : ℝ) * Real.sqrt ((Fintype.card Output : ℝ) * K * Fintype.card Seed) ≤
          ∑ f : Input → Bool, (π f).toReal * ∑ y : Output, |subsetDev ext y f| := by
        rw [show ∑ f : Input → Bool, (π f).toReal * ∑ y : Output, |subsetDev ext y f| =
            ∑ y : Output, ∑ f : Input → Bool, (π f).toReal * |subsetDev ext y f| by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm]
        exact hG.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      set M := (Fintype.card Output : ℝ)
      set D := (Fintype.card Seed : ℝ)
      set KR := (K : ℝ)
      have habsorb :
          2 * D * KR * (2 / Real.exp 1) ^ K ≤ (1 / 128 : ℝ) * Real.sqrt (M * KR * D) := by
        have hch := mul_two_div_exp_pow_le (not_lt.mp hK24)
        have hsq_le : Real.sqrt (2 * KR) * D ≤ Real.sqrt (M * KR * D) := by
          conv_lhs =>
            arg 2
            rw [← Real.sqrt_sq hDpos.le]
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt (by cast_nlinarith)
        nlinarith [hDpos.le]
      have hsqrt_ub : Real.sqrt (M * KR * D) ≤ 512 * ε * D * KR := by linarith
      have hsq_ub : M * KR * D ≤ (512 * ε * D * KR) ^ 2 := by
        simpa only [Real.sq_sqrt (by positivity : 0 ≤ M * KR * D)] using
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_ub 2
      have hKD_pos : 0 < KR * D := mul_pos hKpos hDpos
      nlinarith

/-- **Strong-extractor entropy-loss lower bound corollary**: applying
`extractor_entropy_loss_lower_bound` to `s ↦ (s, ext x s)` (`2 ≤ |Output|`, `1 ≤ K`,
`k ≤ log₂ K`, `4 * K ≤ N`, `ε ≤ 1 / 2`) gives `M ≤ 262144 * K * ε²`. -/
theorem strongExtractor_entropy_loss_lower_bound [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsStrongExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 4 * K ≤ Fintype.card Input) (hM : 2 ≤ Fintype.card Output) (hε1 : ε ≤ 1 / 2) :
    (Fintype.card Output : ℝ) ≤ 262144 * K * ε ^ 2 := by
  have h := extractor_entropy_loss_lower_bound (ext := fun x s => (s, ext x s))
    hext hK hk hKN (two_mul_card_le_card_prod Seed Output hM) hε1
  rw [Fintype.card_prod, Nat.cast_mul] at h
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  nlinarith

/-- Base-2 logarithmic entropy-loss bound for weak extractors (`k : ℝ`):
`log₂ M ≤ k + log₂ D - 2 log₂ (1 / ε) + 19` under `0 ≤ k`, `8 * 2 ^ k ≤ N`,
`2 * D ≤ M`, and `ε ≤ 1 / 2` ([RadhakrishnanTaShma2000, Theorem 1.9(b), p. 5]). -/
theorem extractor_entropy_loss_log_lower_bound [Fintype Input] [Fintype Seed]
    [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ}
    (hext : IsExtractor ext k ε) (hk_lo : 0 ≤ k)
    (hk_hi : 8 * (2 : ℝ) ^ k ≤ Fintype.card Input)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) (hε1 : ε ≤ 1 / 2) :
    Real.logb 2 (Fintype.card Output) ≤
      k + Real.logb 2 (Fintype.card Seed) - 2 * Real.logb 2 (1 / ε) + 19 := by
  set K := ⌈(2 : ℝ) ^ k⌉₊
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := Real.one_le_rpow (by norm_num) hk_lo
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by linarith
  have hK_ge : (2 : ℝ) ^ k ≤ K := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have hlt := Nat.ceil_lt_add_one h2k_pos.le
    linarith
  have hK_nat : 1 ≤ K := by exact_mod_cast (h2k_ge1.trans hK_ge)
  have hKN : 4 * K ≤ Fintype.card Input := by cast_linarith
  have hk_le : k ≤ Real.logb 2 K := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h2k_pos hK_ge
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hlogK_le : Real.logb 2 K ≤ k + 1 := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hK_le
    rw [Real.logb_mul (by norm_num) h2k_pos.ne', Real.logb_self_eq_one (by norm_num),
      Real.logb_rpow (by norm_num) (by norm_num)] at h
    linarith
  have hmul := extractor_entropy_loss_lower_bound hext hK_nat hk_le hKN hDM hε1
  have hε_nn := extractor_eps_nonneg hext hK_nat hk_le (by omega)
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  have hKpos : (0 : ℝ) < K := by cast_linarith
  have hε0 : 0 < ε := lt_of_le_of_ne hε_nn fun h0 => by
    rw [← h0, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hmul
    linarith
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hMpos hmul
  have hpow : Real.logb 2 262144 = 18 := by
    rw [show (262144 : ℝ) = (2 : ℝ) ^ (18 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) hDpos.ne',
    Real.logb_mul (by norm_num) hKpos.ne', Real.logb_pow, hpow] at hlog
  rw [Real.logb_div (by norm_num) hε0.ne', Real.logb_one, zero_sub]
  cast_linarith

/-- **Strong-extractor logarithmic entropy-loss corollary**: applying
`extractor_entropy_loss_log_lower_bound` to `s ↦ (s, ext x s)` (`2 ≤ |Output|`, `0 ≤ k`,
`8 * 2 ^ k ≤ N`, `ε ≤ 1 / 2`) gives `log₂ M ≤ k - 2 log₂ (1 / ε) + 19`. -/
theorem strongExtractor_entropy_loss_log_lower_bound [Fintype Input] [Fintype Seed]
    [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ}
    (hext : IsStrongExtractor ext k ε) (hk_lo : 0 ≤ k)
    (hk_hi : 8 * (2 : ℝ) ^ k ≤ Fintype.card Input) (hM : 2 ≤ Fintype.card Output)
    (hε1 : ε ≤ 1 / 2) :
    Real.logb 2 (Fintype.card Output) ≤ k - 2 * Real.logb 2 (1 / ε) + 19 := by
  have h := extractor_entropy_loss_log_lower_bound (ext := fun x s => (s, ext x s))
    hext hk_lo hk_hi (two_mul_card_le_card_prod Seed Output hM) hε1
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  rw [Fintype.card_prod, Nat.cast_mul, Real.logb_mul hDpos.ne' hMpos.ne'] at h
  linarith

end EntropyLossBounds

section BoundaryExamples

/-- Sharpness: outputting the seed (`M = D`) is a `(0, 0)`-extractor for any input space. -/
example (Input Seed : Type*) [Fintype Seed] [Nonempty Seed] :
    IsExtractor (fun (_ : Input) (s : Seed) => s) 0 0 := by
  intro source _
  have heq : (source.bind fun _ => (PMF.uniformOfFintype Seed).map fun s => s) =
      PMF.uniformOfFintype Seed := by
    rw [show (fun s : Seed => s) = id from rfl, PMF.map_id, PMF.bind_const]
  rw [heq, dist_self]

/-- At `K = 1`, a constant map can still be a `(1, 1 / 2)`-disperser (`M = 2`), so
`htD : t ≤ M - D` in `disperser_ratio_lt` cannot be dropped (here `t = 2 > 2 - 1 = 1` lets
`K = 1` satisfy `IsDisperser`). -/
example : IsDisperser (fun (_ : Bool) (_ : Unit) => true) 1 (1 / 2) := by
  intro A hA
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hsub : ({true} : Finset Bool) ⊆
      A.biUnion fun _ => Finset.univ.image (fun _ : Unit => true) := by
    intro y hy
    rw [Finset.mem_singleton] at hy; subst hy
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨(), Finset.mem_univ _, rfl⟩⟩
  have hcard : (1 : ℝ) ≤ (A.biUnion fun _ => Finset.univ.image (fun _ : Unit => true)).card := by
    exact_mod_cast (by simpa only [Finset.card_singleton] using Finset.card_le_card hsub)
  exact (by norm_num : (1 - 1 / 2 : ℝ) * Fintype.card Bool ≤ 1).trans hcard

/-- Constant maps fail `IsDisperser` at `ε = 0` (`M = 2`): `A = {true}` has image `{true}` of
size `1 < 2`. -/
example : ¬ IsDisperser (fun (_ : Bool) (_ : Unit) => true) 1 0 := by
  intro hdisp
  have h := hdisp {true} (by norm_num)
  norm_num at h

/-- Sharpness at `ε = 1 / 2`: under non-strict `IsExtractor` / `IsDisperser`, the constant map
`ext _ () = true` (`D = 1`, `M = 2`) is both a `(0, 1 / 2)`-extractor and a `(1, 1 / 2)`-disperser
while violating `log (N / 1) / (864 * (1 / 2) ^ 2) ≤ 1`. -/
example :
    let ext : Fin (2 ^ 400) → Unit → Bool := fun _ _ => true
    IsExtractor ext 0 (1 / 2) ∧ IsDisperser ext 1 (1 / 2) ∧
      (Fintype.card Unit : ℝ) <
        Real.log ((Fintype.card (Fin (2 ^ 400)) : ℝ) / 1) / (864 * (1 / 2 : ℝ) ^ 2) := by
  intro ext
  have hext : IsExtractor ext 0 (1 / 2) := by
    intro source _
    have hbind : (source.bind fun _ => (PMF.uniformOfFintype Unit).map fun _ => true) =
        PMF.pure true := by
      rw [show (fun (_ : Unit) => true) = Function.const Unit true from rfl, PMF.map_const,
        PMF.bind_const]
    rw [hbind, dist_eq, Fintype.sum_bool]
    simp only [PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte, Bool.false_eq_true,
      ENNReal.toReal_one, ENNReal.toReal_zero]
    norm_num
  refine ⟨hext, isExtractor_isDisperser hext le_rfl (by norm_num), ?_⟩
  rw [Fintype.card_unit, Fintype.card_fin, Nat.cast_one, div_one, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow]
  linarith [Real.log_two_gt_d9]

end BoundaryExamples

end Cslib.Probability
