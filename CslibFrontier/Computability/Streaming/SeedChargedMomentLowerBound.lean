/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.Frequency
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Computability.Streaming.GraphStream
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Seed-charged `Ω(log n)` space lower bound for approximate `F₀` and `F_k` (`k ≠ 1`)

This module adapts the code construction of [AlonMatiasSzegedy1999, Proposition 3.7] to the
seed-charged `|S| ≤ 2 ^ s` public-coin `Cslib.Streaming.Randomized` model
(`CslibFrontier.Computability.Streaming.Basic`), complementing the private-coin `Ω(log n)`
barrier discussed in [Woodruff2004] and the free-public-coin `Ω(ε⁻²)` bound in
`CslibFrontier.Computability.Streaming.GapHammingLowerBound`.

* `freqMoment_seedCharged_log_lower_bound` and `distinctElements_seedCharged_log_lower_bound`:
  any randomized streaming algorithm over `Fin n` using `b` working-memory bits and at most
  `2 ^ s` random seeds (`s` seed bits) that `(1 ± η)`-approximates `F_k` (`k ≠ 1`, including
  `F₀ = st.toFinset.card`, `7 * η < 1`) with error at most `1 / 3` on streams of length at most
  `2 * (n / 16)` satisfies `log₂ (n / 16) ≤ b + s`.

## Scope

* **Insert-only streams:** Lower bounds are proved on canonical insert-only
  `Cslib.Streaming.Randomized` algorithms over `List (Fin n)` without deletions or turnstile
  updates.
* **Seed-charged vs. free public-coin randomness:** Under the free public-coin convention of
  `Cslib.Streaming.Randomized`, an additive `Ω(log n)` lower bound for constant-error `F₀` does not
  hold (public-coin subsampling achieves `O(ε⁻² + log log n)` working memory without charging hash
  seeds). Accordingly, the bounds here charge both working memory (`b` bits) and random-seed
  entropy (`|S| ≤ 2 ^ s` supported deterministic algorithms), yielding `log₂ (n / 16) ≤ b + s`.
* **Natural-number moment orders (`k : ℕ`, `k ≠ 1`):** `freqMoment_seedCharged_log_lower_bound`
  covers every natural-number frequency moment `k ≠ 1` (`k = 0` and `k ≥ 2`), rather than arbitrary
  real `k ∈ [0, ∞) \ {1}` as in [Woodruff2004].

## Main results

* `Cslib.Streaming.freqMoment_seedCharged_log_lower_bound`,
  `Cslib.Streaming.distinctElements_seedCharged_log_lower_bound`: `Ω(log n)` total-space
  (state + seed) lower bound for approximate `F_k` (`k ≠ 1`) and distinct elements
  `F₀ = st.toFinset.card`, adapting [AlonMatiasSzegedy1999, Proposition 3.7] to seed-charged
  public-coin `Cslib.Streaming.Randomized` and complementing [Woodruff2004].

## References

* [N. Alon, Y. Matias, and M. Szegedy, *The space complexity of approximating the frequency
  moments*][AlonMatiasSzegedy1999]
* [D. P. Woodruff, *Optimal space lower bounds for all frequency moments*][Woodruff2004]
-/

public section

namespace Cslib.Streaming

open Finset

/-- If two events each have probability at most `1 / 3` under `μ`, some point of `μ.support` avoids
both events. -/
private theorem exists_mem_support_not_mem_two {α : Type*} (μ : PMF α) {E₁ E₂ : Set α}
    (hE₁ : (μ.toOuterMeasure E₁).toReal ≤ 1 / 3) (hE₂ : (μ.toOuterMeasure E₂).toReal ≤ 1 / 3) :
    ∃ a ∈ μ.support, a ∉ E₁ ∧ a ∉ E₂ := by
  have hunion : (μ.toOuterMeasure (E₁ ∪ E₂)).toReal < 1 := by
    have hle := Probability.PMF.toOuterMeasure_toReal_le_add μ
      (E := E₁ ∪ E₂) (s := E₁) (t := E₂) fun _ h => h
    linarith
  by_contra hnone
  push Not at hnone
  have hsub : μ.support ⊆ E₁ ∪ E₂ := fun a ha => by
    by_cases h1 : a ∈ E₁
    · exact Or.inl h1
    · exact Or.inr (hnone a ha h1)
  have h1 : μ.toOuterMeasure (E₁ ∪ E₂) = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff μ (E₁ ∪ E₂)).mpr hsub
  rw [h1, ENNReal.toReal_one] at hunion
  exact lt_irrefl 1 hunion

/-- No single real value `ans` can simultaneously `(1 ± η)`-approximate `F_k(graphStream x ++
graphStream x)` and `F_k(graphStream y ++ graphStream x)` when `k ≠ 1`, `7 * η < 1`, `0 < L`, and
`L ≤ 2 * hammingDist y x`. -/
private theorem not_approx_both_graphStream_append {L k : ℕ} {η ans : ℝ}
    (hk : k ≠ 1) (hL_pos : 0 < L) (hη : 7 * η < 1) {x y : Fin L → Fin 16}
    (hd_ge : L ≤ 2 * hammingDist y x)
    (h1 : |ans - (freqMoment k (graphStream x ++ graphStream x) : ℝ)| ≤
      η * (freqMoment k (graphStream x ++ graphStream x) : ℝ))
    (h2 : |ans - (freqMoment k (graphStream y ++ graphStream x) : ℝ)| ≤
      η * (freqMoment k (graphStream y ++ graphStream x) : ℝ)) : False := by
  have hfm_xx : freqMoment k (graphStream x ++ graphStream x) = 2 ^ k * L := by
    simp [freqMoment_graphStream_append_eq]
  have hfm_yx := freqMoment_graphStream_append_eq k y x
  have hL_posR : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hη0 : 0 ≤ η := by
    have hpos : (0 : ℝ) < (freqMoment k (graphStream x ++ graphStream x) : ℝ) := by
      rw [hfm_xx]
      positivity
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h1) hpos
  have hd_geR : (L : ℝ) ≤ 2 * (hammingDist y x : ℝ) := by exact_mod_cast hd_ge
  have hagree_add : #{i : Fin L | y i = x i} + hammingDist y x = L := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin L => y i = x i)
    simpa [hammingDist, Fintype.card_fin] using h
  have hd_le : hammingDist y x ≤ L := by omega
  have hd_leR : (hammingDist y x : ℝ) ≤ (L : ℝ) := by exact_mod_cast hd_le
  have hagree_eq : #{i : Fin L | y i = x i} = L - hammingDist y x := by omega
  rw [abs_le] at h1 h2
  rcases k with _ | _ | k'
  · rw [hfm_xx, pow_zero, one_mul] at h1
    have hfyx : (freqMoment 0 (graphStream y ++ graphStream x) : ℝ) =
        (L : ℝ) + (hammingDist y x : ℝ) := by
      rw [hfm_yx, hagree_eq, pow_zero, one_mul]
      have : L - hammingDist y x + 2 * hammingDist y x = L + hammingDist y x := by omega
      rw [this]
      push_cast
      rfl
    rw [hfyx] at h2
    nlinarith
  · exact hk rfl
  · have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k' + 2) := by
      have : (4 : ℕ) ≤ 2 ^ (k' + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k' + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hfyx : (freqMoment (k' + 2) (graphStream y ++ graphStream x) : ℝ) =
        (2 : ℝ) ^ (k' + 2) * ((L : ℝ) - (hammingDist y x : ℝ)) + 2 * (hammingDist y x : ℝ) := by
      rw [hfm_yx, hagree_eq]
      push_cast [Nat.cast_sub hd_le]
      ring
    rw [hfm_xx, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
    rw [hfyx] at h2
    set P : ℝ := (2 : ℝ) ^ (k' + 2)
    have hP_pos : 0 < P := by positivity
    have hstep : P * ((L : ℝ) - (hammingDist y x : ℝ)) + 2 * (hammingDist y x : ℝ) ≤
        (3 / 4 : ℝ) * (P * (L : ℝ)) := by
      have h1' : (P / 2) * ((L : ℝ) / 2) ≤ (P - 2) * (hammingDist y x : ℝ) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      linarith
    have hcmp : (1 - η) * (P * (L : ℝ)) ≤ (1 + η) * ((3 / 4 : ℝ) * (P * (L : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_left hstep (by linarith : 0 ≤ 1 + η)
      linarith
    have hPL_pos : 0 < P * (L : ℝ) := mul_pos hP_pos hL_posR
    nlinarith

private theorem log_le_add_of_le_mul_two_pow {L b s : ℕ} (hL_pos : 0 < L) (hL_le : L ≤ b * 2 ^ s) :
    Real.logb 2 (L : ℝ) ≤ (b : ℝ) + (s : ℝ) := by
  have hb_pos : 0 < b := by
    by_contra hb0
    have : b = 0 := by omega
    rw [this, zero_mul] at hL_le
    omega
  have hb_rpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have hL_rpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hL_leR : (L : ℝ) ≤ (b : ℝ) * (2 : ℝ) ^ s := by exact_mod_cast hL_le
  have hlt : (b : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast Nat.lt_two_pow_self.le
  real_log [Real.logb, hL_leR, hlt]

/-- **Seed-charged `Ω(log n)` space lower bound for approximate `F_k` (`k ≠ 1`, including `F₀`)**
(adapting the code construction of [AlonMatiasSzegedy1999, Proposition 3.7] to the seed-charged
`|S| ≤ 2 ^ s` public-coin `Cslib.Streaming.Randomized` model, complementing the private-coin
`Ω(log n)` barrier in [Woodruff2004]): any randomized streaming algorithm `μ` over `Fin n` using
at most `b` working-memory bits on streams of length at most `n / 16` and supported on at most
`2 ^ s` deterministic algorithms (`s` random seed bits) that `(1 ± η)`-approximates `F_k`
(`k ≠ 1`, `7 * η < 1`) with error at most `1 / 3` on streams of length at most `2 * (n / 16)`
satisfies `log₂ (n / 16) ≤ b + s`. -/
theorem freqMoment_seedCharged_log_lower_bound {σ : Type*} {n k b s : ℕ} {η : ℝ}
    (hk : k ≠ 1) (hn : 16 ≤ n) (hη : 7 * η < 1)
    (μ : Randomized σ (Fin n) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun st ans =>
      |ans - (freqMoment k st : ℝ)| ≤ η * (freqMoment k st : ℝ)) (2 * (n / 16)))
    (hspace : μ.SpaceLE (n / 16) b)
    (hseed : ∃ S : Finset (Algorithm σ (Fin n) ℝ), μ.support ⊆ (S : Set _) ∧ S.card ≤ 2 ^ s) :
    Real.logb 2 ((n / 16 : ℕ) : ℝ) ≤ (b : ℝ) + (s : ℝ) := by
  classical
  set L : ℕ := n / 16 with hL_def
  have hL_pos : 0 < L := by omega
  have h16L : 16 * L ≤ n := by omega
  obtain ⟨C, hC_card, hC_dist⟩ :=
    Cslib.Code.exists_two_pow_le_card_and_le_two_mul_hammingDist L
  let e : Fin L × Fin 16 ↪ Fin n :=
    (Fintype.equivFin (Fin L × Fin 16)).toEmbedding.trans
      (Fin.castLEEmb (by simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using h16L))
  let streamOf : (Fin L → Fin 16) → List (Fin n) := fun w => (graphStream w).map e
  have hlen (w : Fin L → Fin 16) : (streamOf w).length = L := by simp [streamOf, length_graphStream]
  have hfm (x y : Fin L → Fin 16) :
      freqMoment k (streamOf x ++ streamOf y) = freqMoment k (graphStream x ++ graphStream y) := by
    rw [← List.map_append]
    exact freqMoment_map e.injective k (graphStream x ++ graphStream y)
  obtain ⟨S, hS_sub, hS_card⟩ := hseed
  let encTuple (w : Fin L → Fin 16) : {A // A ∈ S} → Cslib.BitString b := fun ⟨A, _⟩ =>
    if hA : A.SpaceLE L b then Classical.choose hA (A.state (streamOf w)) else fun _ => false
  have hinj : Set.InjOn encTuple (C : Set (Fin L → Fin 16)) := by
    intro x hx y hy hxy
    by_contra hne
    have hrun_eq : ∀ A ∈ μ.support,
        A.run (streamOf x ++ streamOf x) = A.run (streamOf y ++ streamOf x) := fun A hA => by
      have hsp : A.SpaceLE L b := hspace A hA
      have hmsg := congrFun hxy ⟨A, hS_sub hA⟩
      simp only [encTuple, dite_eq_left hsp] at hmsg
      have hstate_eq := (Classical.choose_spec hsp)
        (A.state_mem_reachable (hlen x).le) (A.state_mem_reachable (hlen y).le) hmsg
      simp only [Algorithm.run, Algorithm.state_append, hstate_eq]
    have hlen_app (w₁ w₂ : Fin L → Fin 16) : (streamOf w₁ ++ streamOf w₂).length ≤ 2 * L := by
      simp [hlen, two_mul]
    obtain ⟨A, hA_supp, hA1, hA2⟩ := exists_mem_support_not_mem_two μ
      (hsolves (streamOf x ++ streamOf x) (hlen_app x x))
      (hsolves (streamOf y ++ streamOf x) (hlen_app y x))
    have h1 : |A.run (streamOf x ++ streamOf x) -
        (freqMoment k (graphStream x ++ graphStream x) : ℝ)| ≤
        η * (freqMoment k (graphStream x ++ graphStream x) : ℝ) := by
      rw [← hfm x x]
      simpa using hA1
    have h2 : |A.run (streamOf x ++ streamOf x) -
        (freqMoment k (graphStream y ++ graphStream x) : ℝ)| ≤
        η * (freqMoment k (graphStream y ++ graphStream x) : ℝ) := by
      rw [hrun_eq A hA_supp, ← hfm y x]
      simpa using hA2
    exact not_approx_both_graphStream_append hk hL_pos hη
      (hammingDist_comm y x ▸ hC_dist x hx y hy hne) h1 h2
  have hcard_le : 2 ^ L ≤ 2 ^ (b * 2 ^ s) := by
    have hinj_card : C.card ≤ Fintype.card ({A // A ∈ S} → Cslib.BitString b) :=
      Finset.card_le_card_of_injOn encTuple (fun _ _ => Finset.mem_univ _) hinj
    have hcod : Fintype.card ({A // A ∈ S} → Cslib.BitString b) = 2 ^ (b * S.card) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_coe, ← pow_mul]
    rw [hcod] at hinj_card
    exact (hC_card.trans hinj_card).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left b hS_card))
  exact log_le_add_of_le_mul_two_pow hL_pos ((Nat.pow_le_pow_iff_right one_lt_two).mp hcard_le)

/-- **Seed-charged `Ω(log n)` space lower bound for distinct elements (`F₀`)** (adapting the code
construction of [AlonMatiasSzegedy1999, Proposition 3.7] to seed-charged public-coin
`Cslib.Streaming.Randomized`, complementing [Woodruff2004]): stated directly in terms of
`st.toFinset.card`, specializing `freqMoment_seedCharged_log_lower_bound` at `k = 0`. -/
theorem distinctElements_seedCharged_log_lower_bound {σ : Type*} {n b s : ℕ} {η : ℝ}
    (hn : 16 ≤ n) (hη : 7 * η < 1)
    (μ : Randomized σ (Fin n) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun st ans =>
      |ans - (st.toFinset.card : ℝ)| ≤ η * (st.toFinset.card : ℝ)) (2 * (n / 16)))
    (hspace : μ.SpaceLE (n / 16) b)
    (hseed : ∃ S : Finset (Algorithm σ (Fin n) ℝ), μ.support ⊆ (S : Set _) ∧ S.card ≤ 2 ^ s) :
    Real.logb 2 ((n / 16 : ℕ) : ℝ) ≤ (b : ℝ) + (s : ℝ) :=
  freqMoment_seedCharged_log_lower_bound (k := 0) (by norm_num) hn hη μ
    (by simpa only [freqMoment_zero] using hsolves) hspace hseed

end Cslib.Streaming
