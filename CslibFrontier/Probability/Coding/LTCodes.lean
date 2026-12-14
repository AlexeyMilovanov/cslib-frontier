/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LTCodes.Ensemble
public import CslibFrontier.Foundations.Data.Code.LTCodes.Peeling

import CslibFrontier.Foundations.Data.Code.LTCodes.Coverage
import CslibFrontier.Probability.Coding.LTCodes.Recovery
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# LT Codes: Robust Soliton Distribution and Peeling Decoder Recovery

This hub module combines the LT code pipeline into the end-to-end Robust Soliton peeling-decoder
recovery theorems (`lt_robustSoliton_recovery`, `lt_robustSoliton_recovery_peel`):

1. **Ideal and Robust Soliton Distributions** (`Basic`, `Bounds`): normalization, overhead bound
   (`robustSoliton_overhead_le`), expected degree bounds (`expectedDegree_robustSoliton_le_log`),
   and Phase 1A/1B/2 release and coverage lower bounds.
2. **Bipartite Peeling Decoder** (`Peeling`): `ltEncode`, `ltPeel`, soundness (`ltPeel_sound`),
   completeness (`ltPeel_complete_iff_ripple_nonempty`), and canonical stopping-set characterization
   (`ltPeelComplete_iff_no_stoppingSet`).
3. **Ensemble, Deferred-Decision Coupling, and Recovery** (`Ensemble`, `Coupling`, `Coverage`,
   `Concentration`, `Recovery`): `ltGraphPMF`, `abstractRipplePMF`, and exact coupling
   (`ltGraphPMF_peelFail_eq_abstractRippleFail`).

## Main results

* `lt_robustSoliton_recovery`: peeling failure probability `≤ δ` on random Robust Soliton LT graphs.
* `lt_robustSoliton_recovery_peel`: explicit message-recovery form for `ltPeel (ltEncode G x)`.

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators ENNReal

/-- Parameterized finite-regime peeling-failure guarantee toward [Luby2002]: drawing `N ≥ β * K`
i.i.d. coded symbols from `robustSolitonPMF` with uniform neighbor subsets yields a bipartite graph
`G` on which `ltPeel` fails to recover all `K` input symbols with probability at most `δ`.

Note that the paywalled IEEE PDF of [Luby2002] was not directly inspected, so no internal
theorem/page locators or `CslibFrontierResults/` registration are claimed: `R, δ : ℝ` are free
positive parameters under explicit finite-regime bounds (`R = Ω(√(K log(4 K² / δ)))` and
`R log (R / δ) ≤ K / 4`), isolating the failure probability `≤ δ` separately from encoding/decoding
cost and the `robustSoliton_overhead_le` / `expectedDegree_robustSoliton_le_log` bounds in
`Basic`. -/
theorem lt_robustSoliton_recovery {K N : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R)
    (hlog : 8 ≤ Real.log (R / δ)) (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hR_quad : 20000 * (K : ℝ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ^ 2)
    (hR_lad : 400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R)
    (hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ)) :
    ((ltGraphPMF N (robustSolitonPMF hK hδ hδR)).toOuterMeasure
      {G | ¬ ltPeelComplete G}).toReal ≤ δ := by
  rw [ltGraphPMF_peelFail_eq_abstractRippleFail hK]
  have hR0 : 0 < R := by linarith
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlogK : 8 ≤ Real.log (4 * (K : ℝ) ^ 2 / δ) :=
    hlog.trans (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by nlinarith) hδ.le))
  have hR_log : 4 * Real.log (R / δ) ≤ R := by nlinarith
  have hEarly :=
    abstractRippleFail_early_le (N := N) hK hδ hδR hlog hRK_log hR_quad hR_lad hN
  have hLate :=
    abstractRippleFail_late_le (N := N) hK hδ hδR hlog hRK_log hR_log hN
  dsimp only at hEarly hLate
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_le_add _ fun fin hfin => ?_).trans
    ((add_le_add hEarly hLate).trans (by linarith))
  obtain ⟨s, hs⟩ := hfin
  exact (le_or_gt s.val _).imp (fun h => ⟨s, h, hs⟩) fun h => ⟨s, h, hs⟩

/-- Parameterized finite-regime explicit peeling-decoder recovery toward [Luby2002]: over any
additive group `[AddCommGroup F]` and input message `x : Fin K → F`, the random Robust Soliton LT
code recovers the exact input vector `x` via `ltPeel (ltEncode G x)` with failure probability at
most `δ` (see `lt_robustSoliton_recovery` for regime hypotheses and scope). -/
theorem lt_robustSoliton_recovery_peel {K N : ℕ} {R δ : ℝ} {F : Type*} [AddCommGroup F]
    (x : Fin K → F)
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R)
    (hlog : 8 ≤ Real.log (R / δ)) (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hR_quad : 20000 * (K : ℝ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ^ 2)
    (hR_lad : 400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R)
    (hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ)) :
    ((ltGraphPMF N (robustSolitonPMF hK hδ hδR)).toOuterMeasure
      {G | ¬ ∀ i : Fin K, (ltPeel (ltEncode G x)).recovered i = some (x i)}).toReal ≤ δ := by
  have heq : {G : Fin N → Finset (Fin K) |
        ¬ ∀ i : Fin K, (ltPeel (ltEncode G x)).recovered i = some (x i)} =
      {G | ¬ ltPeelComplete G} := by
    ext G
    simp only [Set.mem_ofPred_eq, not_iff_not]
    rw [← ltPeel_all_isSome_iff_ltPeelComplete G x]
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · rw [h i]
      rfl
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h i)
      rw [hv, ltPeel_sound G x hv]
  rw [heq]
  exact lt_robustSoliton_recovery hK hδ hδR hlog hRK_log hR_quad hR_lad hN

-- Non-vacuous finite-regime parameter witness at `K = 2 ^ 46`, `R = 2 ^ 34`, `δ = 1 / 4`,
-- `N = 2 ^ 46 + 2 ^ 40` (~1.56% overhead) satisfying `lt_robustSoliton_recovery` with `≤ 1 / 4`.
private example :
    let K : ℕ := 2 ^ 46
    let R : ℝ := (2 ^ 34 : ℝ)
    let δ : ℝ := (1 / 4 : ℝ)
    let N : ℕ := 2 ^ 46 + 2 ^ 40
    ∃ (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R),
      ((ltGraphPMF N (robustSolitonPMF hK hδ hδR)).toOuterMeasure
        {G | ¬ ltPeelComplete G}).toReal ≤ (1 / 4 : ℝ) := by
  intro K R δ N
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hK : 1 ≤ K := by norm_num [K]
  have hδ : 0 < δ := by norm_num [δ]
  have hδR : δ < R := by norm_num [δ, R]
  have hlogRδ : Real.log (R / δ) = 36 * Real.log 2 := by
    rw [show R / δ = (2 : ℝ) ^ (36 : ℕ) by norm_num [R, δ], Real.log_pow]
    norm_num
  have hlogKδ : Real.log (4 * (K : ℝ) ^ 2 / δ) = 96 * Real.log 2 := by
    rw [show 4 * (K : ℝ) ^ 2 / δ = (2 : ℝ) ^ (96 : ℕ) by norm_num [K, δ], Real.log_pow]
    norm_num
  have hlogKR : Real.log ((K : ℝ) / R) = 12 * Real.log 2 := by
    rw [show (K : ℝ) / R = (2 : ℝ) ^ (12 : ℕ) by norm_num [K, R], Real.log_pow]
    norm_num
  have hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ) := by
    have hov := robustSoliton_overhead_le hδ hδR (by norm_num [K, R] : R ≤ (K : ℝ))
    rw [hlogKR, hlogRδ] at hov
    have hK0 : (0 : ℝ) < (K : ℝ) := by norm_num [K]
    have hmul := mul_le_mul_of_nonneg_right hov hK0.le
    have hsimp : (1 + R / (K : ℝ) * (1 + 12 * Real.log 2 + 36 * Real.log 2)) * (K : ℝ) =
        (K : ℝ) + R * (1 + 48 * Real.log 2) := by
      field_simp [hK0.ne']
      ring
    rw [hsimp] at hmul
    dsimp [K, R, N] at hmul ⊢
    nlinarith
  exact ⟨hK, hδ, hδR, lt_robustSoliton_recovery hK hδ hδR (by
    rw [hlogRδ]
    linarith)
    (by
      rw [hlogRδ]
      dsimp [K, R]
      nlinarith)
    (by
      rw [hlogKδ]
      dsimp [K, R]
      nlinarith)
    (by
      rw [hlogRδ, hlogKδ]
      dsimp [R]
      nlinarith) hN⟩

end Cslib.Code.LTCodes
