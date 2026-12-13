/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.LocalGraph.Coloring
public import CslibFrontier.Computability.Distributed.LocalGraph.LinialColoring.CoverFree
public import CslibFrontier.Foundations.Data.Nat.LogStar
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.HalvingRecurrence
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linial's `O(Δ²)` Coloring and Kuhn–Wattenhofer `O(Δ log Δ + log* C)` `(Δ + 1)`-Coloring

Deterministic synchronous `LOCAL` vertex-coloring protocols (`BroadcastProtocol`) on finite simple
graphs `G : SimpleGraph V` of maximum degree `G.maxDegree ≤ Δ` from a proper initial coloring
`x : V → ℕ` bounded below `C` (`#7505`, steps after [Linial][Linial1992] and
[Kuhn and Wattenhofer][KuhnWattenhofer2006], §5, Theorem 5.1 & Corollary 5.2, pp. 12–13).

This module re-exports the one-round Bertrand-prime polynomial cover-free step
(`linialStepProtocol`) from
`CslibFrontier.Computability.Distributed.LocalGraph.LinialColoring.CoverFree` and builds:

1. **Iterated Linial `O(Δ²)` coloring (`linialColoring`):** running `linialRounds C`
   (`= 2 * Nat.logStar C + 4`) rounds of `linialStepColor` reduces any proper coloring `< C` to
   a proper coloring in `< max 1 (64 * Δ²)` colors (`linialColoring_isProperColoring`).
2. **Iterated Kuhn–Wattenhofer compression & `(Δ + 1)`-coloring (`kwDeltaPlusOneColoring`):**
   iterating `kwCompressProtocol` from
   `CslibFrontier/Computability/Distributed/LocalGraph/Coloring.lean`
   ([Kuhn and Wattenhofer][KuhnWattenhofer2006], §5, Theorem 5.1) halves the excess `m - (Δ + 1)`
   every `Δ + 1` rounds, reducing any proper `m`-coloring to `Δ + 1` colors in
   `(Δ + 1) * Nat.clog 2 (m - Δ)` rounds. Composing `linialColoring` with `kwCompress` yields a
   proper `Fin (Δ + 1)`-coloring in `O(Δ log Δ + log* C)` rounds
   (`kwDeltaPlusOneColoring_isProperColoring`, `kwDeltaPlusOneRounds_le`), as a step toward
   Corollary 5.2 of [Kuhn and Wattenhofer][KuhnWattenhofer2006] (`#7505`).

## Main definitions

* `Cslib.Distributed.LocalGraph.linialDeg`, `linialPrimeOf`, `linialNextPalette`, `linialEval`,
  `linialStepColor`, `linialStepProtocol`: one-round Bertrand-prime `ZMod p` polynomial cover-free
  color reduction protocol.
* `Cslib.Distributed.LocalGraph.linialRounds`, `KWColoringState`, `kwStep`, `linialColoring`:
  iterated `O(log* C)`-round `O(Δ²)`-coloring protocol.
* `Cslib.Distributed.LocalGraph.kwCompressRounds`, `kwPhaseRounds`, `kwDeltaPlusOneRounds`,
  `kwDeltaPlusOneColoring`: Kuhn–Wattenhofer `O(Δ log Δ + log* C)` `(Δ + 1)`-coloring protocol.

## Main results

* `Cslib.Distributed.LocalGraph.linialNextPalette_le`, `linialStepProtocol_run`: one-round palette
  shrinkage and properness of Linial's cover-free step.
* `Cslib.Distributed.LocalGraph.linialColoring_isProperColoring`: `2 * Nat.logStar C + 4`-round
  proper `O(Δ²)` coloring.
* `Cslib.Distributed.LocalGraph.kwDeltaPlusOneRounds_le`,
  `kwDeltaPlusOneColoring_isProperColoring`, `kwDeltaPlusOneGraphColoring`: explicit
  `O(Δ log Δ + log* C)` round bound, proper `Fin (Δ + 1)`-coloring correctness, and bundled
  `G.Coloring (Fin (Δ + 1))` constructor (steps toward `[KuhnWattenhofer2006]`, §5,
  Corollary 5.2, `#7505`).

## References

* [F. Kuhn and R. Wattenhofer, *On the complexity of distributed graph
  coloring*][KuhnWattenhofer2006], §5, Theorem 5.1 (`Coloring.lean`) & Corollary 5.2 (pp. 12–13)
* [N. Linial, *Locality in distributed graph algorithms*][Linial1992]
-/

public section

namespace Cslib.Distributed.LocalGraph

/-! ### Iterated Linial `O(log* C)` coloring down to `O(Δ²)` colors -/

private theorem linial_poly_step_bound {Δ m : ℕ} (hΔ : 1 ≤ Δ) (hm : (4 * Δ + 1) ^ 5 < m) :
    Nat.clog 2 ((linialNextPalette Δ)^[1] m) ≤
      2 * Nat.clog 2 (2 * Δ) + 2 * Nat.clog 2 (Nat.clog 2 m) := by
  rw [Function.iterate_one]
  have hpal := (linialNextPalette_le (m := m) hΔ).2 hm
  exact (Nat.clog_mono_right 2 hpal).trans (by nat_log)

private theorem two_step_clog_drop {Δ m : ℕ} (hΔ : 1 ≤ Δ)
    (hm₀ : (4 * Δ + 1) ^ 5 < m) (hm₁ : (4 * Δ + 1) ^ 5 < (linialNextPalette Δ)^[1] m)
    (hw : 2 * Nat.clog 2 (2 * Δ) + 4 ≤ Nat.clog 2 (Nat.clog 2 (Nat.clog 2 m))) :
    Nat.logStar ((linialNextPalette Δ)^[2] m) + 1 ≤ Nat.logStar m := by
  set u := Nat.clog 2 m
  set v := Nat.clog 2 u
  set w := Nat.clog 2 v
  set L := Nat.clog 2 (2 * Δ)
  have hL : 1 ≤ L := Nat.clog_pos one_lt_two (by omega)
  have hv_gt : 2 ^ (w - 1) < v := by
    refine Nat.pow_pred_clog_lt_self 2 ?_
    by_contra h
    have : w = 0 := Nat.clog_of_right_le_one (by omega) 2
    omega
  have h3w_lt_pow : ∀ k ≥ 5, 3 * k < 2 ^ (k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [Nat.add_sub_cancel, show k = k - 1 + 1 by omega, Nat.pow_succ]
      omega
  have h3w_v : 3 * w ≤ v := (h3w_lt_pow w (by omega)).le.trans hv_gt.le
  have hclog₁ : Nat.clog 2 (Nat.clog 2 ((linialNextPalette Δ)^[1] m)) ≤ 2 + w := by
    have h1 := linial_poly_step_bound (m := m) hΔ hm₀
    have hw_le_v : w ≤ v := Nat.clog_le_self 2 v
    have h3v : Nat.clog 2 ((linialNextPalette Δ)^[1] m) ≤ 2 ^ (2 + w) := by
      calc Nat.clog 2 ((linialNextPalette Δ)^[1] m)
        _ ≤ 2 * L + 2 * v := h1
        _ ≤ 3 * v := by
            dsimp only [u, v, w, L] at h3w_v hw hw_le_v ⊢
            omega
        _ ≤ 4 * 2 ^ w := Nat.mul_le_mul (by decide) (Nat.le_pow_clog one_lt_two v)
        _ = 2 ^ (2 + w) := by rw [Nat.pow_add]
    exact (Nat.clog_mono_right 2 h3v).trans (by nat_log)
  have hu₂ : Nat.clog 2 ((linialNextPalette Δ)^[2] m) ≤ v := by
    have h2 := linial_poly_step_bound hΔ hm₁
    rw [← Function.iterate_add_apply (linialNextPalette Δ) 1 1 m, show 1 + 1 = 2 by rfl] at h2
    dsimp only [u, v, w, L] at h2 hclog₁ h3w_v hw ⊢
    omega
  have hm2 : 2 ≤ m := Nat.lt_of_le_of_lt (Nat.one_le_pow 5 _ (by omega)) hm₀
  have hu2 : 2 ≤ u := by
    refine (Nat.lt_clog_iff_pow_lt one_lt_two).2 ?_
    have : 5 ^ 5 ≤ (4 * Δ + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    omega
  have hm_eq : Nat.logStar m = Nat.logStar v + 2 := by
    rw [Nat.logStar_of_two_le hm2, Nat.logStar_of_two_le hu2]
  by_cases hf2 : (linialNextPalette Δ)^[2] m ≤ 1
  · exact (Nat.logStar_of_le_one hf2).symm ▸ hm_eq.symm ▸ (by omega)
  · rw [Nat.logStar_of_two_le (by omega), hm_eq]
    have hmono := Nat.logStar_mono hu₂
    dsimp only [v] at hmono ⊢
    omega

private theorem sixtyFour_mul_sq_le {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    64 * Δ ^ 2 ≤ (4 * Δ + 1) ^ 5 := by
  have h1 : 64 * Δ ^ 2 ≤ 1024 * Δ ^ 5 := by nlinarith [Nat.one_le_pow 3 Δ hΔ]
  have h2 : (4 * Δ) ^ 5 ≤ (4 * Δ + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  linarith [show 1024 * Δ ^ 5 = (4 * Δ) ^ 5 by ring]

private theorem iterate_linialNextPalette_le_of_le {Δ m : ℕ} (hΔ : 1 ≤ Δ)
    (hm : m ≤ (4 * Δ + 1) ^ 5) :
    ∀ t, (linialNextPalette Δ)^[t + 1] m ≤ 64 * Δ ^ 2 := by
  have h64 := sixtyFour_mul_sq_le hΔ
  intro t
  induction t generalizing m with
  | zero => exact (linialNextPalette_le (m := m) hΔ).1 hm
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((linialNextPalette_le (m := m) hΔ).1 hm |>.trans h64)

private theorem tail_linialNextPalette_le {Δ m : ℕ} (hΔ : 1 ≤ Δ)
    (hw : Nat.clog 2 (Nat.clog 2 (Nat.clog 2 m)) < 2 * Nat.clog 2 (2 * Δ) + 4) :
    (linialNextPalette Δ)^[4] m ≤ 64 * Δ ^ 2 := by
  set M₀ := (4 * Δ + 1) ^ 5
  set B := 2 * Δ
  set L := Nat.clog 2 B
  by_cases hm₀ : m ≤ M₀
  · exact iterate_linialNextPalette_le_of_le hΔ hm₀ 3
  · by_cases hm₁ : (linialNextPalette Δ)^[1] m ≤ M₀
    · exact iterate_linialNextPalette_le_of_le hΔ hm₁ 2
    · by_cases hm₂ : (linialNextPalette Δ)^[2] m ≤ M₀
      · exact iterate_linialNextPalette_le_of_le hΔ hm₂ 1
      · have hB2 : 2 ≤ B := by omega
        have hv1 : Nat.clog 2 (Nat.clog 2 m) ≤ 2 ^ (2 * L + 3) :=
          (Nat.clog_le_iff_le_pow one_lt_two).1 (by omega)
        have hclog₁ : Nat.clog 2 (Nat.clog 2 ((linialNextPalette Δ)^[1] m)) ≤ 5 + 2 * L := by
          have h1 := linial_poly_step_bound hΔ (not_le.1 hm₀)
          have hL2 : 2 * L ≤ 2 ^ (2 * L + 4) := by
            refine (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le).trans ?_
            rw [← Nat.pow_succ']
            exact Nat.pow_le_pow_right Nat.two_pos (by omega)
          have hpow5 : Nat.clog 2 ((linialNextPalette Δ)^[1] m) ≤ 2 ^ (5 + 2 * L) := by
            rw [show 5 + 2 * L = (2 * L + 4) + 1 by omega, Nat.pow_succ]
            have h2v : 2 * Nat.clog 2 (Nat.clog 2 m) ≤ 2 ^ (2 * L + 4) := by
              rw [show 2 * L + 4 = (2 * L + 3) + 1 by omega, Nat.pow_succ']
              omega
            dsimp only [B, L] at h1 hL2 h2v ⊢
            omega
          exact (Nat.clog_mono_right 2 hpow5).trans (by nat_log)
        have hu₂ : Nat.clog 2 ((linialNextPalette Δ)^[2] m) ≤ 14 + 6 * B := by
          have h2 := linial_poly_step_bound hΔ (not_le.1 hm₁)
          rw [← Function.iterate_add_apply (linialNextPalette Δ) 1 1 m,
            show 1 + 1 = 2 by rfl] at h2
          have hL_le_B : L ≤ B := Nat.clog_le_self 2 B
          dsimp only [B, L] at h2 hclog₁ hL_le_B ⊢
          omega
        have hpoly : (B * (14 + 6 * B)) ^ 2 ≤ (2 * B + 1) ^ 5 := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hB2
          rw [hk]
          have hid : ((k + 2) * (14 + 6 * (k + 2))) ^ 2 +
              (32 * k ^ 5 + 364 * k ^ 4 + 1544 * k ^ 3 + 2932 * k ^ 2 + 2298 * k + 421) =
              (2 * (k + 2) + 1) ^ 5 := by ring
          omega
        have hm₃ : (linialNextPalette Δ)^[3] m ≤ M₀ := by
          have hpal₃ := (linialNextPalette_le (m := (linialNextPalette Δ)^[2] m) hΔ).2
            (not_le.1 hm₂)
          rw [← Function.iterate_succ_apply' (linialNextPalette Δ) 2 m] at hpal₃
          refine hpal₃.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left B hu₂) 2).trans
            (hpoly.trans_eq ?_))
          dsimp only [B, M₀]
          ring_nf
        exact iterate_linialNextPalette_le_of_le hΔ hm₃ 0

private theorem iterate_linialNextPalette_le {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∀ k m, Nat.logStar m ≤ k → (linialNextPalette Δ)^[2 * k + 4] m ≤ 64 * Δ ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm1 : m ≤ 1 := by
      by_contra h
      rw [Nat.logStar_of_two_le (by omega)] at hm
      omega
    have hM₀ : 1 ≤ (4 * Δ + 1) ^ 5 := Nat.one_le_pow 5 _ (by omega)
    exact iterate_linialNextPalette_le_of_le hΔ (hm1.trans hM₀) 3
  | succ k ih =>
    intro m hm
    set M₀ := (4 * Δ + 1) ^ 5
    by_cases hm₀ : m ≤ M₀
    · exact iterate_linialNextPalette_le_of_le hΔ hm₀ (2 * (k + 1) + 3)
    · by_cases hw : Nat.clog 2 (Nat.clog 2 (Nat.clog 2 m)) < 2 * Nat.clog 2 (2 * Δ) + 4
      · have h4 := tail_linialNextPalette_le hΔ hw
        have h64 := sixtyFour_mul_sq_le hΔ
        rw [show 2 * (k + 1) + 4 = (2 * k + 1 + 1) + 4 by omega, Function.iterate_add_apply]
        exact iterate_linialNextPalette_le_of_le hΔ (h4.trans h64) (2 * k + 1)
      · by_cases hm₁ : (linialNextPalette Δ)^[1] m ≤ M₀
        · rw [show 2 * (k + 1) + 4 = (2 * k + 5) + 1 by omega, Function.iterate_add_apply]
          exact iterate_linialNextPalette_le_of_le hΔ hm₁ (2 * k + 4)
        · have hdrop := two_step_clog_drop hΔ (not_le.1 hm₀) (not_le.1 hm₁) (not_lt.1 hw)
          rw [show 2 * (k + 1) + 4 = (2 * k + 4) + 2 by omega, Function.iterate_add_apply]
          exact ih ((linialNextPalette Δ)^[2] m) (by omega)

/-- Round count for iterated Linial coloring from identifiers below `C`: `2 * Nat.logStar C + 4`
(`O(log* C)`). -/
@[expose] def linialRounds (C : ℕ) : ℕ :=
  2 * Nat.logStar C + 4

/-! ### Kuhn–Wattenhofer iterated palette compression and `(Δ + 1)`-coloring -/

/-- Round count for iterating `kwCompressProtocol Δ` from `m` colors down to `Δ + 1` colors:
`(Δ + 1) * Nat.clog 2 (m - Δ)` (`O(Δ log (m - Δ))`). -/
@[expose] def kwCompressRounds (Δ m : ℕ) : ℕ :=
  (Δ + 1) * Nat.clog 2 (m - Δ)

/-- Phase-2 Kuhn–Wattenhofer round count starting from Linial's `≤ max 1 (64 * Δ²)` palette: `0`
when `Δ = 0`, and `kwCompressRounds Δ (64 * Δ ^ 2)` (`O(Δ log Δ)`) when `1 ≤ Δ`. -/
@[expose] def kwPhaseRounds (Δ : ℕ) : ℕ :=
  if Δ = 0 then 0 else kwCompressRounds Δ (64 * Δ ^ 2)

/-- Total round count of `kwDeltaPlusOneColoring Δ C`: `linialRounds C + kwPhaseRounds Δ`
(`O(Δ log Δ + log* C)`). -/
@[expose] def kwDeltaPlusOneRounds (Δ C : ℕ) : ℕ :=
  linialRounds C + kwPhaseRounds Δ

/-- Explicit `O(Δ log Δ + log* C)` round bound for `kwDeltaPlusOneColoring Δ C`:
`kwDeltaPlusOneRounds Δ C ≤ (Δ + 1) * (2 * Nat.clog 2 (Δ + 1) + 6) + 2 * Nat.logStar C + 4`. -/
theorem kwDeltaPlusOneRounds_le (Δ C : ℕ) :
    kwDeltaPlusOneRounds Δ C ≤
      (Δ + 1) * (2 * Nat.clog 2 (Δ + 1) + 6) + 2 * Nat.logStar C + 4 := by
  unfold kwDeltaPlusOneRounds linialRounds kwPhaseRounds kwCompressRounds
  split_ifs with h0
  · omega
  · have hclog : Nat.clog 2 (64 * Δ ^ 2 - Δ) ≤ 2 * Nat.clog 2 (Δ + 1) + 6 := by
      have hsq : 64 * Δ ^ 2 - Δ ≤ 64 * (Δ + 1) ^ 2 :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (Nat.le_succ Δ) 2))
      exact (Nat.clog_mono_right 2 hsq).trans (by nat_log)
    have hmul := Nat.mul_le_mul_left (Δ + 1) hclog
    omega

private theorem kwBound_sub_eq (Δ m : ℕ) :
    kwBound Δ m - (Δ + 1) = ((m - (Δ + 1)) * (Δ + 1)) / (Δ + 2) := by
  unfold kwBound
  by_cases hm : m ≤ Δ + 1
  · have hle : (m * (Δ + 1) + (Δ + 1)) / (Δ + 2) ≤ Δ + 1 := by
      refine Nat.div_le_of_le_mul ?_
      calc m * (Δ + 1) + (Δ + 1) ≤ (Δ + 1) * (Δ + 1) + (Δ + 1) := by nlinarith
        _ = (Δ + 2) * (Δ + 1) := by ring
    simp only [Nat.sub_eq_zero_of_le hm, Nat.sub_eq_zero_of_le hle, Nat.zero_mul, Nat.zero_div]
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (not_le.1 hm))
    rw [show Δ + 1 + e - (Δ + 1) = e by omega]
    have hnum : (Δ + 1 + e) * (Δ + 1) + (Δ + 1) = e * (Δ + 1) + (Δ + 1) * (Δ + 2) := by ring
    rw [hnum, Nat.add_mul_div_right _ _ (by omega : 0 < Δ + 2), Nat.add_sub_cancel_right]

private theorem two_mul_pow_le_succ_pow (Δ : ℕ) :
    2 * (Δ + 1) ^ (Δ + 1) ≤ (Δ + 2) ^ (Δ + 1) := by
  have h := pow_add_mul_le_add_pow (a := Δ + 1) (b := 1) (Nat.zero_le _) (Nat.zero_le _) (Δ + 1)
  simp only [Nat.add_sub_cancel, Nat.cast_id, mul_one, ← Nat.pow_succ', Nat.succ_eq_add_one,
    ← two_mul] at h
  exact h

private theorem kwBound_iterate_half (Δ m : ℕ) :
    2 * ((kwBound Δ)^[Δ + 1] m - (Δ + 1)) ≤ m - (Δ + 1) := by
  have hstep : ∀ t, ((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 2) ^ t ≤
      (m - (Δ + 1)) * (Δ + 1) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', kwBound_sub_eq]
      have hdiv : (((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 1)) / (Δ + 2) * (Δ + 2) ≤
          ((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 1) := Nat.div_mul_le_self _ _
      calc (((((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 1)) / (Δ + 2)) * (Δ + 2) ^ (t + 1))
        _ = ((((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 1)) / (Δ + 2) * (Δ + 2)) * (Δ + 2) ^ t := by
            rw [Nat.pow_succ', Nat.mul_assoc]
        _ ≤ (((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 1)) * (Δ + 2) ^ t :=
            Nat.mul_le_mul_right _ hdiv
        _ = (((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 2) ^ t) * (Δ + 1) := by ring
        _ ≤ ((m - (Δ + 1)) * (Δ + 1) ^ t) * (Δ + 1) := Nat.mul_le_mul_right _ ih
        _ = (m - (Δ + 1)) * (Δ + 1) ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
  have hle := hstep (Δ + 1)
  have h2 := Nat.mul_le_mul_left (((kwBound Δ)^[Δ + 1] m - (Δ + 1))) (two_mul_pow_le_succ_pow Δ)
  have hpos : 0 < (Δ + 1) ^ (Δ + 1) := Nat.pow_pos (Nat.succ_pos Δ)
  exact Nat.le_of_mul_le_mul_right (by linarith) hpos

private theorem kwBound_iterate_le {Δ m : ℕ} :
    (kwBound Δ)^[kwCompressRounds Δ m] m ≤ Δ + 1 := by
  unfold kwCompressRounds
  set s := Nat.clog 2 (m - Δ)
  have hle : 2 ^ s * ((kwBound Δ)^[(Δ + 1) * s] m - (Δ + 1)) ≤ m - (Δ + 1) := by
    rw [Nat.mul_comm (Δ + 1) s]
    simpa using Nat.pow_mul_le_of_step (C := fun t => (kwBound Δ)^[t * (Δ + 1)] m - (Δ + 1))
      (fun k => by
        rw [Nat.add_one_mul k (Δ + 1), Nat.add_comm (k * (Δ + 1)), Function.iterate_add_apply]
        exact kwBound_iterate_half Δ _) s
  have hpow : m - Δ ≤ 2 ^ s := Nat.le_pow_clog one_lt_two (m - Δ)
  have h2pos : 0 < 2 ^ s := Nat.pow_pos Nat.two_pos
  have hlt_pow : m - (Δ + 1) < 2 ^ s := by omega
  have hzero := Nat.lt_of_mul_lt_mul_left (c := 1) (hle.trans_lt (by rwa [Nat.mul_one]))
  omega

/-- Local state for both `linialColoring` and `kwDeltaPlusOneColoring`: pairs the node's current
color with the common global palette upper bound `palette` (updated identically at all nodes). -/
structure KWColoringState where
  /-- Current proper color (initialized to the vertex's initial color). -/
  color : ℕ
  /-- Common global upper bound on all nodes' colors. -/
  palette : ℕ
  deriving @[expose] DecidableEq

/-- Combined step function for `linialColoring` (`useKW = false`) and `kwDeltaPlusOneColoring`
(`useKW = true`). -/
@[expose] def kwStep (useKW : Bool) (Δ C r : ℕ) (s : KWColoringState)
    (msgs : Multiset KWColoringState) : KWColoringState :=
  let T₁ := linialRounds C
  if r < T₁ then
    { color := linialStepColor Δ s.palette s.color (msgs.map KWColoringState.color).toFinset
      palette := linialNextPalette Δ s.palette }
  else if useKW ∧ r < T₁ + kwPhaseRounds Δ then
    { color := kwCompress Δ s.palette s.color (msgs.map KWColoringState.color).toFinset
      palette := kwBound Δ s.palette }
  else
    s

/-- Iterated Linial `O(log* C)`-round `O(Δ²)`-coloring protocol (`BroadcastProtocol`) from
a proper initial coloring below `C` on graphs of maximum degree `≤ Δ`. -/
@[expose] def linialColoring (Δ C : ℕ) :
    BroadcastProtocol ℕ KWColoringState KWColoringState ℕ :=
  BroadcastProtocol.fullInfo
    (fun uid => { color := uid, palette := C })
    (kwStep false Δ C)
    KWColoringState.color

/-- Kuhn–Wattenhofer `O(Δ log Δ + log* C)`-round `(Δ + 1)`-coloring protocol (`BroadcastProtocol`,
[Kuhn and Wattenhofer][KuhnWattenhofer2006], §5, Corollary 5.2, pp. 12–13). -/
@[expose] def kwDeltaPlusOneColoring (Δ C : ℕ) :
    BroadcastProtocol ℕ KWColoringState KWColoringState (Fin (Δ + 1)) :=
  (BroadcastProtocol.fullInfo
    (fun uid => { color := uid, palette := C })
    (kwStep true Δ C)
    KWColoringState.color).mapOutput fun c => Fin.clamp c Δ

section Correctness

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev kwRawProto (useKW : Bool) (Δ C : ℕ) :
    BroadcastProtocol ℕ KWColoringState KWColoringState ℕ :=
  BroadcastProtocol.fullInfo
    (fun uid => { color := uid, palette := C })
    (kwStep useKW Δ C)
    KWColoringState.color

private abbrev kwRawRounds (useKW : Bool) (Δ C : ℕ) : ℕ :=
  if useKW then kwDeltaPlusOneRounds Δ C else linialRounds C

private theorem state_phase1 {useKW : Bool} {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hC : ∀ u, x u < C) :
    ∀ r ≤ linialRounds C,
      (∀ u, ((kwRawProto useKW Δ C).state G x r u).palette = (linialNextPalette Δ)^[r] C) ∧
      (∀ u v, G.Adj u v →
        ((kwRawProto useKW Δ C).state G x r u).color ≠
          ((kwRawProto useKW Δ C).state G x r v).color) ∧
      ∀ u, ((kwRawProto useKW Δ C).state G x r u).color < (linialNextPalette Δ)^[r] C := by
  intro r hr
  induction r with
  | zero =>
    exact ⟨fun _ => rfl, hx, hC⟩
  | succ r ih =>
    obtain ⟨ih_pal, ih_prop, ih_lt⟩ := ih (Nat.le_of_succ_le hr)
    have hr_lt : r < linialRounds C := hr
    have hst (w : V) : (kwRawProto useKW Δ C).state G x (r + 1) w =
        { color := linialStepColor Δ ((linialNextPalette Δ)^[r] C)
            ((kwRawProto useKW Δ C).state G x r w).color
            ((G.neighborFinset w).image fun z => ((kwRawProto useKW Δ C).state G x r z).color)
          palette := linialNextPalette Δ ((linialNextPalette Δ)^[r] C) } := by
      change kwStep useKW Δ C r ((kwRawProto useKW Δ C).state G x r w)
          ((G.neighborFinset w).val.map ((kwRawProto useKW Δ C).state G x r)) = _
      dsimp only [kwStep]
      simp only [hr_lt, ↓reduceIte, ih_pal w, Multiset.map_map, Function.comp_def]
      rfl
    have hstep := linialStepProtocol_run G hΔ ih_prop ih_lt
    exact ⟨fun u => (hst u).symm ▸ Function.iterate_succ_apply' (linialNextPalette Δ) r C ▸ rfl,
      fun u v huv => (hst u).symm ▸ (hst v).symm ▸ hstep.1 u v huv,
      fun u => (hst u).symm ▸ Function.iterate_succ_apply' (linialNextPalette Δ) r C ▸ hstep.2 u⟩

private theorem state_phase1_bound {useKW : Bool} {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hC : ∀ u, x u < C) :
    (∀ u, ((kwRawProto useKW Δ C).state G x (linialRounds C) u).palette =
      (linialNextPalette Δ)^[linialRounds C] C) ∧
    (∀ u v, G.Adj u v →
      ((kwRawProto useKW Δ C).state G x (linialRounds C) u).color ≠
        ((kwRawProto useKW Δ C).state G x (linialRounds C) v).color) ∧
    (∀ u, ((kwRawProto useKW Δ C).state G x (linialRounds C) u).color <
      max 1 (64 * Δ ^ 2)) ∧
    ((linialNextPalette Δ)^[linialRounds C] C ≤ max 1 (64 * Δ ^ 2)) := by
  obtain ⟨hpal, hprop, hlt⟩ := state_phase1 G (useKW := useKW) hΔ hx hC (linialRounds C) le_rfl
  have hbound : (linialNextPalette Δ)^[linialRounds C] C ≤ max 1 (64 * Δ ^ 2) := by
    by_cases hΔ0 : Δ = 0
    · subst hΔ0
      rw [linialRounds, show 2 * Nat.logStar C + 4 = (2 * Nat.logStar C + 3) + 1 by omega,
        Function.iterate_succ_apply']
      simp only [linialNextPalette, linialPrimeOf, ↓reduceIte, one_pow, le_max_iff, le_refl,
        true_or]
    · have hΔ1 : 1 ≤ Δ := Nat.pos_of_ne_zero hΔ0
      exact (iterate_linialNextPalette_le hΔ1 (Nat.logStar C) C le_rfl).trans (le_max_right _ _)
  exact ⟨hpal, hprop, fun u => (hlt u).trans_le hbound, hbound⟩

private theorem kwRawProto_state_add (useKW : Bool) (Δ C : ℕ) (x : V → ℕ) (t : ℕ) (u : V) :
    (kwRawProto useKW Δ C).state G x (kwRawRounds useKW Δ C + t) u =
      (kwRawProto useKW Δ C).state G x (kwRawRounds useKW Δ C) u := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    have h1 : ¬ kwRawRounds useKW Δ C + t < linialRounds C := by
      cases useKW
      · simp [kwRawRounds]
      · simp [kwRawRounds, kwDeltaPlusOneRounds]
        omega
    have h2 : ¬ (useKW = true ∧ kwRawRounds useKW Δ C + t < linialRounds C + kwPhaseRounds Δ) := by
      cases useKW
      · simp
      · simp [kwRawRounds, kwDeltaPlusOneRounds]
    rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
    change kwStep useKW Δ C (kwRawRounds useKW Δ C + t) _ _ = _
    dsimp only [kwStep]
    simp only [h1, h2, ↓reduceIte]
    exact ih u

/-- Step towards `#7505` (not the cited endpoint, after [Linial][Linial1992]): after
`r ≥ linialRounds C = 2 * Nat.logStar C + 4` rounds on a finite simple graph `G` with
`G.maxDegree ≤ Δ` and a proper initial coloring `x : V → ℕ` below `C`, `linialColoring Δ C`
outputs a proper coloring with every color strictly below `max 1 (64 * Δ²)` (`O(Δ²)`). -/
theorem linialColoring_isProperColoring {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hC : ∀ u, x u < C)
    {r : ℕ} (hr : linialRounds C ≤ r) :
    (∀ u v, G.Adj u v → (linialColoring Δ C).run G x r u ≠
      (linialColoring Δ C).run G x r v) ∧
      ∀ u, (linialColoring Δ C).run G x r u < max 1 (64 * Δ ^ 2) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨_, hprop, hlt, _⟩ := state_phase1_bound G (useKW := false) hΔ hx hC
  refine ⟨fun u v huv => ?_, fun u => ?_⟩
  · change ((kwRawProto false Δ C).state G x (kwRawRounds false Δ C + t) u).color ≠
      ((kwRawProto false Δ C).state G x (kwRawRounds false Δ C + t) v).color
    rw [kwRawProto_state_add G false Δ C x t u, kwRawProto_state_add G false Δ C x t v]
    exact hprop u v huv
  · change ((kwRawProto false Δ C).state G x (kwRawRounds false Δ C + t) u).color <
      max 1 (64 * Δ ^ 2)
    rw [kwRawProto_state_add G false Δ C x t u]
    exact hlt u

private theorem state_phase2 {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hC : ∀ u, x u < C) :
    let M₁ := (linialNextPalette Δ)^[linialRounds C] C
    ∀ t ≤ kwPhaseRounds Δ,
      (∀ u, ((kwRawProto true Δ C).state G x (linialRounds C + t) u).palette =
        (kwBound Δ)^[t] M₁) ∧
      (∀ u v, G.Adj u v →
        ((kwRawProto true Δ C).state G x (linialRounds C + t) u).color ≠
          ((kwRawProto true Δ C).state G x (linialRounds C + t) v).color) ∧
      ∀ u, ((kwRawProto true Δ C).state G x (linialRounds C + t) u).color <
        (kwBound Δ)^[t] M₁ := by
  intro M₁ t ht
  obtain ⟨hpal₁, hprop₁, hlt₁⟩ :=
    state_phase1 G (useKW := true) hΔ hx hC (linialRounds C) le_rfl
  induction t with
  | zero => exact ⟨hpal₁, hprop₁, hlt₁⟩
  | succ t ih =>
    obtain ⟨ih_pal, ih_prop, ih_lt⟩ := ih (Nat.le_of_succ_le ht)
    have ht_lt : t < kwPhaseRounds Δ := ht
    have hnlt₁ : ¬ linialRounds C + t < linialRounds C := by omega
    have hlt₂ : linialRounds C + t < linialRounds C + kwPhaseRounds Δ := by omega
    let c := fun z => ((kwRawProto true Δ C).state G x (linialRounds C + t) z).color
    have hst (w : V) : (kwRawProto true Δ C).state G x (linialRounds C + (t + 1)) w =
        { color := (kwCompressProtocol Δ ((kwBound Δ)^[t] M₁)).run G c 1 w
          palette := kwBound Δ ((kwBound Δ)^[t] M₁) } := by
      rw [← Nat.add_assoc]
      change kwStep true Δ C (linialRounds C + t)
          ((kwRawProto true Δ C).state G x (linialRounds C + t) w)
          ((G.neighborFinset w).val.map
            ((kwRawProto true Δ C).state G x (linialRounds C + t))) = _
      dsimp only [kwStep]
      simp only [hnlt₁, hlt₂, and_self, ↓reduceIte, ih_pal w, Multiset.map_map]
      rfl
    have hkw := kwCompressProtocol_run G hΔ ih_prop ih_lt
    exact ⟨fun u => (hst u).symm ▸ Function.iterate_succ_apply' (kwBound Δ) t M₁ ▸ rfl,
      fun u v huv => (hst u).symm ▸ (hst v).symm ▸ hkw.1 u v huv,
      fun u => (hst u).symm ▸ Function.iterate_succ_apply' (kwBound Δ) t M₁ ▸ hkw.2 u⟩

/-- Step towards `#7505` (not the cited endpoint, after [Kuhn and Wattenhofer][KuhnWattenhofer2006],
§5, Corollary 5.2, pp. 12–13): on any finite simple graph `G` with `G.maxDegree ≤ Δ` and a proper
initial coloring `x : V → ℕ` bounded below `C`, `kwDeltaPlusOneColoring Δ C` outputs a proper
`Fin (Δ + 1)`-coloring (`G.IsProperColoring`) in every round `r ≥ kwDeltaPlusOneRounds Δ C`
(`≤ (Δ + 1) * (2 * Nat.clog 2 (Δ + 1) + 6) + 2 * Nat.logStar C + 4`). -/
theorem kwDeltaPlusOneColoring_isProperColoring {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hC : ∀ u, x u < C)
    {r : ℕ} (hr : kwDeltaPlusOneRounds Δ C ≤ r) :
    G.IsProperColoring ((kwDeltaPlusOneColoring Δ C).run G x r) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨_, _, _, hM₁⟩ := state_phase1_bound G (useKW := true) hΔ hx hC
  obtain ⟨_, hprop₂, hlt₂⟩ := state_phase2 G hΔ hx hC (kwPhaseRounds Δ) le_rfl
  have hlt : ∀ u, ((kwRawProto true Δ C).state G x (kwDeltaPlusOneRounds Δ C) u).color <
      Δ + 1 := by
    intro u
    change ((kwRawProto true Δ C).state G x (linialRounds C + kwPhaseRounds Δ) u).color < Δ + 1
    by_cases hΔ0 : Δ = 0
    · subst hΔ0
      simpa only [kwPhaseRounds, ↓reduceIte, Function.iterate_zero_apply] using
        (hlt₂ u).trans_le (hM₁.trans_eq (by decide))
    · have hk_mono : Monotone (kwBound Δ) := fun a b hab =>
        Nat.div_le_div_right (by nlinarith)
      have hM₁' : (linialNextPalette Δ)^[linialRounds C] C ≤ 64 * Δ ^ 2 :=
        (max_eq_right (show 1 ≤ 64 * Δ ^ 2 by nlinarith [Nat.pos_of_ne_zero hΔ0])).subst hM₁
      have hkw : (kwBound Δ)^[kwPhaseRounds Δ] (64 * Δ ^ 2) ≤ Δ + 1 := by
        simp only [kwPhaseRounds, hΔ0, ↓reduceIte]
        exact kwBound_iterate_le
      exact (hlt₂ u).trans_le ((hk_mono.iterate (kwPhaseRounds Δ) hM₁').trans hkw)
  refine (G.isProperColoring_iff).2 fun u v huv heq => ?_
  have hrun_eq (w : V) :
      ((kwDeltaPlusOneColoring Δ C).run G x (kwDeltaPlusOneRounds Δ C + t) w).val =
        ((kwRawProto true Δ C).state G x (kwDeltaPlusOneRounds Δ C) w).color := by
    rw [kwDeltaPlusOneColoring, BroadcastProtocol.mapOutput_run]
    change (Fin.clamp ((kwRawProto true Δ C).run G x (kwDeltaPlusOneRounds Δ C + t) w) Δ).val = _
    rw [BroadcastProtocol.run, show kwDeltaPlusOneRounds Δ C = kwRawRounds true Δ C from rfl,
      kwRawProto_state_add, Fin.val_clamp]
    dsimp only [kwRawProto, BroadcastProtocol.fullInfo]
    exact Nat.min_eq_left (Nat.le_of_lt_succ (hlt w))
  have hval := congrArg Fin.val heq
  rw [hrun_eq u, hrun_eq v] at hval
  exact hprop₂ u v huv hval

/-- Step towards `#7505` (not the cited endpoint, after [Kuhn and Wattenhofer][KuhnWattenhofer2006],
§5, Corollary 5.2, pp. 12–13): construct a `SimpleGraph.Coloring` directly from
`kwDeltaPlusOneColoring Δ C` after `r ≥ kwDeltaPlusOneRounds Δ C` synchronous `LOCAL` rounds. -/
@[expose] def kwDeltaPlusOneGraphColoring {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hC : ∀ u, x u < C)
    {r : ℕ} (hr : kwDeltaPlusOneRounds Δ C ≤ r) :
    G.Coloring (Fin (Δ + 1)) :=
  SimpleGraph.Coloring.mk ((kwDeltaPlusOneColoring Δ C).run G x r) fun {_ _} huv =>
    (SimpleGraph.isProperColoring_iff G).1
      (kwDeltaPlusOneColoring_isProperColoring G hΔ hx hC hr) _ _ huv

end Correctness

end Cslib.Distributed.LocalGraph
