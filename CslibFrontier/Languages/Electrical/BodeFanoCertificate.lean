/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.BodeFano
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.RationalExpLog

/-!
# Bode–Fano impossibility certificates

Kernel-checkable negative certificates for broadband matching (#11354, milestone 3). From rational
data they prove that **no** positive-real rest of the circuit (a rational-coefficient admittance
`Y : Immittance`, or impedance `Z : Immittance` for the series load) gives the load a reflection
coefficient `ρ` that meets a specification across the denominator-nonzero frequencies of a band
`[f₁, f₂] ⊆ [0, ∞)` in hertz. A lossless matching network in front of a resistive source is meant
to be such a rest of the circuit, and then `|ρ|` is the reflection seen at the source; both links
are #11354 milestone 1 and are not proved here.

In hertz the factor `π` cancels: `(2πf₂ - 2πf₁) log x ≤ π / (RC)` becomes
`2 (f₂ - f₁) R C log x ≤ 1`, so no rational bound on `π` is needed. Guarding the band specification
with nonvanishing denominator ensures the negated conclusion rules out even unreduced immittance
representations with removable imaginary-axis singularities. When a check returns `false` it proves
nothing.

## Main definitions

* `Cslib.Electrical.Immittance.bodeFanoImpossible`: checks `0 < R`, `0 < C`, `0 ≤ f₁ ≤ f₂`,
  `0 < x`, `Real.logLowerOk D r x ℓ` (`ℓ ≤ log x`), and `1 < 2 (f₂ - f₁) R C ℓ` for a parallel
  `R–C` load against `|ρ| ≤ 1 / x`.
* `Cslib.Electrical.Immittance.bodeFanoImpossibleDB`: extends `bodeFanoImpossible` with
  `dbLe (x * x) L` (`x² ≤ 10 ^ (L / 10)`) for a return-loss specification `|ρ|² ≤ 10 ^ (-L / 10)`
  of at least `L` dB.
* `Cslib.Electrical.Immittance.bodeFanoImpossibleRL`: dual check for a series `R–L` load, with
  `R < 2 (f₂ - f₁) L ℓ`.

## Main results

* `Cslib.Electrical.Immittance.not_forall_norm_le_of_bodeFanoImpossible`: soundness of
  `bodeFanoImpossible` for parallel `R–C` loads.
* `Cslib.Electrical.Immittance.not_forall_returnLossDB_of_bodeFanoImpossibleDB`: soundness of
  `bodeFanoImpossibleDB` for decibel return-loss specifications.
* `Cslib.Electrical.Immittance.not_forall_norm_le_of_bodeFanoImpossibleRL`: soundness of
  `bodeFanoImpossibleRL` for series `R–L` loads.
-/

public section

open Real Set Polynomial Cslib.LinearAlgebra
open Complex (I)

namespace Cslib.Electrical

namespace Immittance

/-- The Bode–Fano certificate for a parallel `R–C` load and the specification `|ρ| ≤ 1 / x` on
the band `[f₁, f₂]` (in hertz). `ℓ` is a rational lower bound on `log x`, checked by
`Real.logLowerOk D r`. -/
@[expose] def bodeFanoImpossible (R C f₁ f₂ x ℓ : ℚ) (D r : ℕ) : Bool :=
  decide (0 < R) && decide (0 < C) && decide (0 ≤ f₁) && decide (f₁ ≤ f₂) && decide (0 < x) &&
    Real.logLowerOk D r x ℓ && decide (1 < 2 * (f₂ - f₁) * R * C * ℓ)

/-- From `ℓ ≤ log x` and a band inequality `k log x ≤ b` with `k ≥ 0`, contradict `b < k ℓ`. -/
private theorem band_contra {k b ℓ x : ℝ} (hk : 0 ≤ k) (hℓ : ℓ ≤ Real.log x) (hbk : b < k * ℓ)
    (hb : k * Real.log x ≤ b) : False := by
  nlinarith [mul_le_mul_of_nonneg_left hℓ hk]

/-- **Soundness of `bodeFanoImpossible`.** If the check passes, then for every positive-real
rational-coefficient admittance `Y : Immittance` of the rest of the circuit, the reflection
coefficient `ρ = (R - Z) / (R + Z)` with `Z = 1 / (sC + Y(s))` exceeds `1 / x` in modulus at some
frequency `f ∈ [f₁, f₂]` where the denominator of `Y` does not vanish. -/
theorem not_forall_norm_le_of_bodeFanoImpossible {R C f₁ f₂ x ℓ : ℚ} {D r : ℕ}
    (h : bodeFanoImpossible R C f₁ f₂ x ℓ D r = true) {Y : Immittance} (hY : Y.PositiveReal) :
    ¬ ∀ f ∈ Icc (f₁ : ℝ) f₂, aeval (((2 * π * f : ℝ) : ℂ) * I) (ofCoeffList Y.den) ≠ 0 →
      ‖((R : ℂ) - ((((2 * π * f : ℝ) : ℂ) * I) * (C : ℝ)
        + Y.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹)
        / ((R : ℂ) + ((((2 * π * f : ℝ) : ℂ) * I) * (C : ℝ)
          + Y.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹)‖ ≤ 1 / (x : ℝ) := by
  simp only [bodeFanoImpossible, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hR, hC⟩, h₀⟩, h₁₂⟩, hx⟩, hlog⟩, hk⟩ := h
  intro hspec
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have h₁₂' : (f₁ : ℝ) ≤ f₂ := by exact_mod_cast h₁₂
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hb := hY.parallelRC_band_le (R := R) (C := C) (f₁ := f₁) (f₂ := f₂) (Γ₀ := 1 / (x : ℝ))
    hR' hC' (by exact_mod_cast h₀) h₁₂' (one_div_pos.mpr hx') hspec
  rw [one_div_one_div] at hb
  have hk0 : (0 : ℝ) ≤ 2 * (f₂ - f₁) * R * C := by
    have := sub_nonneg.mpr h₁₂'
    positivity
  exact band_contra hk0 (Real.le_log_of_logLowerOk hlog) (by exact_mod_cast hk) hb

/-- The certificate for a return-loss specification in decibels: at least `L` dB on `[f₁, f₂]`,
that is `|ρ|² ≤ 10 ^ (-L / 10)`. Combines `bodeFanoImpossible` with `dbLe (x * x) L`
(`x² ≤ 10 ^ (L / 10)`). -/
@[expose] def bodeFanoImpossibleDB (R C f₁ f₂ L x ℓ : ℚ) (D r : ℕ) : Bool :=
  bodeFanoImpossible R C f₁ f₂ x ℓ D r && dbLe (x * x) L

/-- **Soundness of `bodeFanoImpossibleDB`.** If the check passes, no positive-real
rational-coefficient admittance `Y : Immittance` gives a return loss of at least `L` dB,
`|ρ(i 2πf)|² ≤ 10 ^ (-L / 10)`, at every frequency `f ∈ [f₁, f₂]` where the denominator of `Y`
does not vanish. -/
theorem not_forall_returnLossDB_of_bodeFanoImpossibleDB {R C f₁ f₂ L x ℓ : ℚ} {D r : ℕ}
    (h : bodeFanoImpossibleDB R C f₁ f₂ L x ℓ D r = true) {Y : Immittance}
    (hY : Y.PositiveReal) :
    ¬ ∀ f ∈ Icc (f₁ : ℝ) f₂, aeval (((2 * π * f : ℝ) : ℂ) * I) (ofCoeffList Y.den) ≠ 0 →
      ‖((R : ℂ) - ((((2 * π * f : ℝ) : ℂ) * I) * (C : ℝ)
        + Y.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹)
        / ((R : ℂ) + ((((2 * π * f : ℝ) : ℂ) * I) * (C : ℝ)
          + Y.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹)‖ ^ 2 ≤ ((10 : ℝ) ^ ((L : ℝ) / 10))⁻¹ := by
  simp only [bodeFanoImpossibleDB, Bool.and_eq_true, dbLe_eq_true_iff, Rat.cast_mul] at h
  obtain ⟨hcert, -, hdb⟩ := h
  have hx : (0 : ℝ) < x := by
    simp only [bodeFanoImpossible, Bool.and_eq_true, decide_eq_true_eq] at hcert
    obtain ⟨⟨⟨-, hx⟩, -⟩, -⟩ := hcert
    exact_mod_cast hx
  have hinv : ((10 : ℝ) ^ ((L : ℝ) / 10))⁻¹ ≤ (1 / (x : ℝ)) ^ 2 := by
    simpa only [one_div, inv_pow, sq, mul_inv] using inv_anti₀ (mul_pos hx hx) hdb
  exact fun hspec => not_forall_norm_le_of_bodeFanoImpossible hcert hY fun f hf hden =>
    (sq_le_sq₀ (norm_nonneg _) (one_div_nonneg.mpr hx.le)).mp ((hspec f hf hden).trans hinv)

/-- The certificate for the dual series `R–L` load and the specification `|ρ| ≤ 1 / x` on
`[f₁, f₂]`: `2 (f₂ - f₁) L ℓ > R`. -/
@[expose] def bodeFanoImpossibleRL (R L f₁ f₂ x ℓ : ℚ) (D r : ℕ) : Bool :=
  decide (0 < R) && decide (0 < L) && decide (0 ≤ f₁) && decide (f₁ ≤ f₂) && decide (0 < x) &&
    Real.logLowerOk D r x ℓ && decide (R < 2 * (f₂ - f₁) * L * ℓ)

/-- **Soundness of `bodeFanoImpossibleRL`.** If the check passes, then for every positive-real
rational-coefficient impedance `Z : Immittance`, the reflection coefficient
`ρ = (Z' - R) / (Z' + R)` with `Z' = sL + Z(s)` exceeds `1 / x` in modulus at some frequency
`f ∈ [f₁, f₂]` where the denominator of `Z` does not vanish. -/
theorem not_forall_norm_le_of_bodeFanoImpossibleRL {R L f₁ f₂ x ℓ : ℚ} {D r : ℕ}
    (h : bodeFanoImpossibleRL R L f₁ f₂ x ℓ D r = true) {Z : Immittance} (hZ : Z.PositiveReal) :
    ¬ ∀ f ∈ Icc (f₁ : ℝ) f₂, aeval (((2 * π * f : ℝ) : ℂ) * I) (ofCoeffList Z.den) ≠ 0 →
      ‖((((2 * π * f : ℝ) : ℂ) * I) * (L : ℝ) + Z.eval (((2 * π * f : ℝ) : ℂ) * I) - (R : ℝ))
        / ((((2 * π * f : ℝ) : ℂ) * I) * (L : ℝ)
          + Z.eval (((2 * π * f : ℝ) : ℂ) * I) + (R : ℝ))‖ ≤ 1 / (x : ℝ) := by
  simp only [bodeFanoImpossibleRL, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hR, hL⟩, h₀⟩, h₁₂⟩, hx⟩, hlog⟩, hk⟩ := h
  intro hspec
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h₁₂' : (f₁ : ℝ) ≤ f₂ := by exact_mod_cast h₁₂
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hb := hZ.seriesRL_band_le (R := R) (L := L) (f₁ := f₁) (f₂ := f₂) (Γ₀ := 1 / (x : ℝ))
    (by exact_mod_cast hR) hL' (by exact_mod_cast h₀) h₁₂' (one_div_pos.mpr hx') hspec
  rw [one_div_one_div] at hb
  have hk0 : (0 : ℝ) ≤ 2 * (f₂ - f₁) * L := by
    have := sub_nonneg.mpr h₁₂'
    positivity
  exact band_contra hk0 (Real.le_log_of_logLowerOk hlog) (by exact_mod_cast hk) hb

/-- The specification of #11354, milestone 4: `R = 50 Ω` in parallel with `C = 10 pF`, a return
loss of at least `20 dB` (`|ρ| ≤ 1/10`) over `0–500 MHz`. Here `2 B R C = 1/2` and
`ℓ = 23/10 ≤ log 10`, so `2 B R C ℓ = 23/20 > 1` and the certificate passes. -/
private example :
    bodeFanoImpossible 50 (1 / 10 ^ 11) 0 (5 * 10 ^ 8) 10 (23 / 10) (10 ^ 6) 12 = true := by
  decide +kernel

/-- The same specification in decibels: `x = 10`, `x² = 100 ≤ 10 ^ (20 / 10)`. -/
private example :
    bodeFanoImpossibleDB 50 (1 / 10 ^ 11) 0 (5 * 10 ^ 8) 20 10 (23 / 10) (10 ^ 6) 12 = true := by
  decide +kernel

/-- The dual load: `R = 50 Ω` in series with `L = 25 nH` (`L / R = 1/2 ns`), `|ρ| ≤ 1/10` over
`0–500 MHz`: `2 B L ℓ = 57.5 > 50`. -/
private example :
    bodeFanoImpossibleRL 50 (25 / 10 ^ 9) 0 (5 * 10 ^ 8) 10 (23 / 10) (10 ^ 6) 12 = true := by
  decide +kernel

/-- A weaker specification passes no check: over `0–400 MHz`, `2 B R C log 10 ≈ 0.92 < 1`, so
every `ℓ ≤ log 10` fails the last condition. -/
private example :
    bodeFanoImpossible 50 (1 / 10 ^ 11) 0 (4 * 10 ^ 8) 10 (23 / 10) (10 ^ 6) 12 = false := by
  decide +kernel

/-- Insufficient decibel enclosure is rejected: `x² = 100 > 10 ^ (19 / 10)`. -/
private example :
    bodeFanoImpossibleDB 50 (1 / 10 ^ 11) 0 (5 * 10 ^ 8) 19 10 (23 / 10) (10 ^ 6) 12 = false := by
  decide +kernel

/-- Dual rejection witness over `0–400 MHz`: `2 B L ℓ = 46 < 50`. -/
private example :
    bodeFanoImpossibleRL 50 (25 / 10 ^ 9) 0 (4 * 10 ^ 8) 10 (23 / 10) (10 ^ 6) 12 = false := by
  decide +kernel

end Immittance

end Cslib.Electrical
