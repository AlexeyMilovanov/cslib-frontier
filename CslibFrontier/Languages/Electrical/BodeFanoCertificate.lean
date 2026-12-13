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
* `Cslib.Electrical.Immittance.lSectionAdmittance`: the `1 / (50 + s · 25 nH)` L-section admittance
  (`#11354`, milestone 4).

## Main results

* `Cslib.Electrical.Immittance.not_forall_norm_le_of_bodeFanoImpossible`: soundness of
  `bodeFanoImpossible` for parallel `R–C` loads.
* `Cslib.Electrical.Immittance.not_forall_returnLossDB_of_bodeFanoImpossibleDB`: soundness of
  `bodeFanoImpossibleDB` for decibel return-loss specifications.
* `Cslib.Electrical.Immittance.not_forall_norm_le_of_bodeFanoImpossibleRL`: soundness of
  `bodeFanoImpossibleRL` for series `R–L` loads.
* `Cslib.Electrical.Immittance.not_forall_norm_le_fiftyOhm_tenPicofarad`: refutes `|ρ| ≤ 1/10`
  (`20 dB` return loss) over `0–500 MHz` for `50 Ω ∥ 10 pF`.
* `Cslib.Electrical.Immittance.lSectionAdmittance_positiveReal`: `lSectionAdmittance` is positive
  real.
* `Cslib.Electrical.Immittance.norm_reflection_lSection_le`: `lSectionAdmittance` keeps
  `|ρ(iω)| ≤ 1/10` over `0 ≤ ω ≤ 8.7 · 10⁸ rad/s` (about `0–138 MHz`), certified via
  `Immittance.checkOn` from `CslibFrontier.Languages.Electrical.PortImmittance`.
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

/-- The `50 Ω ∥ 10 pF`, `20 dB` over `0–500 MHz` specification in decibels: `x = 10`,
`x² = 100 ≤ 10 ^ (20 / 10)`. -/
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

/-! ### Clients (#11354, milestone 4) -/

/-- **`50 Ω ∥ 10 pF` cannot keep `|ρ| ≤ 1/10` (`20 dB` return loss) over `0–500 MHz`.** For
every positive-real admittance `Y` of the rest of the circuit (meant: a lossless matching network
in front of a resistive source, a link from #11354 milestone 1 not proved here),
`|ρ(i 2πf)| > 1/10` at some frequency `f ∈ [0, 5 · 10⁸]` Hz where the denominator of `Y` does not
vanish. -/
theorem not_forall_norm_le_fiftyOhm_tenPicofarad {Y : Immittance} (hY : Y.PositiveReal) :
    ¬ ∀ f ∈ Icc (0 : ℝ) (5 * 10 ^ 8), aeval (((2 * π * f : ℝ) : ℂ) * I) (ofCoeffList Y.den) ≠ 0 →
      ‖((50 : ℂ) - ((((2 * π * f : ℝ) : ℂ) * I) * (1 / 10 ^ 11 : ℝ)
        + Y.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹)
        / ((50 : ℂ) + ((((2 * π * f : ℝ) : ℂ) * I) * (1 / 10 ^ 11 : ℝ)
          + Y.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹)‖ ≤ 1 / 10 := by
  have h := not_forall_norm_le_of_bodeFanoImpossible (R := 50) (C := 1 / 10 ^ 11) (f₁ := 0)
    (f₂ := 5 * 10 ^ 8) (x := 10) (ℓ := 23 / 10) (D := 10 ^ 6) (r := 12) (by decide +kernel) hY
  simpa using h

/-- The admittance `1 / (50 + s L)` with `L = 25 nH`: a series inductor in front of a matched
`50 Ω` source, the rest of the circuit of an L-section match. -/
@[expose] def lSectionAdmittance : Immittance := ⟨[1], [50, 25 / 10 ^ 9]⟩

private theorem aeval_lSection_den (s : ℂ) :
    Polynomial.aeval s (Polynomial.ofCoeffList lSectionAdmittance.den) = 50 + 25 / 10 ^ 9 * s := by
  simp [lSectionAdmittance, Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil]

/-- Evaluation formula for `lSectionAdmittance`: `1 / (50 + (25 / 10⁹) s)`. -/
theorem lSectionAdmittance_eval (s : ℂ) :
    lSectionAdmittance.eval s = 1 / (50 + 25 / 10 ^ 9 * s) := by
  rw [eval_def, aeval_lSection_den]
  simp [lSectionAdmittance, Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil]

/-- The L-section admittance is positive real. -/
theorem lSectionAdmittance_positiveReal : lSectionAdmittance.PositiveReal := fun s hs => by
  have hre : 0 < (50 + 25 / 10 ^ 9 * s).re := by
    rw [show (50 + 25 / 10 ^ 9 * s : ℂ) = ((50 : ℝ) : ℂ) + ((25 / 10 ^ 9 : ℝ) : ℂ) * s by
      push_cast
      ring, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    positivity
  refine ⟨fun h => by
    rw [aeval_lSection_den] at h
    simp [h] at hre, ?_⟩
  rw [lSectionAdmittance_eval, one_div, Complex.inv_re]
  exact div_nonneg hre.le (Complex.normSq_nonneg _)

/-- The reflection coefficient of the L-section match as an immittance:
`ρ = (sτ)² / (2 + 2 sτ + (sτ)²)` with `τ = RC = 1/2 ns`, from `L = R² C`. -/
private def lSectionReflection : Immittance :=
  ⟨[0, 0, 1 / (4 * 10 ^ 18)], [2, 1 / 10 ^ 9, 1 / (4 * 10 ^ 18)]⟩

/-- On `0 ≤ ω ≤ 8.7 · 10⁸ rad/s` (about `0–138 MHz`), `|ρ(iω)| ≤ 1/10`. -/
private theorem lSectionReflection_checkOn :
    lSectionReflection.checkOn ⟨0, some (87 * 10 ^ 7)⟩ { absHi := some (1 / 10) } = true := by
  decide +kernel

/-- With `L = R² C`, the reflection coefficient of the load `R ∥ C` behind the admittance
`1 / (R + s L)` is `(sRC)² / (2 + 2 sRC + (sRC)²)`. -/
private theorem reflection_lSection {R C s : ℂ} (hR : R ≠ 0) (hd : R + R ^ 2 * C * s ≠ 0)
    (he : s * C * (R + R ^ 2 * C * s) + 1 ≠ 0) :
    (R - (s * C + 1 / (R + R ^ 2 * C * s))⁻¹) / (R + (s * C + 1 / (R + R ^ 2 * C * s))⁻¹)
      = (s * R * C) ^ 2 / (2 + 2 * (s * R * C) + (s * R * C) ^ 2) := by
  set d := R + R ^ 2 * C * s
  set e := s * C * d + 1
  have hy : (s * C + 1 / d)⁻¹ = d / e := by
    rw [show s * C + 1 / d = e / d by
      simp only [e]
      field_simp, inv_div]
  rw [hy, show R - d / e = (R * e - d) / e by field_simp,
    show R + d / e = (R * e + d) / e by field_simp, div_div_div_cancel_right₀ he,
    show R * e - d = R * (s * R * C) ^ 2 by
      simp only [e, d]
      ring,
    show R * e + d = R * (2 + 2 * (s * R * C) + (s * R * C) ^ 2) by
      simp only [e, d]
      ring,
    mul_div_mul_left _ _ hR]

private theorem lSection_den_ne_zero {R C ω : ℝ} (hR : 0 < R) :
    (R : ℂ) + (R : ℂ) ^ 2 * (C : ℂ) * ((ω : ℂ) * I) ≠ 0 := fun h => by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, sq, mul_zero, sub_zero, zero_mul, add_zero, Complex.zero_re] at hre
  linarith

private theorem lSection_e_ne_zero {R C ω : ℝ} :
    (ω : ℂ) * I * (C : ℂ) * ((R : ℂ) + (R : ℂ) ^ 2 * (C : ℂ) * ((ω : ℂ) * I)) + 1 ≠ 0 :=
  fun h => by
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im, sq, mul_zero, zero_mul, mul_one, sub_zero, zero_sub,
      add_zero, zero_add] at hre him
    nlinarith [sq_nonneg (R * C * ω)]

private theorem norm_lSection_eq (ω : ℝ) :
    ‖((50 : ℂ) - (((ω : ℂ) * I) * (1 / 10 ^ 11 : ℝ) + lSectionAdmittance.eval ((ω : ℂ) * I))⁻¹)
      / ((50 : ℂ) + (((ω : ℂ) * I) * (1 / 10 ^ 11 : ℝ)
        + lSectionAdmittance.eval ((ω : ℂ) * I))⁻¹)‖
      = ‖lSectionReflection.eval ((ω : ℂ) * I)‖ := by
  have hL : (25 / 10 ^ 9 : ℂ) = ((50 : ℝ) : ℂ) ^ 2 * ((1 / 10 ^ 11 : ℝ) : ℂ) := by
    push_cast
    norm_num
  have hd := lSection_den_ne_zero (R := 50) (C := 1 / 10 ^ 11) (ω := ω) (by norm_num)
  have he := lSection_e_ne_zero (R := 50) (C := 1 / 10 ^ 11) (ω := ω)
  rw [lSectionAdmittance_eval, show (50 : ℂ) = ((50 : ℝ) : ℂ) by norm_num, hL,
    reflection_lSection (by norm_num) hd he, eval_def]
  simp only [lSectionReflection, Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil,
    map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_zero, add_zero, map_zero,
    zero_add, eq_ratCast]
  congr 1
  push_cast
  ring

/-- **A feasible match, for contrast.** The L-section (`Y = 1 / (50 + s · 25 nH)`, so `L = R² C`)
keeps `|ρ(iω)| ≤ 1/10` for `0 ≤ ω ≤ 8.7 · 10⁸ rad/s`, about `0–138 MHz`: a return loss of
`20 dB` over a band well below the `≈ 434 MHz` that the Bode–Fano limit allows (hand computation,
untrusted). Here `ρ = (sτ)² / (2 + 2sτ + (sτ)²)` with `τ = RC`. -/
theorem norm_reflection_lSection_le {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) (87 * 10 ^ 7)) :
    ‖((50 : ℂ) - (((ω : ℂ) * I) * (1 / 10 ^ 11 : ℝ) + lSectionAdmittance.eval ((ω : ℂ) * I))⁻¹)
      / ((50 : ℂ) + (((ω : ℂ) * I) * (1 / 10 ^ 11 : ℝ)
        + lSectionAdmittance.eval ((ω : ℂ) * I))⁻¹)‖ ≤ 1 / 10 := by
  rw [norm_lSection_eq]
  have hmem : FreqBand.Mem ⟨0, some (87 * 10 ^ 7)⟩ ω :=
    ⟨by simp, fun b hb => by
      obtain rfl := Option.mem_some_iff.mp hb
      rw [abs_of_nonneg hω.1]
      exact_mod_cast hω.2⟩
  obtain ⟨-, -, -, -, -, -, habs⟩ := encloses_of_checkOn lSectionReflection_checkOn hω.1 hmem
  have := habs _ rfl
  push_cast at this
  exact this

/-- In particular the L-section, which meets `20 dB` up to about `138 MHz`, does not meet it over
`0–500 MHz`. -/
private example :
    ¬ ∀ f ∈ Icc (0 : ℝ) (5 * 10 ^ 8),
      ‖((50 : ℂ) - ((((2 * π * f : ℝ) : ℂ) * I) * (1 / 10 ^ 11 : ℝ)
        + lSectionAdmittance.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹)
        / ((50 : ℂ) + ((((2 * π * f : ℝ) : ℂ) * I) * (1 / 10 ^ 11 : ℝ)
          + lSectionAdmittance.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹)‖ ≤ 1 / 10 :=
  fun h => not_forall_norm_le_fiftyOhm_tenPicofarad lSectionAdmittance_positiveReal fun f hf _ =>
    h f hf

end Immittance

end Cslib.Electrical
