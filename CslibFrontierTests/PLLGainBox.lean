/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests: gain bands of the charge-pump PLL over its loop-gain box)

public import CslibFrontierTests.MarginCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.ParamGainCertificate
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The PLL's jitter peaking and reference attenuation for every loop gain of the box

Rows R4 and R6 of #9894 (milestone 2), over the loop-gain box, by
`Cslib.LinearAlgebra.ParamTF.gainLeBox`. The design is Dean Banerjee's second-order loop filter
design (*PLL Performance, Simulation, and Design*, 5th ed., TI SNAA106C, Chapter 38, Appendix A,
pp. 342–343), whose open loop at the nominal gain `K₀ = KPD KVCO` is
`CslibFrontierTests.MarginCertificate.pll`:
`L₀ (s) = n (s) / χ (s)` with `n (s) = g (1 + s T2)` and `χ (s) = s³ + s² / T1`
(`pll_coeffs`). The loop-gain box of #9894 is `K = κ K₀` with `κ ∈ [0.6, 1.4]`.

## The model

The jitter transfer, from reference phase to divided output phase, is
`H_κ = κ L₀ / (1 + κ L₀) = κ n / (χ + κ n)` (Banerjee Eqs. 15.8–15.9, p. 116), the parametric
transfer function `pllClosed`, whose numerator and denominator are polynomials in `(s, κ)`;
`pllClosed_eval` checks it against `pll`'s transfer function, and the theorems here are about
`pllClosed`, or equivalently about `pll`.

## What is certified

* **R4** (`pll_R4`): `‖H_κ (i ω)‖ ≤ 3.5 dB` for every `κ ∈ [0.6, 1.4]` and every real `ω`.
* **R6** (`pll_R6`): `‖H_κ (2 π i f)‖ ≤ -16 dB` for every `κ ∈ [0.6, 1.4]` and every
  `f ≥ fPD = 50 kHz`.
* **The worst cases, to `0.01 dB`**: R4's peak over the box is in `(3.36, 3.37]` dB
  (`pll_R4_tight`, `pll_R4_refuted`, with the witness `κ = 0.6`, `ω = 28708` rad/s, about
  `4.57 kHz`), and R6's worst case at and above `50 kHz` is in `(-16.46, -16.44]` dB
  (`pll_R6_tight`, `pll_R6_refuted`, with the witness `κ = 1.4`, `ω = 314160` rad/s, just above
  `2 π · 50 kHz`). #9894's untrusted scan gives `3.37 dB` and `-16.45 dB`.
* **A lower gain band** (`pll_loop_ge_one`): `|κ L₀ (2 π i f)| ≥ 1` for every
  `κ ∈ [0.6, 1.4]` and `f ∈ [1 Hz, 6.5 kHz]`, by `ParamTF.gainGeBox`: the lower half of R2,
  which `CslibFrontierTests.MarginCertificate.pll_R2_R3` also gives through the crossover band.

## Certificates and kernel cost

Every check here is accepted on the whole box with a single cell, except `pll_R4_tight`, which
splits `κ` at `1`; the subdivisions were found by an untrusted search. The peak of each row
sits at an end of the `κ`-interval, where the Bernstein coefficients are exact values, so little
subdivision is needed. Kernel times (`decide +kernel`, one thread, Lean profiler): `pll_coeffs`
0.07 s, `pll_R4_check` 0.33 s, `pll_R4_tight_check` 0.46 s, `pll_R4_witness` 0.06 s,
`pll_R6_check` 0.33 s, `pll_R6_tight_check` 0.33 s, `pll_R6_witness` 0.06 s and
`pll_loop_ge_check` 0.20 s; about 1.9 s for the file.
-/

namespace CslibFrontierTests.PLLGainBox

open Set Complex Polynomial Cslib.LinearAlgebra Cslib.RealRoot
open CslibFrontierTests.MarginCertificate

/-! ### The closed loop over the box -/

/-- The numerator `n (s) = g (1 + s T2)` of the open loop `pll`. -/
@[expose] public def nL : List ℚ := [78125000000000000000000 / 320354503, 15000000000000 / 1421]

/-- The characteristic polynomial `χ (s) = s³ + s² / T1` of the open loop `pll`. -/
@[expose] public def χL : List ℚ := [0, 0, 3284375000000 / 19613541, 1]

/-- The coefficient lists are those that the resolvent of `pll` computes. -/
theorem pll_coeffs :
    pll.resolventOk = true ∧ pll.numCoeffs ((0 : Fin 1) : ℕ) ((0 : Fin 1) : ℕ) = nL ∧
      pll.charCoeffs = χL := by
  decide +kernel

/-- **The jitter transfer of Banerjee's loop at the loop gain `κ K₀`**:
`H_κ (s) = κ n (s) / (χ (s) + κ n (s))`. -/
@[expose] public def pllClosed : ParamTF := ⟨[[], nL], [χL, nL]⟩

/-- **The open loop at the loop gain `κ K₀`**, `κ L₀ (s) = κ n (s) / χ (s)`. -/
def pllOpen : ParamTF := ⟨[[], nL], [χL]⟩

private theorem aeval_χL (ω : ℝ) :
    aeval ((ω : ℂ) * I) (ofCoeffList χL) =
      ((-(3284375000000 / 19613541 : ℝ) * ω ^ 2 : ℝ) : ℂ) + ((-ω ^ 3 : ℝ) : ℂ) * I := by
  simp only [χL, ofCoeffList_cons, ofCoeffList_nil, map_add, map_mul, aeval_C, aeval_X,
    mul_zero, add_zero, eq_ratCast]
  push_cast
  ring_nf
  rw [I_sq, I_pow_three]
  ring

private theorem aeval_χL_ne_zero {ω : ℝ} (hω : ω ≠ 0) :
    aeval ((ω : ℂ) * I) (ofCoeffList χL) ≠ 0 := by
  rw [aeval_χL]
  intro h
  have := congrArg re h
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
    add_zero, zero_re] at this
  have : ω ^ 2 = 0 := by linarith [sq_nonneg ω]
  exact hω (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- **`pllClosed` is the closed loop of `pll`**: at every `ω ≠ 0` (where `L₀` has no pole),
`H_κ (i ω) = κ L₀ (i ω) / (1 + κ L₀ (i ω))`. -/
public theorem pllClosed_eval (κ : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    pllClosed.eval κ ((ω : ℂ) * I) =
      (κ : ℂ) * pll.toSystem.transferFunction ((ω : ℂ) * I) 0 0 /
        (1 + (κ : ℂ) * pll.toSystem.transferFunction ((ω : ℂ) * I) 0 0) := by
  obtain ⟨hc, hn, hχ⟩ := pll_coeffs
  have h0 := aeval_χL_ne_zero hω
  rw [pll.transferFunction_apply_eq hc (by rw [hχ]; exact h0), hn, hχ]
  have e : 1 + (κ : ℂ) * (aeval ((ω : ℂ) * I) (ofCoeffList nL) /
      aeval ((ω : ℂ) * I) (ofCoeffList χL)) =
      (aeval ((ω : ℂ) * I) (ofCoeffList χL) + κ * aeval ((ω : ℂ) * I) (ofCoeffList nL)) /
        aeval ((ω : ℂ) * I) (ofCoeffList χL) := by
    field_simp
  rw [e, ← mul_div_assoc, div_div_div_cancel_right₀ h0]
  simp [ParamTF.eval, pllClosed, sEval]

/-- **`pllOpen` is `κ` times the open loop `pll`**, at every `ω ≠ 0`. -/
theorem pllOpen_eval (κ : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    pllOpen.eval κ ((ω : ℂ) * I) = (κ : ℂ) * pll.toSystem.transferFunction ((ω : ℂ) * I) 0 0 := by
  obtain ⟨hc, hn, hχ⟩ := pll_coeffs
  rw [pll.transferFunction_apply_eq hc (by rw [hχ]; exact aeval_χL_ne_zero hω), hn, hχ,
    ← mul_div_assoc]
  simp [ParamTF.eval, pllOpen, sEval]

/-! ### R4: jitter peaking over the box -/

/-- All `ω`. -/
def bandAll : FreqBand := ⟨0, none⟩

/-- R4 over the box: `D > 0` and `2.23 D - N ≥ 0` for `κ ∈ [0.6, 1.4]` and `u = ω² ≥ 0`, one
cell each, and `2.23 ≤ 10 ^ 0.35`. -/
theorem pll_R4_check :
    pllClosed.gainLeBox bandAll (3 / 5) (7 / 5) (223 / 100) .leaf .leaf = true ∧
      dbLe (223 / 100) (7 / 2) = true := by
  decide +kernel

/-- **#9894 R4 over the loop-gain box.** For every loop gain `κ K₀` with `κ ∈ [0.6, 1.4]`, the
jitter transfer peaks at no more than `3.5 dB`: `‖H_κ (i ω)‖ ≤ 10 ^ (3.5 / 20)` for every real
`ω`, and its denominator does not vanish. -/
theorem pll_R4 {κ : ℝ} (hκ : κ ∈ Icc (3 / 5 : ℝ) (7 / 5)) (ω : ℝ) :
    sEval pllClosed.den κ ((ω : ℂ) * I) ≠ 0 ∧
      ‖pllClosed.eval κ ((ω : ℂ) * I)‖ ≤ (10 : ℝ) ^ (((7 / 2 : ℚ) : ℝ) / 20) := by
  have hκ' : κ ∈ Icc ((3 / 5 : ℚ) : ℝ) ((7 / 5 : ℚ) : ℝ) := by push_cast; exact hκ
  have hω : bandAll.Mem ω := ⟨by simp [bandAll], fun b hb => by simp [bandAll] at hb⟩
  exact ⟨ParamTF.den_ne_zero_of_gainLeBox pll_R4_check.1 hκ' hω,
    ParamTF.norm_le_db_of_gainLeBox pll_R4_check.1 pll_R4_check.2 hκ' hω⟩

/-- R4 at `3.37 dB`: `2.172 D - N ≥ 0`, splitting `κ` at `1`, and `2.172 ≤ 10 ^ 0.337`. -/
theorem pll_R4_tight_check :
    pllClosed.gainLeBox bandAll (3 / 5) (7 / 5) (2172 / 1000) .leaf (.splitK 1 .leaf .leaf) =
      true ∧ dbLe (2172 / 1000) (337 / 100) = true := by
  decide +kernel

/-- **R4's worst case is at most `3.37 dB`** over the box. -/
theorem pll_R4_tight {κ : ℝ} (hκ : κ ∈ Icc (3 / 5 : ℝ) (7 / 5)) (ω : ℝ) :
    ‖pllClosed.eval κ ((ω : ℂ) * I)‖ ≤ (10 : ℝ) ^ (((337 / 100 : ℚ) : ℝ) / 20) := by
  have hκ' : κ ∈ Icc ((3 / 5 : ℚ) : ℝ) ((7 / 5 : ℚ) : ℝ) := by push_cast; exact hκ
  exact ParamTF.norm_le_db_of_gainLeBox pll_R4_tight_check.1 pll_R4_tight_check.2 hκ'
    ⟨by simp [bandAll], fun b hb => by simp [bandAll] at hb⟩

/-- At `κ = 0.6` and `ω = 28708` rad/s, `‖H‖² > 2.168 ≥ 10 ^ 0.336`. -/
theorem pll_R4_witness :
    pllClosed.violatesLe bandAll (3 / 5) (7 / 5) (2168 / 1000) (3 / 5) 28708 = true ∧
      dbGe (2168 / 1000) (336 / 100) = true := by
  decide +kernel

/-- **A bound of `3.36 dB` fails over the box**: R4's worst case is in `(3.36, 3.37]` dB. -/
theorem pll_R4_refuted :
    ¬ ∀ κ ∈ Icc ((3 / 5 : ℚ) : ℝ) ((7 / 5 : ℚ) : ℝ), ∀ ω : ℝ, bandAll.Mem ω →
      ‖pllClosed.eval κ ((ω : ℂ) * I)‖ ≤ (10 : ℝ) ^ (((336 / 100 : ℚ) : ℝ) / 20) :=
  ParamTF.not_forall_norm_le_db_of_violatesLe pll_R4_witness.1 pll_R4_witness.2

/-! ### R6: attenuation at and above the reference frequency, over the box -/

/-- The band `ω ≥ 2 · 3.1415 · 50000` rad/s, which contains `2 π f` for every `f ≥ 50 kHz`. -/
def bandPD : FreqBand := ⟨314150, none⟩

/-- Frequencies `f ≥ 50 kHz` are in `bandPD`. -/
theorem mem_bandPD {f : ℝ} (hf : 50000 ≤ f) : bandPD.Mem (2 * Real.pi * f) := by
  have := Real.pi_gt_d4
  refine ⟨?_, fun b hb => by simp [bandPD] at hb⟩
  rw [abs_of_nonneg (by positivity)]
  simp only [bandPD]
  push_cast
  nlinarith

/-- R6 over the box: `D > 0` and `D / 40 - N ≥ 0` for `κ ∈ [0.6, 1.4]` on `bandPD`, one cell
each, and `1 / 40 ≤ 10 ^ -1.6`. -/
theorem pll_R6_check :
    pllClosed.gainLeBox bandPD (3 / 5) (7 / 5) (1 / 40) .leaf .leaf = true ∧
      dbLe (1 / 40) (-16) = true := by
  decide +kernel

/-- **#9894 R6 over the loop-gain box.** For every loop gain `κ K₀` with `κ ∈ [0.6, 1.4]`, at
and above the phase-detector frequency `fPD = 50 kHz`, `‖H_κ (2 π i f)‖ ≤ 10 ^ (-16 / 20)`,
that is at most `-16 dB`. -/
theorem pll_R6 {κ : ℝ} (hκ : κ ∈ Icc (3 / 5 : ℝ) (7 / 5)) {f : ℝ} (hf : 50000 ≤ f) :
    ‖pllClosed.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I)‖ ≤ (10 : ℝ) ^ (((-16 : ℚ) : ℝ) / 20) := by
  have hκ' : κ ∈ Icc ((3 / 5 : ℚ) : ℝ) ((7 / 5 : ℚ) : ℝ) := by push_cast; exact hκ
  exact ParamTF.norm_le_db_of_gainLeBox pll_R6_check.1 pll_R6_check.2 hκ' (mem_bandPD hf)

/-- R6 at `-16.44 dB`: `0.02267 D - N ≥ 0` on `bandPD`, and `0.02267 ≤ 10 ^ -1.644`. -/
theorem pll_R6_tight_check :
    pllClosed.gainLeBox bandPD (3 / 5) (7 / 5) (2267 / 100000) .leaf .leaf = true ∧
      dbLe (2267 / 100000) (-1644 / 100) = true := by
  decide +kernel

/-- **R6's worst case is at most `-16.44 dB`** over the box. -/
theorem pll_R6_tight {κ : ℝ} (hκ : κ ∈ Icc (3 / 5 : ℝ) (7 / 5)) {f : ℝ} (hf : 50000 ≤ f) :
    ‖pllClosed.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I)‖ ≤
      (10 : ℝ) ^ (((-1644 / 100 : ℚ) : ℝ) / 20) := by
  have hκ' : κ ∈ Icc ((3 / 5 : ℚ) : ℝ) ((7 / 5 : ℚ) : ℝ) := by push_cast; exact hκ
  exact ParamTF.norm_le_db_of_gainLeBox pll_R6_tight_check.1 pll_R6_tight_check.2 hκ'
    (mem_bandPD hf)

/-- At `κ = 1.4` and `ω = 314160` rad/s (above `2 π · 50 kHz`), `‖H‖² > 0.0226 ≥ 10 ^ -1.646`. -/
theorem pll_R6_witness :
    pllClosed.violatesLe ⟨314160, none⟩ (3 / 5) (7 / 5) (226 / 10000) (7 / 5) 314160 = true ∧
      dbGe (226 / 10000) (-1646 / 100) = true := by
  decide +kernel

/-- **A bound of `-16.46 dB` fails over the box**, at a frequency `ω ≥ 314160` rad/s, which is
above `2 π · 50 kHz`: R6's worst case is in `(-16.46, -16.44]` dB. -/
theorem pll_R6_refuted :
    ¬ ∀ κ ∈ Icc ((3 / 5 : ℚ) : ℝ) ((7 / 5 : ℚ) : ℝ), ∀ ω : ℝ, (⟨314160, none⟩ : FreqBand).Mem ω →
      ‖pllClosed.eval κ ((ω : ℂ) * I)‖ ≤ (10 : ℝ) ^ (((-1646 / 100 : ℚ) : ℝ) / 20) :=
  ParamTF.not_forall_norm_le_db_of_violatesLe pll_R6_witness.1 pll_R6_witness.2

/-! ### A lower gain band: the open loop below the crossover band -/

/-- The band `[2 · 3.1415 · 1, 2 · 3.1416 · 6500]` rad/s, which contains `2 π f` for every
`f ∈ [1 Hz, 6.5 kHz]`. -/
def bandLow : FreqBand := ⟨62830 / 10000, some (408408 / 10)⟩

/-- `|κ L₀|² ≥ 1` on `bandLow` for `κ ∈ [0.6, 1.4]`, one cell each. -/
theorem pll_loop_ge_check : pllOpen.gainGeBox bandLow (3 / 5) (7 / 5) 1 .leaf .leaf = true := by
  decide +kernel

/-- **The open loop is above unity gain below `6.5 kHz`** for every loop gain of the box:
`|κ L₀ (2 π i f)| ≥ 1` for `κ ∈ [0.6, 1.4]` and `f ∈ [1 Hz, 6.5 kHz]`. -/
theorem pll_loop_ge_one {κ : ℝ} (hκ : κ ∈ Icc (3 / 5 : ℝ) (7 / 5)) {f : ℝ} (hf₁ : 1 ≤ f)
    (hf₂ : f ≤ 6500) :
    1 ≤ ‖(κ : ℂ) * pll.toSystem.transferFunction (((2 * Real.pi * f : ℝ) : ℂ) * I) 0 0‖ := by
  have := Real.pi_gt_d4
  have := Real.pi_lt_d4
  have hκ' : κ ∈ Icc ((3 / 5 : ℚ) : ℝ) ((7 / 5 : ℚ) : ℝ) := by push_cast; exact hκ
  have hω : bandLow.Mem (2 * Real.pi * f) := by
    refine ⟨?_, fun b hb => ?_⟩
    · rw [abs_of_nonneg (by positivity)]; simp only [bandLow]; push_cast; nlinarith
    · simp only [bandLow, Option.mem_def, Option.some.injEq] at hb
      subst hb
      rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith
  have h := ParamTF.le_norm_of_gainGeBox (γ := 1) (by norm_num)
    (by simpa using pll_loop_ge_check) hκ' hω
  rw [pllOpen_eval κ (by positivity)] at h
  simpa using h

end CslibFrontierTests.PLLGainBox
