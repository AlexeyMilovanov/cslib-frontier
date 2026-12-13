/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests: phase-noise budget of the charge-pump PLL over its loop-gain box)

import CslibFrontierTests.PLLGainBox
import CslibFrontier.Languages.Electrical.IntegratedNoise

/-! # Phase-noise budget of the charge-pump PLL over its loop-gain box

The client of `CslibFrontier.Languages.Electrical.NoiseBudget` and
`CslibFrontier.Languages.Electrical.IntegratedNoise` of #11254 (milestone 5): Banerjee's
second-order loop of `CslibFrontierTests.PLLGainBox` (#9894), for every loop gain `κ K₀` with
`κ ∈ [0.6, 1.4]`, with two declared noise sources.

## The model

Phase noise is a one-sided density of the phase, in `rad² / Hz`; a single-sideband phase noise
`L (f)` in `dBc / Hz` is half of it, and the RMS phase error over `[a, b]` is
`σ_φ = √(∫_a^b S_φ) = √(2 ∫_a^b L)` radians ([Banerjee2017], Eq. 26.14, p. 228, as cited in
#11254; not re-checked here). The budget below is about `S_φ`: its limits are `2 L` for the masks
in `dBc / Hz`.

* **Reference and PFD noise**, referred to the phase-detector input, reaches the VCO output
  through `N H_κ`, with `H_κ = κ L₀ / (1 + κ L₀)` (`pllH`, certified by `pllClosed`) and
  `N = 39200` ([Banerjee2017], Table 12.1, p. 88, as cited in #11254):
  `refTF = N κ n / (χ + κ n)`. Its declared envelope is flat plus flicker,
  `S_ref ≤ 10⁻¹⁹ + 10⁻¹⁶ / f` (a `1 kHz` flicker corner).
* **VCO noise** reaches the output through `1 - H_κ = χ / (χ + κ n)` (`vcoTF`). Its declared
  envelope has the three regions of an oscillator, `S_vco ≤ 10⁻¹⁶ + 0.1 / f² + 1000 / f³`
  (a floor at `10⁻¹⁶`, `10⁻¹³` at `1 MHz` offset, and a `10 kHz` flicker corner).

The levels are declared assumptions of this example, not datasheet values. The offsets from
`1 kHz` to `10 MHz` are split into sixteen quarter decades (`cells`), with an upper gain bound per
source and cell (found by an untrusted scan of the box, then checked by `ParamTF.gainLeBox`).

## What is certified

* `pll_phase_noise_mask`: on each of the four decades from `1 kHz` to `10 MHz`, the output
  phase-noise density is at most `6 · 10⁻⁸`, `5 · 10⁻⁹`, `1.5 · 10⁻¹¹` and `1.2 · 10⁻¹³` rad²/Hz
  (about `-72`, `-83`, `-108` and `-129` dB rad²/Hz) for every loop gain of the box.
* `pll_rms_phase_error`: the RMS phase error over `[1 kHz, 10 MHz]` is at most `0.014` rad (about
  `0.80°`); the certified bound of the integral is about `1.70 · 10⁻⁴` rad², so the bound could be
  `0.0131` rad.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PLLPhaseNoise

open Set MeasureTheory Polynomial Cslib.LinearAlgebra Cslib.RealRoot Cslib.Electrical
open CslibFrontierTests.MarginCertificate CslibFrontierTests.PLLGainBox

/-- The closed-loop jitter transfer `H_κ(s) = κ L₀(s) / (1 + κ L₀(s))` of
`CslibFrontierTests.MarginCertificate.pll`. -/
noncomputable def pllH (κ : ℝ) (s : ℂ) : ℂ :=
  let L := (κ : ℂ) * pll.toSystem.transferFunction s 0 0
  L / (1 + L)

/-- The two closed-loop noise transfer functions of `CslibFrontierTests.MarginCertificate.pll`:
reference/PFD noise through `N H_κ` (`N = 39200`) and VCO noise through `1 - H_κ`. -/
noncomputable def pllNoiseTF (κ : ℝ) : Fin 2 → ℂ → ℂ :=
  ![fun s => (39200 : ℂ) * pllH κ s, fun s => 1 - pllH κ s]

/-- The reference path `N H_κ = N κ n / (χ + κ n)`, `N = 39200`. -/
def refTF : ParamTF := ⟨[[], nL.map (· * 39200)], [χL, nL]⟩

/-- The VCO path `1 - H_κ = χ / (χ + κ n)`. -/
def vcoTF : ParamTF := ⟨[χL], [χL, nL]⟩

/-- The reference and PFD noise, `S_ref ≤ 10⁻¹⁹ + 10⁻¹⁶ / f` for `|f| ≥ 1 Hz`. -/
def refSrc : ShapedSource := ⟨refTF, ⟨[⟨⟨1, none⟩, [1 / 10 ^ 19, 1 / 10 ^ 16]⟩]⟩, []⟩

/-- The VCO noise, `S_vco ≤ 10⁻¹⁶ + 0.1 / f² + 1000 / f³` for `|f| ≥ 1 Hz`. -/
def vcoSrc : ShapedSource := ⟨vcoTF, ⟨[⟨⟨1, none⟩, [1 / 10 ^ 16, 0, 1 / 10, 1000]⟩]⟩, []⟩

/-- The two sources. -/
def src : Fin 2 → ShapedSource := ![refSrc, vcoSrc]

/-- A quarter decade `[lo, hi]` in hertz with the squared gain bounds of the two paths, a chain
for the logarithm, and the subdivisions of the gain checks. -/
structure Cell where
  /-- The lower edge. -/
  lo : ℚ
  /-- The upper edge. -/
  hi : ℚ
  /-- The bound of `‖refTF‖²`. -/
  gr : ℚ
  /-- The bound of `‖vcoTF‖²`. -/
  gv : ℚ
  /-- The chain from `lo` to `hi`. -/
  chain : List ℚ
  /-- The subdivision of the reference gain check. -/
  tr : BoxTree
  /-- The subdivision of the VCO gain check. -/
  tv : BoxTree

/-- The upper data of a cell. -/
def Cell.upper (c : Cell) : Fin 2 → BudgetTerm := ![⟨0, c.gr, .leaf, c.tr⟩, ⟨0, c.gv, .leaf, c.tv⟩]

/-- The requirement row of a cell with the limit `R`. -/
def Cell.row (R : ℚ) (c : Cell) : BudgetRow 2 := ⟨⟨c.lo, some c.hi⟩, R, c.upper, none⟩

/-- The band of integration of a cell. -/
def Cell.band (c : Cell) : BandIntegral 2 := ⟨c.lo, c.hi, c.upper, c.chain⟩

/-- A subdivision of the loop-gain interval at `0.8`, `1` and `1.2`, for the gain checks near the
crossover (found by trial). -/
def split4 : BoxTree := .splitK 1 (.splitK (4 / 5) .leaf .leaf) (.splitK (6 / 5) .leaf .leaf)

/-- The four decades from `1 kHz` to `10 MHz`, by quarter decades. -/
def decade1 : List Cell := [
  ⟨1000, 1778, 2020000000, 109 / 5000, [1155, 1333, 1540, 1778], .leaf, .leaf⟩,
  ⟨1778, 3162, 2870000000, 111 / 500, [2053, 2371, 2738, 3162], .leaf, .leaf⟩,
  ⟨3162, 5623, 3410000000, 129 / 100, [3651, 4217, 4869, 5623], .leaf, .leaf⟩,
  ⟨5623, 10000, 3150000000, 179 / 100, [6493, 7499, 8659, 10000], split4, split4⟩]

/-- See `decade1`. -/
def decade2 : List Cell := [
  ⟨10000, 17783, 2720000000, 207 / 100, [11548, 13335, 15399, 17783], .leaf,
    .splitK 1 .leaf .leaf⟩,
  ⟨17783, 31623, 1430000000, 21 / 10, [20535, 23714, 27384, 31623], .leaf, .leaf⟩,
  ⟨31623, 56234, 217000000, 17 / 10, [36518, 42170, 48697, 56234], .leaf, .leaf⟩,
  ⟨56234, 100000, 22200000, 63 / 50, [64938, 74989, 86596, 100000], .leaf, .leaf⟩]

/-- See `decade1`. -/
def decade3 : List Cell := [
  ⟨100000, 177828, 2210000, 11 / 10, [115478, 133352, 153993, 177828], .leaf, .leaf⟩,
  ⟨177828, 316228, 220000, 21 / 20, [205353, 237137, 273842, 316228], .leaf, .leaf⟩,
  ⟨316228, 562341, 22000, 103 / 100, [365174, 421697, 486967, 562341], .leaf, .leaf⟩,
  ⟨562341, 1000000, 2200, 103 / 100, [649381, 749894, 865964, 1000000], .leaf, .leaf⟩]

/-- See `decade1`. -/
def decade4 : List Cell := [
  ⟨1000000, 1778279, 220, 103 / 100, [1154782, 1333521, 1539926, 1778279], .leaf, .leaf⟩,
  ⟨1778279, 3162278, 22, 103 / 100, [2053525, 2371374, 2738420, 3162278], .leaf, .leaf⟩,
  ⟨3162278, 5623413, 11 / 5, 103 / 100, [3651742, 4216965, 4869675, 5623413], .leaf, .leaf⟩,
  ⟨5623413, 10000000, 11 / 50, 103 / 100, [6493816, 7498942, 8659643, 10000000], .leaf,
    .leaf⟩]

/-- A decade of the mask: its edges in hertz, its cells and its limit in `rad² / Hz`. -/
structure Decade where
  /-- The lower edge. -/
  lo : ℚ
  /-- The upper edge. -/
  hi : ℚ
  /-- The cells covering `[lo, hi]`. -/
  cells : List Cell
  /-- The limit of the output density. -/
  R : ℚ

/-- The mask: each decade with its limit, in `rad² / Hz`. -/
def mask : List Decade :=
  [⟨1000, 10000, decade1, 6 / 10 ^ 8⟩, ⟨10000, 100000, decade2, 5 / 10 ^ 9⟩,
    ⟨100000, 1000000, decade3, 15 / 10 ^ 12⟩, ⟨1000000, 10000000, decade4, 12 / 10 ^ 14⟩]

/-- The requirement rows. -/
def rows : List (BudgetRow 2) := mask.flatMap fun d => d.cells.map (Cell.row d.R)

/-- The bands of integration, all sixteen cells in order. -/
def bands : List (BandIntegral 2) := (mask.flatMap Decade.cells).map Cell.band

theorem mask_check :
    budgetCheck src (3 / 5) (7 / 5) rows = true ∧
      mask.all (fun d => decide (0 ≤ d.lo) && piecesCover Cell.lo Cell.hi d.cells d.lo d.hi) =
        true := by
  decide +kernel

theorem bands_check :
    bandsOk src (3 / 5) (7 / 5) 1000 bands 10000000 = true ∧
      (bands.map (BandIntegral.bound src)).sum ≤ (7 / 500) ^ 2 := by
  decide +kernel

/-- The actual closed-loop noise paths of `MarginCertificate.pll` agree with `refTF` and `vcoTF`
at every nonzero frequency where the closed-loop denominator does not vanish. -/
private theorem pllNoiseTF_eq (κ : ℝ) (k : Fin 2) {f : ℝ} (hf : f ≠ 0)
    (hden : sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) ≠ 0) :
    pllNoiseTF κ k (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) =
      (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) := by
  have hω : 2 * Real.pi * f ≠ 0 := mul_ne_zero (by positivity) hf
  have hH : pllH κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) =
      pllClosed.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) :=
    (pllClosed_eval κ hω).symm
  fin_cases k
  · simp only [pllNoiseTF, Fin.zero_eta, Matrix.cons_val_zero, hH, src, refSrc, ParamTF.eval,
      pllClosed, refTF, sEval, List.foldr_cons, List.foldr_nil, List.map_cons, List.map_nil,
      ofCoeffList_cons, ofCoeffList_nil, map_add, map_mul, map_zero, aeval_C, aeval_X, eq_ratCast,
      mul_zero, add_zero, zero_add, nL]
    push_cast
    ring
  · simp only [pllNoiseTF, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hH, src, vcoSrc,
      ParamTF.eval, pllClosed, vcoTF, sEval, List.foldr_cons, List.foldr_nil, ofCoeffList_nil,
      map_zero, mul_zero, add_zero, zero_add] at hden ⊢
    field_simp [hden]
    ring

/-- **The phase-noise mask over the loop-gain box.** For every loop gain `κ K₀` with
`κ ∈ [0.6, 1.4]` and all source densities below their declared envelopes, the output phase-noise
density of `MarginCertificate.pll` is at most the limit of each decade of `mask` on that decade. -/
theorem pll_phase_noise_mask {κ : ℝ} (hκ : κ ∈ Icc (3 / 5 : ℝ) (7 / 5))
    {S : Fin 2 → ℝ → ℝ} (hS : ∀ k, (src k).Admits (S k)) :
    ∀ d ∈ mask, ∀ f : ℝ, (d.lo : ℝ) ≤ f → f ≤ d.hi →
      portPSD (pllNoiseTF κ) S f ≤ d.R := by
  have hκ' : κ ∈ Icc ((3 / 5 : ℚ) : ℝ) ((7 / 5 : ℚ) : ℝ) := by push_cast; exact hκ
  have hpos : ∀ r ∈ rows, 0 < r.band.lo := by decide
  intro d hd f h1 h2
  have hc := List.all_eq_true.1 mask_check.2 d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨c, hc', hc1, hc2⟩ := exists_mem_of_piecesCover hc.2 h1 h2
  have hrow : c.row d.R ∈ rows := List.mem_flatMap.2 ⟨d, hd, List.mem_map.2 ⟨c, hc', rfl⟩⟩
  refine portPSD_le_of_budgetCheck mask_check.1 hS hκ' (fun r hr k g hg => ?_) _ hrow f
    (FreqBand.mem_of_nonneg ((by exact_mod_cast hc.1 : (0 : ℝ) ≤ d.lo).trans h1) hc1
      (by simpa [Cell.row] using hc2))
  have hgne : g ≠ 0 :=
    abs_ne_zero.1 ((lt_of_lt_of_le (by exact_mod_cast hpos r hr) hg.1).ne')
  exact pllNoiseTF_eq κ k hgne

/-- **The RMS phase error over the loop-gain box.** For every loop gain of the box and all source
densities below their declared envelopes, if the output phase-noise density of
`MarginCertificate.pll` is measurable on `(1000, 10000000]`, the RMS phase error over
`[1 kHz, 10 MHz]` is at most `0.014` rad. -/
theorem pll_rms_phase_error {κ : ℝ} (hκ : κ ∈ Icc (3 / 5 : ℝ) (7 / 5))
    {S : Fin 2 → ℝ → ℝ} (hS : ∀ k, (src k).Admits (S k))
    (hm : AEStronglyMeasurable (portPSD (pllNoiseTF κ) S)
      (volume.restrict (uIoc (1000 : ℝ) 10000000))) :
    √(∫ f in (1000 : ℝ)..10000000, portPSD (pllNoiseTF κ) S f) ≤ 7 / 500 := by
  have hκ' : κ ∈ Icc ((3 / 5 : ℚ) : ℝ) ((7 / 5 : ℚ) : ℝ) := by push_cast; exact hκ
  obtain ⟨-, hb⟩ := integral_portPSD_le_sum bands_check.1 hS hκ'
    (fun k f hf => pllNoiseTF_eq κ k
      (lt_trans (by norm_num) (by simpa using hf.1 : (1000 : ℝ) < f)).ne') hm
  refine Real.sqrt_le_iff.2 ⟨by norm_num, hb.trans ?_⟩
  simpa using (Rat.cast_le (K := ℝ)).2 bands_check.2

end CslibFrontierTests.PLLPhaseNoise
