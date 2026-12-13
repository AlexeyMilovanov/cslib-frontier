/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the phase-margin checks)

public import CslibFrontier.Algorithms.LinearAlgebra.MarginCertificate
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Tests for kernel-checked phase sectors, crossover bands and phase margins

A `module` client: every acceptance and rejection is closed by `decide +kernel`, and the real
statements come from the public soundness theorems.

* **A type II loop with a lead network**, `L (s) = 27 (1 + s) / (s² (s + 9))`, the shape of a
  charge-pump PLL with a second-order loop filter. Since `-L (i ω) = 27 (1 + i ω) / (ω² (9 + i ω))`,
  `arg (-L (i ω)) = arctan ω - arctan (ω / 9)`, with `tan (arg (-L (i ω))) = 8 ω / (9 + ω²)`: the
  phase lead peaks at `ω = 3` with `tan = 4/3`, and on `[1, 9]` its minimum `tan = 4/5` is attained
  at both ends. The sector check accepts `t = 4/5` on `[1, 9]` and rejects `t = 81/100` with the
  witness `ω = 1`. The gain crossover is `ω = 3` exactly, with phase margin `arctan (4/3) ≈ 53.1°`:
  the phase-margin check proves `PM ≥ 45°` with the crossover in `[2, 5]`, and for every gain
  factor `K ∈ [1/2, 2]` with the crossover in `[3/2, 6]` (numerically, untrusted: crossovers
  `1.708` and `5.270`, margin `48.9°` at both ends). The refutation check proves that
  `PM ≥ 60°` fails, by a crossover in `[29/10, 31/10]` with `arg (-L) < arctan (17/10) < π/3`.
* **The charge-pump PLL of #9894**: Dean Banerjee, *PLL Performance, Simulation, and Design*,
  5th ed. (TI SNAA106C, May 2017), Chapter 38, Appendix A, "A Second Order Loop Filter Design":
  the specifications (`KPD = 1 mA`, `KVCO = 60 MHz/V`, `fVCO = 1960 MHz`, `fPD = 50 kHz`, a
  `10 kHz` loop bandwidth with `49.2°` of phase margin) on p. 342 and the results (`N = 39200`,
  `C1 = 0.145 nF`, `C2 = 0.906 nF`, `R2 = 47.776 kΩ`) on p. 343; the filter impedance is
  Eq. 38.1, the open loop `G (s) = KPD KVCO Z (s) / s` is Eq. 15.8 (p. 116), the bandwidth is
  where `‖G‖ = N` (Eq. 15.9) and the phase margin is `∠G + 180°` (Eq. 15.10), that is
  `arg (-L)` for `L = G / N`. Rows R2 and R3 of #9894: every crossover lies in
  `[6.5 kHz, 13.5 kHz]` and has `PM ≥ 45°`, for every loop gain `K ∈ [0.6, 1.4] K₀` (the spread
  and the thresholds are #9894's choices, not Banerjee's). Numerically (untrusted) the nominal
  loop crosses over at `10.007 kHz` with `49.2°`, and the smallest phase on the band is `46.8°`,
  at `6.5 kHz`. The loop is written by hand from these formulas; reading it from netlist text is
  #9894 milestone 1.
-/

namespace CslibFrontierTests.MarginCertificate

open Complex Cslib.LinearAlgebra

/-! ### A type II loop with a lead network -/

/-- `L (s) = 27 (1 + s) / (s³ + 9 s²)` in controllable canonical form. -/
def lead : RatLTI 3 1 1 :=
  ⟨[[0, 1, 0], [0, 0, 1], [0, 0, -9]], [[0], [0], [1]], [[27, 27, 0]], [[0]]⟩

example : (lead.charCoeffs == [0, 0, 9, 1]) = true := by decide +kernel
example : (lead.numCoeffs 0 0 == [27, 27]) = true := by decide +kernel

/-- The sector of slope `4/5` holds on `[1, 9]`, tight at both ends. -/
theorem lead_sector : lead.phaseSectorOn 0 0 ⟨1, some 9⟩ (4 / 5) = true := by decide +kernel

/-- **The phase on `[1, 9]`**: `arctan (4/5) ≤ arg (-L (i ω))` wherever `L (i ω) ≠ 0`. -/
example {ω : ℝ} (h₁ : 1 ≤ ω) (h₂ : ω ≤ 9) (h0 : lead.toSystem.transferFunction (ω * I) 0 0 ≠ 0) :
    Real.arctan (4 / 5) ≤ arg (-lead.toSystem.transferFunction (ω * I) 0 0) := by
  have hω : (⟨1, some 9⟩ : FreqBand).Mem ω := ⟨by
    rw [abs_of_nonneg (by linarith)]; simpa using h₁, fun b hb => by
      simp only [Option.mem_def, Option.some.injEq] at hb; subst hb
      rw [abs_of_nonneg (by linarith)]; simpa using h₂⟩
  have := (lead.neg_mem_phaseSector_of_phaseSectorOn lead_sector (by linarith) hω).2
  have e := (arctan_le_arg_iff (t := ((4 / 5 : ℚ) : ℝ)) (by norm_num) (neg_ne_zero.2 h0)).2 this
  push_cast at e
  exact e

/-- **Just above the phase, a witness**: the slope `81/100` fails at `ω = 1`. -/
theorem lead_sector_violated :
    lead.phaseSectorVerdict 0 0 ⟨1, some 9⟩ (81 / 100) = .violated 1 := by decide +kernel

example : lead.phaseSectorVerdict 0 0 ⟨1, some 9⟩ (4 / 5) = .proved := by decide +kernel

/-- At `ω = 1`, `-L (i)` is outside the sector of slope `81/100`, so its argument is below
`arctan (81/100)`. -/
example : arg (-lead.toSystem.transferFunction (1 * I) 0 0) < Real.arctan (81 / 100) := by
  have h := lead.phaseSectorVerdict_holds 0 0 ⟨1, some 9⟩ (81 / 100)
  rw [lead_sector_violated] at h
  obtain ⟨-, hU, hn⟩ := h
  have hp : lead.pointOk ⟨1, some 9⟩ 1 = true := by decide +kernel
  have hg := (lead.sq_norm_eq_sqGainAt hp 0 0).2.2
  have hpos : 0 < lead.sqGainAt 0 0 1 := by decide +kernel
  have hne : -lead.toSystem.transferFunction (((1 : ℚ) : ℝ) * I) 0 0 ≠ 0 := by
    rw [neg_ne_zero]; intro h0; rw [h0, norm_zero] at hg
    exact absurd hg (by have : (0 : ℝ) < lead.sqGainAt 0 0 1 := by exact_mod_cast hpos
                        simp; linarith)
  have := not_le.1 fun hle => hn fun _ => (arctan_le_arg_iff (by norm_num) hne).1 hle
  push_cast at this
  exact this

/-- `PM ≥ 45°` with the crossover in `[2, 5]`. -/
theorem lead_margin : lead.phaseMarginGe 0 0 2 5 1 1 1 = true := by decide +kernel

/-- **Phase margin of at least `45°`**: every gain crossover `ω > 0` lies in `[2, 5]` and has
`π / 4 ≤ arg (-L (i ω))`. -/
example {ω : ℝ} (h0 : 0 < ω) (hc : ‖lead.toSystem.transferFunction (ω * I) 0 0‖ = 1) :
    2 ≤ ω ∧ ω ≤ 5 ∧ Real.pi / 4 ≤ arg (-lead.toSystem.transferFunction (ω * I) 0 0) := by
  have h := lead.phaseMargin_of_phaseMarginGe lead_margin (K := 1) (by simp) (by simp) h0
    (by simpa using hc)
  simp only [ofReal_one, one_mul, Rat.cast_one, Real.arctan_one] at h
  push_cast at h
  exact h

/-- `PM ≥ 45°` for every gain factor in `[1/2, 2]`, with the crossover in `[3/2, 6]`. -/
theorem lead_margin_box : lead.phaseMarginGe 0 0 (3 / 2) 6 (1 / 2) 2 1 = true := by
  decide +kernel

/-- **Phase margin over a gain interval**: for every `K ∈ [1/2, 2]`, every crossover of `K L` lies
in `[3/2, 6]` and has `π / 4 ≤ arg (-K L (i ω))`. -/
example {K ω : ℝ} (hK₁ : 1 / 2 ≤ K) (hK₂ : K ≤ 2) (h0 : 0 < ω)
    (hc : ‖(K : ℂ) * lead.toSystem.transferFunction (ω * I) 0 0‖ = 1) :
    3 / 2 ≤ ω ∧ ω ≤ 6 ∧
      Real.pi / 4 ≤ arg (-((K : ℂ) * lead.toSystem.transferFunction (ω * I) 0 0)) := by
  have h := lead.phaseMargin_of_phaseMarginGe lead_margin_box (K := K) (by push_cast; linarith)
    (by push_cast; linarith) h0 hc
  simp only [Rat.cast_one, Real.arctan_one] at h
  push_cast at h
  exact h

/-- The crossover band cannot be narrowed to `[2, 5]` over the gain interval, and the slope cannot
be raised to `4/3` (the peak of the lead, attained only at `ω = 3`). -/
example : lead.phaseMarginGe 0 0 2 5 (1 / 2) 2 1 = false := by decide +kernel
example : lead.phaseMarginGe 0 0 2 5 1 1 (4 / 3) = false := by decide +kernel

/-- `PM ≥ arctan (17/10)` fails: a crossover in `[29/10, 31/10]` has a smaller margin. -/
theorem lead_refuted : lead.phaseMarginRefuted 0 0 (29 / 10) (31 / 10) (17 / 10) = true := by
  decide +kernel

/-- **`PM ≥ 60°` is refuted**: some crossover `ω ∈ [2.9, 3.1]` has `arg (-L (i ω)) < π / 3`. -/
example : ∃ ω : ℝ, 29 / 10 ≤ ω ∧ ω ≤ 31 / 10 ∧ ‖lead.toSystem.transferFunction (ω * I) 0 0‖ = 1 ∧
    arg (-lead.toSystem.transferFunction (ω * I) 0 0) < Real.pi / 3 := by
  obtain ⟨ω, h₁, h₂, hc, harg⟩ := lead.exists_crossover_of_phaseMarginRefuted lead_refuted
  push_cast at h₁ h₂
  refine ⟨ω, h₁, h₂, hc, harg.trans ?_⟩
  rw [← Real.arctan_sqrt_three, Real.arctan_lt_arctan_iff]
  push_cast
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-! ### The charge-pump PLL of #9894 -/

/-- **The open loop of Banerjee's second-order design** at the nominal loop gain `K₀`:
`L₀ (s) = KPD KVCO Z (s) / (N s)` with `Z (s) = (1 + s T2) / (s (C1 + C2) (1 + s T1))`,
`T1 = C1 C2 R2 / (C1 + C2)` and `T2 = R2 C2`, for `KPD = 1 mA` per cycle, `KVCO = 60 MHz/V`,
`N = 39200`, `C1 = 0.145 nF`, `C2 = 0.906 nF` and `R2 = 47.776 kΩ`; phase in cycles and time in
seconds, so `ω` is in rad/s. In controllable canonical form,
`L₀ (s) = g (1 + s T2) / (s³ + s² / T1)` with `g = KPD KVCO / (N (C1 + C2) T1)`. -/
@[expose] public def pll : RatLTI 3 1 1 :=
  let KPD : ℚ := 1 / 1000
  let KVCO : ℚ := 60000000
  let N : ℚ := 39200
  let C1 : ℚ := 145 / 10 ^ 12
  let C2 : ℚ := 906 / 10 ^ 12
  let R2 : ℚ := 47776
  let T1 := C1 * C2 * R2 / (C1 + C2)
  let g := KPD * KVCO / (N * (C1 + C2) * T1)
  ⟨[[0, 1, 0], [0, 0, 1], [0, 0, -(1 / T1)]], [[0], [0], [1]], [[g, g * (R2 * C2), 0]], [[0]]⟩

/-- The characteristic polynomial `s³ + s² / T1` and the numerator `g + g T2 s`, exactly. -/
example : (pll.charCoeffs == [0, 0, 3284375000000 / 19613541, 1] &&
    pll.numCoeffs 0 0 == [78125000000000000000000 / 320354503, 15000000000000 / 1421]) = true := by
  decide +kernel

/-- R2 and R3 on `[2 · 3.1416 · 6500, 2 · 3.1415 · 13500]` rad/s, for every gain in
`[0.6, 1.4] K₀`. -/
theorem pll_margin : pll.phaseMarginGe 0 0 (204204 / 5) (169641 / 2) (3 / 5) (7 / 5) 1 = true := by
  decide +kernel

/-- **#9894 rows R2 and R3 over the loop-gain box.** For every loop gain `K = κ K₀` with
`κ ∈ [0.6, 1.4]` and every frequency `f > 0` in hertz at which the open loop crosses unity gain,
`|κ L₀ (2 π i f)| = 1`: `6.5 kHz ≤ f ≤ 13.5 kHz`, and the phase margin there is at least `45°`. -/
theorem pll_R2_R3 {κ f : ℝ} (hκ₁ : 3 / 5 ≤ κ) (hκ₂ : κ ≤ 7 / 5) (hf : 0 < f)
    (hc : ‖(κ : ℂ) * pll.toSystem.transferFunction ((2 * Real.pi * f : ℝ) * I) 0 0‖ = 1) :
    6500 ≤ f ∧ f ≤ 13500 ∧
      Real.pi / 4 ≤
        arg (-((κ : ℂ) * pll.toSystem.transferFunction ((2 * Real.pi * f : ℝ) * I) 0 0)) := by
  have := Real.pi_gt_d4
  have := Real.pi_lt_d4
  have h := pll.phaseMargin_of_phaseMarginGe pll_margin (K := κ) (by push_cast; linarith)
    (by push_cast; linarith) (by positivity) hc
  simp only [Rat.cast_one, Real.arctan_one] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  push_cast at h₁ h₂
  exact ⟨by nlinarith, by nlinarith, h₃⟩

end CslibFrontierTests.MarginCertificate
