/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests: output noise of a two-pole active low-pass)

import CslibFrontier.Languages.Electrical.IntegratedNoise

/-! # Output noise of a two-pole active low-pass

The second client of #11254 (milestone 5): a unity-gain two-pole low-pass with
`f₀ ≈ 10 kHz` and `Q ≈ 0.7071` (Butterworth), `H (s) = 1 / (1 + s / (Q ω₀) + s² / ω₀²)` with
`ω₀ = 62832 rad/s` (`lowPass`), and two declared sources at its input:

* the voltage noise of the preceding amplifier, `e_n² (1 + f_c / f)` with `e_n = 10 nV/√Hz` and
  the flicker corner `f_c = 100 Hz`, that is `10⁻¹⁶ + 10⁻¹⁴ / f` in `V² / Hz`;
* the thermal noise `4 k_B T R` of the `10 kΩ` input resistor at `T = 300 K`, about
  `1.66 · 10⁻¹⁶ V² / Hz` (`Cslib.Electrical.boltzmann`; the Johnson–Nyquist density is cited from
  memory in `NoiseFloor`), in series with the input.

The model is not a circuit analysis: both sources are referred to the filter input, the
op-amp's own noise and the noise of the other resistor are not modelled, and the levels are
declared assumptions of this example.

## What is certified

* `opamp_density`: the output density is at most `1.5 · 10⁻¹⁵ V² / Hz` on `[10 Hz, 100 Hz]`,
  `4 · 10⁻¹⁶` on `[100 Hz, 10 kHz]`, `1.5 · 10⁻¹⁶` on `[10 kHz, 30 kHz]` and `4 · 10⁻¹⁸` on
  `[30 kHz, 100 kHz]`.
* `opamp_rms`: the RMS output noise over `[10 Hz, 100 kHz]` is at most `2.5 µV`; the certified
  bound of the integral is about `5.72 · 10⁻¹² V²` (`2.39 µV`).

The white part alone (the thermal source) integrated over all frequencies would be
`(4 k_B T R / 2) ‖h‖₂²` by Parseval's identity, the impulse-energy form of #9016's milestone 2;
see the module docstring of `CslibFrontier.Languages.Electrical.IntegratedNoise` for why that
comparison is stated and not proved.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OpAmpNoise

open Set MeasureTheory Cslib.LinearAlgebra Cslib.RealRoot Cslib.Electrical

/-- The Butterworth low-pass `1 / (1 + s / (Q ω₀) + s² / ω₀²)`, `ω₀ = 62832`,
`1 / Q = 1.41421`. -/
def lowPass : ParamTF := ⟨[[1]], [[1, 141421 / (100000 * 62832), 1 / 62832 ^ 2]]⟩

/-- The thermal density `4 k_B T R` of `10 kΩ` at `300 K`, in `V² / Hz`. -/
def thermal : ℚ := 4 * boltzmann * 300 * 10000

/-- The amplifier noise, `10⁻¹⁶ + 10⁻¹⁴ / f` for `|f| ≥ 1 Hz`, and the resistor noise. -/
def src : Fin 2 → ShapedSource :=
  ![⟨lowPass, ⟨[⟨⟨1, none⟩, [1 / 10 ^ 16, 1 / 10 ^ 14]⟩]⟩, []⟩,
    ⟨lowPass, ⟨[⟨⟨0, none⟩, [thermal]⟩]⟩, []⟩]

/-- A band `[lo, hi]` in hertz with the squared gain bound `g`, a chain for the logarithm and the
limit `R` of the output density. -/
structure Cell where
  /-- The lower edge. -/
  lo : ℚ
  /-- The upper edge. -/
  hi : ℚ
  /-- The bound of `‖lowPass‖²`. -/
  g : ℚ
  /-- The chain from `lo` to `hi`. -/
  chain : List ℚ
  /-- The limit of the output density. -/
  R : ℚ

/-- The upper data of a cell. -/
def Cell.upper (c : Cell) : Fin 2 → BudgetTerm := fun _ => ⟨0, c.g, .leaf, .leaf⟩

/-- The six bands from `10 Hz` to `100 kHz`. -/
def cells : List Cell := [
  ⟨10, 100, 103 / 100, [15, 22, 32, 46, 68, 100], 15 / 10 ^ 16⟩,
  ⟨100, 1000, 51 / 50, [147, 215, 316, 464, 681, 1000], 4 / 10 ^ 16⟩,
  ⟨1000, 3000, 51 / 50, [1201, 1442, 1732, 2080, 2498, 3000], 4 / 10 ^ 16⟩,
  ⟨3000, 10000, 253 / 250, [3667, 4481, 5477, 6694, 8182, 10000], 4 / 10 ^ 16⟩,
  ⟨10000, 30000, 511 / 1000, [12009, 14422, 17321, 20801, 24980, 30000], 15 / 10 ^ 17⟩,
  ⟨30000, 100000, 1 / 80, [36666, 44814, 54772, 66943, 81819, 100000], 4 / 10 ^ 18⟩]

/-- The requirement rows. -/
def rows : List (BudgetRow 2) := cells.map fun c => ⟨⟨c.lo, some c.hi⟩, c.R, c.upper, none⟩

/-- The bands of integration. -/
def bands : List (BandIntegral 2) := cells.map fun c => ⟨c.lo, c.hi, c.upper, c.chain⟩

theorem opamp_check :
    budgetCheck src 0 1 rows = true ∧ bandsOk src 0 1 10 bands 100000 = true ∧
      (bands.map (BandIntegral.bound src)).sum ≤ (25 / 10 ^ 7) ^ 2 := by
  decide +kernel

/-- **The output density on bands.** For all source densities below their declared envelopes,
the output density is at most each cell's limit on its band. -/
theorem opamp_density {S : Fin 2 → ℝ → ℝ} (hS : ∀ k, (src k).Admits (S k)) :
    ∀ c ∈ cells, ∀ f : ℝ, (c.lo : ℝ) ≤ f → f ≤ c.hi →
      portPSD (fun k => (src k).tf.eval 0) S f ≤ c.R := by
  intro c hc f h1 h2
  have h0 : (0 : ℝ) ≤ c.lo := by
    have : ∀ c ∈ cells, 0 ≤ c.lo := by decide
    exact_mod_cast this c hc
  exact portPSD_le_of_budgetCheck opamp_check.1 hS (κ := 0) (by norm_num)
    (fun _ _ _ _ _ _ => rfl) _ (List.mem_map.2 ⟨c, hc, rfl⟩) f
    (FreqBand.mem_of_nonneg (h0.trans h1) h1 (by simpa using h2))

/-- **The RMS output noise over `[10 Hz, 100 kHz]`** is at most `2.5 µV`, for all source
densities below their declared envelopes whose output density is measurable on `(10, 100000]`. -/
theorem opamp_rms {S : Fin 2 → ℝ → ℝ} (hS : ∀ k, (src k).Admits (S k))
    (hm : AEStronglyMeasurable (portPSD (fun k => (src k).tf.eval 0) S)
      (volume.restrict (uIoc (10 : ℝ) 100000))) :
    √(∫ f in (10 : ℝ)..100000, portPSD (fun k => (src k).tf.eval 0) S f) ≤ 25 / 10 ^ 7 := by
  obtain ⟨-, hb⟩ := integral_portPSD_le_sum opamp_check.2.1 hS (κ := 0) (by norm_num)
    (fun _ _ _ _ => rfl) hm
  refine Real.sqrt_le_iff.2 ⟨by norm_num, hb.trans ?_⟩
  simpa using (Rat.cast_le (K := ℝ)).2 opamp_check.2.2

end CslibFrontierTests.OpAmpNoise
