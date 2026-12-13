/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyEnergy
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyWidths
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Prices.Law
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WireWidthCover

/-!
# Covers of six-party wire powers by bounded-width supplies

For each pair of demand widths, `exists_supply_cover` gives a finite menu of
supply tensors that works for every positive error exponent. Each sufficiently
large power is a sum of restrictions of products from the menu. The total widths
in each product satisfy a quadratic energy bound.

This is a variant of the base-cover step in [OpenAI2026EuclideanSpectrum], “Conversion of
a fixed motif” (24 November 2026, `compressor.tex`, lines 80–100). We use integer rounding
with an additive energy allowance and asymptotic spectral comparison.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

open Finset WireWidthCover Cslib.Circuits.Arithmetic.Separation.Prices

/-- First endpoint of each of the two exterior wires. -/
@[expose] def demandSrc : Demand → Party
  | .ab => .a
  | .cd => .c

/-- Second endpoint of each of the two exterior wires. -/
@[expose] def demandTgt : Demand → Party
  | .ab => .b
  | .cd => .d

/-- A fixed finite supply family gives subexponential covers of all large powers of
the demand. The additive allowance before taking powers is independent of the widths. -/
theorem exists_supply_cover {K : Type} [Field K] {H : ℝ} (hH : 31 / 16 < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Demand → ℕ, ∃ W : Finset (Supply → ℕ),
      (∀ w ∈ W, ∑ e, (w e : ℝ) ^ 2 / (supplyMass e : ℝ) ≤
        H * (3 * (b .ab : ℝ) ^ 2 + (b .cd : ℝ) ^ 2) + C) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ (m : ℕ) (v : Fin m → W → ℕ),
        (m : ℝ) ≤ 2 ^ (ε * n) ∧ (∀ i, ∑ w, v i w = n) ∧
        (∀ i, ∑ e, (∑ w : W, (v i w : ℝ) * w.val e) ^ 2 / (supplyMass e : ℝ) ≤
          (n : ℝ) ^ 2 * (H * (3 * (b .ab : ℝ) ^ 2 + (b .cd : ℝ) ^ 2) + C)) ∧
        ((binaryWireProduct K demandSrc demandTgt b) ^ n).CoveredBy
          (fun i => PartyTensor.prod fun w : W => (binaryWireProduct K supplySrc supplyTgt
            w.val) ^ v i w) := by
  obtain ⟨C, hC, hc⟩ := exists_supply_widths_of_energy_slack (K := K) hH
  refine ⟨C, hC, fun b => ?_⟩
  apply exists_width_cover demandSrc demandTgt supplySrc supplyTgt b (fun e => supplyMass e)
    (fun e => by exact_mod_cast supplyMass_pos e)
  intro F
  rw [show (univ : Finset Demand) = {.ab, .cd} by decide]
  simpa [demandSrc, demandTgt] using hc b F

end Cslib.Circuits.Frontier.SixPartyLayout
