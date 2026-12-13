/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyEnergy
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WireWidthRounding

/-!
# Integer supply widths for the six-party energy inequality

In the conversion of a fixed motif in [OpenAI2026EuclideanSpectrum], widths are dual to
spectral wire distances. For the six-party motif, every spectral point admits integral
supply widths that dominate the demand price. With any slack above the energy coefficient
31/16, the rounding costs an additive constant independent of the demand widths and the point.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

open Finset

/-- For every positive slack, a uniform additive constant suffices to round the dual real
optimizer to integral widths. The demand and supply prices are logarithms to base two. -/
theorem exists_supply_widths_of_energy_slack {K : Type} [Field K]
    {H : ℝ} (hH : 31 / 16 < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Demand → ℕ) (F : Cslib.PartyTensor.SpectralPoint K Party),
      ∃ w : Supply → ℕ,
        (b .ab : ℝ) * F.wireExponent .a .b + (b .cd : ℝ) * F.wireExponent .c .d ≤
          ∑ e, (w e : ℝ) * F.wireExponent (supplySrc e) (supplyTgt e) ∧
        ∑ e, (w e : ℝ) ^ 2 / (supplyMass e : ℝ) ≤
          H * (3 * (b .ab : ℝ) ^ 2 + (b .cd : ℝ) ^ 2) + C := by
  let q (e : Supply) : ℝ := supplyMass e
  have hq (e : Supply) : 0 < q e := by dsimp [q]; exact_mod_cast supplyMass_pos e
  obtain ⟨C, hC, hw⟩ := exists_integer_widths_of_price_sq_le q hq (by norm_num) hH
  refine ⟨C, hC, fun b F => ?_⟩
  let d (e : Supply) := F.wireExponent (supplySrc e) (supplyTgt e)
  let S := ∑ e, q e * (d e) ^ 2
  let P := (b .ab : ℝ) * F.wireExponent .a .b + (b .cd : ℝ) * F.wireExponent .c .d
  let E := 3 * (b .ab : ℝ) ^ 2 + (b .cd : ℝ) ^ 2
  have hd (e : Supply) : 0 ≤ d e := F.wireExponent_nonneg _ _
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hCS : P ^ 2 ≤ E * ((1 / 3 : ℝ) * F.wireExponent .a .b ^ 2 +
      F.wireExponent .c .d ^ 2) := by
    dsimp [P, E]
    nlinarith [sq_nonneg (3 * (b .ab : ℝ) * F.wireExponent .c .d -
      (b .cd : ℝ) * F.wireExponent .a .b)]
  have hPS : P ^ 2 ≤ E * ((31 / 16) * S) :=
    hCS.trans (mul_le_mul_of_nonneg_left (spectral_six_party_energy F) hE)
  exact hw d P E hd hE hPS

end Cslib.Circuits.Frontier.SixPartyLayout
