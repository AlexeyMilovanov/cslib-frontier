/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyEnergy
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WireEnergyGrid

/-!
# A finite integer grid for six-party demand widths

For an arbitrary demand, divide both widths into the same number of blocks and round each
block to the next strictly larger integer, even for an exact multiple.
The grid is fixed before choosing the tensor power. Its size
controls the squared-energy cost of both the padding and the selector header.
This gives an integer-division implementation of the grid step in “Conversion of a fixed
motif” in [OpenAI2026EuclideanSpectrum].
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

open Finset

/-- Number of base blocks to use with grid size `B` and tensor power `n`. -/
def gridCopies (b : Demand → ℕ) (B n : ℕ) : ℕ :=
  WireEnergyGrid.copies (max (b .ab) (b .cd)) B n

/-- The integral demand direction to use in each copy of the powered base. -/
def gridDirection (b : Demand → ℕ) (B n : ℕ) (e : Demand) : ℕ :=
  WireEnergyGrid.direction (b e) (max (b .ab) (b .cd)) B n

/-- Squared width norm of the two demand edges with masses `1/3` and `1`. -/
def demandEnergy (b : Demand → ℕ) : ℝ := 3 * (b .ab : ℝ) ^ 2 + (b .cd : ℝ) ^ 2

/-- Squared width norm of the supply motif with its prescribed edge masses. -/
noncomputable def supplyEnergy (w : Supply → ℕ) : ℝ :=
  ∑ e, (w e : ℝ) ^ 2 / (supplyMass e : ℝ)

private def demandWeight : Demand → ℝ
  | .ab => 3
  | .cd => 1

private theorem weighted_demand (b : Demand → ℕ) :
    WireEnergyGrid.energy demandWeight b = demandEnergy b := by
  unfold WireEnergyGrid.energy
  rw [show (univ : Finset Demand) = {.ab, .cd} by decide]
  simp [demandWeight, demandEnergy]

private theorem weighted_supply (w : Supply → ℕ) :
    WireEnergyGrid.energy (fun e => 1 / (supplyMass e : ℝ)) w = supplyEnergy w := by
  apply sum_congr rfl
  intro e _
  ring

/-- The grid bound includes padding to whole tensor powers and copying an `n`-bit selector on
every edge of every block. A grid chosen once works for any later fixed power `n`, with an
additive constant independent of both the demand and its selected supply payload. -/
theorem exists_grid_of_energy_slack {h H C : ℝ} (hH : h < H) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 0 < n → ∃ A : ℝ, 0 ≤ A ∧ ∀ b : Demand → ℕ,
      let u := gridCopies b B n
      let z := gridDirection b B n
      (∀ e, z e ≤ B) ∧ (∀ e, b e ≤ u * (n * z e)) ∧
      ∀ w : Supply → ℕ,
        supplyEnergy w ≤ ((u * n : ℕ) : ℝ) ^ 2 * (h * demandEnergy z + C) →
        supplyEnergy (fun e => u * n + w e) ≤ H * demandEnergy b + A := by
  let M (b : Demand → ℕ) := max (b .ab) (b .cd)
  have hm (b) (e : Demand) : b e ≤ M b := by cases e <;> simp [M]
  have hE (b) : (M b : ℝ) ^ 2 ≤ WireEnergyGrid.energy demandWeight b := by
    rw [weighted_demand]
    dsimp [M, demandEnergy]
    rcases le_total (b .ab) (b .cd) with h | h
    · rw [max_eq_right h]; linarith [sq_nonneg (b .ab : ℝ)]
    · rw [max_eq_left h]; linarith [sq_nonneg (b .ab : ℝ), sq_nonneg (b .cd : ℝ)]
  simpa only [weighted_demand, weighted_supply, demandEnergy, gridDirection, gridCopies,
    M] using
    WireEnergyGrid.exists_grid_of_energy_slack (C := C) demandWeight
      (fun e => 1 / (supplyMass e : ℝ))
      (fun e => by positivity [supplyMass_pos e]) M hm hE hH

end Cslib.Circuits.Frontier.SixPartyLayout
