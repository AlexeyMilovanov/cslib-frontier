/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshRouting
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshStep

/-!
# Physical widths after a degree refresh

Measure the external bundle, each expander dart, and the cyclic zero-width padding
on the actual restored slots. All local field lengths grow at most linearly in the
old maximum width. Charging the squares on these slots gives the physical refresh
estimate at the reciprocal of the total number of new darts.

## Main results

* `blockWidth_le`, `copies_le` and `demandField_le` bound the fields used by a refresh table.
* `slotWidth_le` bounds the width of every restored slot, including selector bits.
* `physical_energy` bounds the total squared width times the number of physical darts.

## References

* [OpenAI2026EuclideanSpectrum], Restoring the degree.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open Finset RotationMap PartyTensor

variable {X K : Type*} {D : Type} {n W : ℕ} (P : BundlePlan X n)

/-- Width at the source of each restored physical dart. -/
@[expose] def slotWidth {pad : ℕ} (w : X → Fin n × D → ℕ) (a : (X × Fin n) × Slot D pad) : ℕ :=
  match a with
  | ((x, j), .inl ()) => ∑ k, P.width (x, j) k
  | ((x, j), .inr (.inl i)) => w x (j, i)
  | (_, .inr (.inr _)) => 0

/-- A port's external bundle contains exactly one old segment for each source port. -/
private theorem externalWidth_le (hw : ∀ e j, P.width e j ≤ W) (e : X × Fin n) :
    ∑ j, P.width e j ≤ n * W := by
  simpa using sum_le_sum (s := univ) (fun j _ => hw e j)

/-- All ties use their actual original widths, in both source and destination order. -/
theorem blockWidth_le (hw : ∀ e j, P.width e j ≤ W) (x : X) (a : RefreshTie (Fin n)) :
    P.blockWidth x a ≤ W := by
  obtain ⟨t, j, k⟩ := a
  simp only [blockWidth]
  split <;> apply hw

/-- The grid repetition count is at most the incoming maximum width plus one. -/
theorem copies_le (hw : ∀ e j, P.width e j ≤ W) (x : X) (B s : ℕ) :
    WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s ≤ W + 1 := by
  apply Nat.add_le_add_right
  exact (Nat.div_le_self ..).trans (Finset.sup_le (fun a _ => P.blockWidth_le hw x a))

/-- Padded demand fields have bounded length even at zero old width. -/
theorem demandField_le (hw : ∀ e j, P.width e j ≤ W) (x : X) (B s : ℕ)
    (z : RefreshTie (Fin n) → Fin (B + 1)) (a : RefreshTie (Fin n)) :
    let u := WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s
    (∑ _ : Fin u, s * (z a).val) ≤ (W + 1) * (s * B) := by
  dsimp only
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Nat.mul_le_mul (P.copies_le hw x B s) (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (z a).isLt))

variable [Fintype D] {G : RotationMap (Fin n) D} {B s d₀ A : ℕ} {rate : ℚ}
    (S : (z : RefreshTie (Fin n) → Fin (B + 1)) → RefreshTable G (fun a => s * (z a).val) K)

/-- Every restored physical slot, including its selector bits, has a common linear
width bound independent of the block, its base graph, and its chosen payloads. -/
theorem slotWidth_le (hw : ∀ e j, P.width e j ≤ W)
    (z : X → RefreshTie (Fin n) → Fin (B + 1))
    (t : (x : X) → Admitted (D := D) (P.blockWidth x) d₀ rate A
      (WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s) s (S (z x)).bound)
    {pad : ℕ} (a : (X × Fin n) × Slot D pad) :
    P.slotWidth (fun x => (t x).arcWidth) a ≤
      (W + 1) * max n (s + univ.sup (fun y => (S y).bound)) := by
  obtain ⟨⟨x, j⟩, _ | i | pad⟩ := a
  · exact (P.externalWidth_le hw _).trans (by
      rw [Nat.mul_comm n W]
      exact Nat.mul_le_mul (by omega) (le_max_left ..))
  · let u := WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s
    have hv : ((t x).val (j, i)).val ≤ u * (S (z x)).bound :=
      Nat.le_of_lt_succ ((t x).val (j, i)).isLt
    calc
      _ ≤ u * s + u * (S (z x)).bound := Nat.add_le_add_left hv _
      _ = u * (s + (S (z x)).bound) := (Nat.mul_add ..).symm
      _ ≤ _ := Nat.mul_le_mul (P.copies_le hw x B s)
        ((Nat.add_le_add_left (le_sup (f := fun y => (S y).bound) (mem_univ (z x))) _).trans
          (le_max_right ..))
  · exact Nat.zero_le _

variable [Fintype X]

/-- The individual squared widths charged by the port estimate enumerate all the
actual restored outgoing slots. -/
private theorem slotSquares (pad : ℕ) (w : X → Fin n × D → ℕ) :
    (∑ a : (X × Fin n) × Slot D pad, (P.slotWidth w a : ℝ) ^ 2) =
      (∑ e, ((∑ j, P.width e j : ℕ) : ℝ) ^ 2) + ∑ x, ∑ e, (w x e : ℝ) ^ 2 := by
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, slotWidth, sum_add_distrib]

/-- The mass-normalized energy estimate holds on the restored dart type with every
external, internal, and padding slot charged at its true reciprocal mass. -/
theorem physical_energy {d₀ : ℕ} (hf : 1 + Fintype.card D ≤ d₀)
    (rate : ℚ) (A : ℕ) (w : X → Fin n × D → ℕ)
    (admit : ∀ x, admitsRefresh d₀ rate A (P.blockWidth x) (w x)) :
    let pad := d₀ - (1 + Fintype.card D)
    let E := (X × Fin n) × Slot D pad
    (Fintype.card E : ℝ) * (∑ a : E, (P.slotWidth w a : ℝ) ^ 2) ≤
      (d₀ + 2 * (rate : ℝ)) *
        ((Fintype.card (X × Fin n) : ℝ) * n * ∑ e, ∑ j, (P.width e j : ℝ) ^ 2) +
      A * (Fintype.card (X × Fin n) : ℝ) ^ 2 := by
  dsimp only
  rw [P.slotSquares, Fintype.card_prod, card_slot hf, Nat.cast_mul, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul]
  exact P.energy_at_arc_mass (by omega) rate A w admit

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan
