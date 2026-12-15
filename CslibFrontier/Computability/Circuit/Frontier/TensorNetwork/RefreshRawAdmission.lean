/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshRawIndex

/-!
# Integer admission of raw refresh indices

Clearing the normalized port mass and the denominator of the rational slope leaves two
natural-number scores. The result applies to arbitrary raw words at one physical region.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open Finset RotationMap

variable {D : Type} [Fintype D] {n : ℕ}

/-- The score computed for an array of physical widths. -/
@[expose] def squareScore {ι : Type} [Fintype ι] (w : ι → ℕ) := ∑ i, (w i) ^ 2

/-- Both sides of the refresh energy test use only natural sums and products. -/
@[expose] def refreshEnergyCheck (ports degree pos neg den allowance old newScore : ℕ) : Bool :=
  decide (degree * den * newScore + ports * neg * old ≤
    ports * pos * old + ports * den * allowance)

theorem refreshEnergyCheck_eq (hn : 0 < n) {degree : ℕ} (hd : 0 < degree) (rate : ℚ)
    (C : ℕ) (old : RefreshTie (Fin n) → ℕ) (w : Fin n × D → ℕ) :
    refreshEnergyCheck n degree rate.num.toNat (-rate.num).toNat rate.den C (squareScore old)
      (squareScore w) = admitsRefresh degree rate C old w := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hd' : (0 : ℚ) < degree := by exact_mod_cast hd
  have den : (0 : ℚ) < rate.den := by exact_mod_cast rate.den_pos
  have num : (rate.num.toNat : ℚ) - (-rate.num).toNat = rate.num := by
    have h : (rate.num.toNat : ℤ) - (-rate.num).toNat = rate.num := by omega
    exact_mod_cast h
  have eqRate : ((rate.num.toNat : ℚ) - (-rate.num).toNat) / rate.den = rate := by
    rw [num, rate.num_div_den]
  have castScore {ι : Type} [Fintype ι] (f : ι → ℕ) :
      (squareScore f : ℚ) = ∑ i, (f i : ℚ) ^ 2 := by simp [squareScore]
  unfold refreshEnergyCheck admitsRefresh
  rw [Fintype.card_fin, ← Finset.sum_div, ← castScore w, ← castScore old]
  congr 1
  apply propext
  calc
    _ ↔ (degree * (rate.den : ℚ) * squareScore w + n * (-rate.num).toNat * squareScore old ≤
        n * (rate.num.toNat : ℚ) * squareScore old + n * rate.den * C) := by exact_mod_cast Iff.rfl
    _ ↔ _ := by
      conv_rhs => rw [← eqRate]
      rw [div_le_iff₀ (div_pos hn' hd')]
      field_simp
      constructor <;> intro h <;> linarith only [h]

/-- Legal physical refresh rows are precisely the bounded rows passing the integer test. -/
theorem legalRaw_iff_energyCheck {degree : ℕ} (hn : 0 < n) (hd : 0 < degree) (rate : ℚ)
    (C u s bound : ℕ) (old : RefreshTie (Fin n) → ℕ) (raw : Fin n × D → ℕ) :
    LegalRaw old degree rate C u s bound raw ↔
      (∀ e, raw e ≤ u * bound) ∧ refreshEnergyCheck n degree rate.num.toNat (-rate.num).toNat
        rate.den C (squareScore old) (squareScore (fun e => u * s + raw e)) = true := by
  rw [refreshEnergyCheck_eq hn hd]
  rfl

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan
