/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.ShiftedHankel
public import CslibFrontier.Computability.Circuit.Frontier.Correlation.CutMultiplicity
import CslibFrontier.Computability.Circuit.Frontier.Correlation.SeededBinomialTail

/-!
# Average witness tails for the explicit shifted-Hankel target

Combine the shifted-Hankel rank estimate at a fixed data partition with either the moments of
seed-dependent crossing states or the accepting-witness tail at one fixed cut.

## Main results

* `abs_correlation_shiftedHankelTarget_le_of_stateMoments` lets each seed choose a cut and
  degree while preserving the data partition.
* `abs_correlation_shiftedHankelTarget_le_of_witnessTail_atCut` gives the finite cut criterion.
-/

public section

namespace Cslib.Circuits.Frontier

open Matrix Set
open scoped BigOperators

private theorem exists_shiftedHankel_rank_exception {m b u : ℕ}
    (D : Set (Fin (m * 2 ^ b))) {γ : ℝ} (hγ : 0 ≤ γ) (r t : ℕ)
    (hleft : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤ D.ncard)
    (hright : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤ Dᶜ.ncard) :
    ∃ B : Set (Fin (m * b + (m + m - 1 + u)) → Bool),
      (B.ncard : ℝ) / 2 ^ (m * b + (m + m - 1 + u)) ≤
        2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ t)⁻¹) ∧
      ∀ z ∉ B, 2 ^ b * r ≤
        (shiftedHankelMatrix m b u z + (shiftedHankelMatrix m b u z)ᵀ).cutRank D := by
  refine ⟨{z | (shiftedHankelMatrix m b u z + (shiftedHankelMatrix m b u z)ᵀ).cutRank D <
    2 ^ b * r}, ?_, fun _ hz => le_of_not_gt hz⟩
  rw [div_le_iff₀ (by positivity)]
  exact (ncard_bad_shiftedHankel_seeds_le (u := u) D hγ r t hleft hright).trans_eq (mul_comm _ _)

/-- **Seed-dependent circuit cuts for shifted Hankel.** The internal cut and the truncation
degree can respond to the seed. Only the induced data partition must stay fixed, so the rank
exception is paid once. Distinct witnesses with the same crossing state count once in both
moment budgets. -/
theorem abs_correlation_shiftedHankelTarget_le_of_stateMoments {σ : Signature}
    {m b u w : ℕ}
    (c : Circuit σ ((m * 2 ^ b + (m * b + (m + m - 1 + u))) + w) 1)
    (I : Interpretation σ Bool) (Acc : Set Bool)
    (D : Set (Fin (m * 2 ^ b)))
    (L : (Fin (m * b + (m + m - 1 + u)) → Bool) → Set (Compiler.Vertex c))
    (d : (Fin (m * b + (m + m - 1 + u)) → Bool) → ℕ)
    {γ q δ μ : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q) (r t : ℕ) (hd : ∀ z, 0 < d z)
    (hleft : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤ D.ncard)
    (hright : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤ Dᶜ.ncard)
    (hgap : ∀ z, (2 : ℝ) ^ ((((Compiler.graph c).edgeCut (L z)).ncard + 1) * d z) ≤
      q ^ 2 * 2 ^ (2 ^ b * r)) :
    let N := Compiler.hiddenNetwork c I fun _ => Acc
    let a := fun z (x : Fin (m * 2 ^ b) → Bool) =>
      (N.feasibleCutStates (L z) (Fin.append x z)).ncard
    (∀ z, Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹' N.readIn (L z) = D) →
    (𝔼 z, (∑ x, ((a z x - 1).choose (d z) : ℝ)) / (2 : ℝ) ^ (m * 2 ^ b)) ≤ δ →
    (𝔼 z, (∑ x, ∑ j ∈ Finset.range (d z), ((a z x).choose (j + 1) : ℝ)) /
      (2 : ℝ) ^ (m * 2 ^ b)) ≤ μ →
    |correlation (shiftedHankelTarget m b u)
      {v | ∃ y : Fin w → Bool, c.eval I (Fin.append v y) 0 ∈ Acc}| ≤
        2 * δ + √(1 + 4 * μ) * q + 2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ t)⁻¹) := by
  intro N a hD ht hm
  obtain ⟨B, hb, hρ⟩ := exists_shiftedHankel_rank_exception (u := u) D hγ r t hleft hright
  have H := N.abs_correlation_seededQuadForms_le_of_stateMoments L
    (shiftedHankelMatrix m b u) (shiftedHankelTarget m b u)
    mem_shiftedHankelTarget_append_iff B d hd hq ht hm (by
      intro z hz
      rw [hD z]
      exact (hgap z).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hρ z hz)) (sq_nonneg q)))
  simp only [N, Compiler.accepted_hiddenNetwork, Fin.forall_fin_one] at H
  exact H.trans (add_le_add le_rfl hb)

/-- At one fixed cut, a global average accepting-witness tail controls correlation with the
explicit shifted-Hankel target. The cut must leave enough data coordinates on both sides for the
rank estimate. Hidden witness inputs do not enter the seed density or the cut-rank hypothesis. -/
theorem abs_correlation_shiftedHankelTarget_le_of_witnessTail_atCut {σ : Signature}
    {m b u w d : ℕ}
    (c : Circuit σ ((m * 2 ^ b + (m * b + (m + m - 1 + u))) + w) 1)
    (I : Interpretation σ Bool) (Acc : Set Bool) (L : Set (Compiler.Vertex c))
    {γ q δ : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q) (r t : ℕ) (hd : 0 < d)
    (hleft : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤
      (Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹'
        (Compiler.hiddenNetwork c I fun _ => Acc).readIn L).ncard)
    (hright : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤
      (Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹'
        (Compiler.hiddenNetwork c I fun _ => Acc).readIn L)ᶜ.ncard)
    (htail : (∑ v : Fin (m * 2 ^ b + (m * b + (m + m - 1 + u))) → Bool,
      (({y : Fin w → Bool | c.eval I (Fin.append v y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ (m * 2 ^ b + (m * b + (m + m - 1 + u))))
    (hgap : (2 : ℝ) ^ ((((Compiler.graph c).edgeCut L).ncard + 1) * d + d + 3) ≤
      q ^ 2 * 2 ^ (2 ^ b * r)) :
    |correlation (shiftedHankelTarget m b u)
      {v | ∃ y : Fin w → Bool, c.eval I (Fin.append v y) 0 ∈ Acc}| ≤
        2 * δ + q + 2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ t)⁻¹) := by
  let k := m * b + (m + m - 1 + u)
  let D := Fin.castAdd k ⁻¹' (Compiler.hiddenNetwork c I fun _ => Acc).readIn L
  obtain ⟨B, hb, hρ⟩ := exists_shiftedHankel_rank_exception (u := u) D hγ r t hleft hright
  refine (abs_correlation_seededQuadForms_le_of_witnessTail c I Acc L
    (shiftedHankelMatrix m b u) (shiftedHankelTarget m b u)
    mem_shiftedHankelTarget_append_iff B hd hq htail ?_).trans ?_
  · intro z hz
    exact hgap.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hρ z hz)) (sq_nonneg q))
  · exact add_le_add le_rfl hb

end Cslib.Circuits.Frontier
