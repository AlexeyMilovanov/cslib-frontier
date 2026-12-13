/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.ShiftedHankel
public import CslibFrontier.Computability.Circuit.Frontier.Nondeterministic
import CslibFrontier.Computability.Circuit.Frontier.Correlation.SeededBinomialTail

/-!
# Average witness tails for the explicit shifted-Hankel target

At one circuit cut chosen before fixing the visible seed, combine the shifted-Hankel rank
estimate with the global accepting-witness-tail bound. The witness length is arbitrary.

## Main results

* `abs_correlation_shiftedHankelTarget_le_of_witnessTail_atCut` gives the finite cut criterion.
-/

public section

namespace Cslib.Circuits.Frontier

open Matrix Set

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
  let B := {z | (shiftedHankelMatrix m b u z + (shiftedHankelMatrix m b u z)ᵀ).cutRank D <
    2 ^ b * r}
  have hb : (B.ncard : ℝ) ≤ (2 : ℝ) ^ k *
      (2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ t)⁻¹)) := by
    exact ncard_bad_shiftedHankel_seeds_le (u := u) D hγ r t hleft hright
  refine (abs_correlation_seededQuadForms_le_of_witnessTail c I Acc L
    (shiftedHankelMatrix m b u) (shiftedHankelTarget m b u)
    mem_shiftedHankelTarget_append_iff B hd hq htail ?_).trans ?_
  · intro z hz
    exact hgap.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_of_not_gt hz)) (sq_nonneg q))
  · have hden : (B.ncard : ℝ) / 2 ^ k ≤
        2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ t)⁻¹) := by
      rw [div_le_iff₀ (by positivity)]
      exact hb.trans_eq (mul_comm _ _)
    change 2 * δ + q + (B.ncard : ℝ) / 2 ^ k ≤ _
    exact add_le_add_right hden (2 * δ + q)

end Cslib.Circuits.Frontier
