/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.Rectangle
public import CslibFrontier.Computability.Circuit.Frontier.Nondeterministic
import CslibFrontier.Computability.Circuit.Frontier.Correlation.BinomialTail
import CslibFrontier.Computability.Circuit.Frontier.Correlation.BoundedWitnesses
import CslibFrontier.Computability.Circuit.Frontier.Correlation.SeededCut

/-!
# Binomial witness tails after fixing visible seed bits

A circuit cut and its crossing states are chosen before the last visible inputs are fixed.
On every fixed suffix, feasible crossing states still define rectangles on the remaining data
coordinates. This lets the average witness-tail estimate be applied slice by slice without
specializing or rebuilding the circuit.

## Main results

* `abs_correlation_seededQuadForms_le_of_witnessTail` averages the accepting-witness tail over
  visible seeds while keeping both the circuit cut and genuinely hidden inputs fixed.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix

variable {V E : Type*} [Finite E]

private def Network.fixSuffix {n k : ℕ} (N : Network Bool (Fin (n + k)) V E)
    (z : Fin k → Bool) : Network Bool (Fin n) V E where
  toMultigraph := N.toMultigraph
  site i := N.site (Fin.castAdd k i)
  Constraint v x α := N.Constraint v (Fin.append x z) α
  constraint_congr v x x' α α' hx hα :=
    N.constraint_congr v _ _ α α' (fun i hi => by
      induction i using Fin.addCases with
      | left j => simpa only [Fin.append_left] using hx j hi
      | right j => simp only [Fin.append_right]) hα

/-- Charge the degree-`d` binomial tail on one visible-seed slice of a fixed network cut.
The cut, crossing-state type and data partition are independent of the fixed suffix. -/
private theorem Network.abs_correlation_fixedSuffix_le_of_binomialTail {n k : ℕ}
    (N : Network Bool (Fin (n + k)) V E) (L : Set V) (z : Fin k → Bool)
    (Q : Matrix (Fin n) (Fin n) (ZMod 2)) {d : ℕ} (hd : 0 < d) {δ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x : Fin n → Bool,
      (((N.feasibleCutStates L (Fin.append x z)).ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ n)
    (hgap : (2 : ℝ) ^ (((N.edgeCut L).ncard + 1) * d + d + 3) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank (Fin.castAdd k ⁻¹' N.readIn L)) :
    |correlation {x | BitString.quadForm Q x}
      {x | Fin.append x z ∈ N.accepted}| ≤ 2 * δ + r := by
  have hstates (x : Fin n → Bool) :
      (N.fixSuffix z).feasibleCutStates L x = N.feasibleCutStates L (Fin.append x z) := rfl
  have hread : (N.fixSuffix z).readIn L = Fin.castAdd k ⁻¹' N.readIn L := rfl
  have hcut : (N.fixSuffix z).edgeCut L = N.edgeCut L := rfl
  have haccepted : (N.fixSuffix z).accepted = {x | Fin.append x z ∈ N.accepted} := rfl
  rw [← haccepted]
  apply (N.fixSuffix z).abs_correlation_le_of_binomialTail L Q hd hr
  · simp_rw [hstates]
    rw [Fintype.card_fin]
    exact ht
  · rw [hcut, hread]
    exact hgap

/-- Charge the accepting-witness tail on one fixed visible-seed slice of a circuit. The cut is
chosen in the network that hides only the final `t` witness inputs, so neither the cut nor its
crossing-state space depends on the seed `z`. -/
private theorem abs_correlation_quadForm_fixedSuffix_le_of_witnessTail {σ : Signature}
    {n k t d : ℕ} (c : Circuit σ ((n + k) + t) 1) (I : Interpretation σ Bool)
    (Acc : Set Bool) (L : Set (Compiler.Vertex c)) (z : Fin k → Bool)
    (Q : Matrix (Fin n) (Fin n) (ZMod 2)) (hd : 0 < d) {δ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x : Fin n → Bool,
      (({y : Fin t → Bool |
        c.eval I (Fin.append (Fin.append x z) y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ n)
    (hgap : (2 : ℝ) ^
        ((((Compiler.graph c).edgeCut L).ncard + 1) * d + d + 3) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank
        (Fin.castAdd k ⁻¹' (Compiler.hiddenNetwork c I fun _ => Acc).readIn L)) :
    |correlation {x | BitString.quadForm Q x}
      {x | ∃ y : Fin t → Bool,
        c.eval I (Fin.append (Fin.append x z) y) 0 ∈ Acc}| ≤ 2 * δ + r := by
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  have hacc : {x : Fin n → Bool | Fin.append x z ∈ N.accepted} =
      {x | ∃ y : Fin t → Bool,
        c.eval I (Fin.append (Fin.append x z) y) 0 ∈ Acc} := by
    ext x
    simp only [N, Compiler.accepted_hiddenNetwork, Fin.forall_fin_one, Set.mem_ofPred_eq]
  rw [← hacc]
  refine N.abs_correlation_fixedSuffix_le_of_binomialTail L z Q hd hr ?_ hgap
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) ht
  exact_mod_cast Nat.choose_le_choose d (Nat.sub_le_sub_right
    (ncard_feasibleCutStates_le_witnesses c I Acc L (Fin.append x z)) 1)

/-- Average a raw accepting-witness tail over all visible seeds. The circuit cut and its data
partition are fixed before the seed; only the quadratic form and its rank may depend on the seed.
Seeds in `B` are charged by their density. -/
theorem abs_correlation_seededQuadForms_le_of_witnessTail {σ : Signature}
    {n k t d : ℕ} (c : Circuit σ ((n + k) + t) 1) (I : Interpretation σ Bool)
    (Acc : Set Bool) (L : Set (Compiler.Vertex c))
    (Q : (Fin k → Bool) → Matrix (Fin n) (Fin n) (ZMod 2))
    (S : Set (Fin (n + k) → Bool))
    (hS : ∀ x z, Fin.append x z ∈ S ↔ BitString.quadForm (Q z) x)
    (B : Set (Fin k → Bool)) (hd : 0 < d) {δ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ u : Fin (n + k) → Bool,
      (({y : Fin t → Bool | c.eval I (Fin.append u y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ (n + k))
    (hgap : ∀ z ∉ B, (2 : ℝ) ^
        ((((Compiler.graph c).edgeCut L).ncard + 1) * d + d + 3) ≤
      r ^ 2 * 2 ^ (Q z + (Q z)ᵀ).cutRank
        (Fin.castAdd k ⁻¹' (Compiler.hiddenNetwork c I fun _ => Acc).readIn L)) :
    |correlation S
      {u | ∃ y : Fin t → Bool, c.eval I (Fin.append u y) 0 ∈ Acc}| ≤
        2 * δ + r + B.ncard / (2 : ℝ) ^ k := by
  classical
  let a := fun z : Fin k → Bool => ∑ x : Fin n → Bool,
    (({y : Fin t → Bool |
      c.eval I (Fin.append (Fin.append x z) y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)
  let δz := fun z => a z / (2 : ℝ) ^ n
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  have ha (z) : 0 ≤ a z := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have htail : (∑ z, a z) = ∑ u : Fin (n + k) → Bool,
      (({y : Fin t → Bool | c.eval I (Fin.append u y) 0 ∈ Acc}.ncard - 1).choose d : ℝ) := by
    rw [← Equiv.sum_comp ((Equiv.prodComm _ _).trans (Fin.appendEquiv (α := Bool) n k)),
      Fintype.sum_prod_type]
    rfl
  apply abs_correlation_le_of_append_of_average S _ B (fun z => 2 * δz z)
  · intro z
    exact mul_nonneg (by norm_num) (div_nonneg (ha z) hpow.le)
  · exact hr
  · have heq : (∑ z, 2 * δz z) = 2 * (∑ z, a z) / 2 ^ n := by
      dsimp only [δz]
      rw [← Finset.mul_sum, ← Finset.sum_div]
      ring
    rw [heq, div_le_iff₀ hpow, htail]
    have ht' := ht
    rw [pow_add] at ht'
    have hk0 : (0 : ℝ) ≤ 2 ^ k := by positivity
    have hn0 : (0 : ℝ) ≤ 2 ^ n := by positivity
    nlinarith only [ht', hk0, hn0]
  · intro z hz
    have hs : {x | Fin.append x z ∈ S} = {x | BitString.quadForm (Q z) x} :=
      Set.ext fun x => hS x z
    rw [hs]
    have htz : a z ≤ δz z * 2 ^ n := by
      change a z ≤ (a z / 2 ^ n) * 2 ^ n
      rw [div_mul_cancel₀ _ hpow.ne']
    exact abs_correlation_quadForm_fixedSuffix_le_of_witnessTail c I Acc L z (Q z) hd hr htz
      (hgap z hz)

end Cslib.Circuits.Frontier
