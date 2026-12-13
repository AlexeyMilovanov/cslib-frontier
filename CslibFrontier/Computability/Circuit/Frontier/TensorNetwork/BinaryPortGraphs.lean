/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SpectralPorts
public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
import CslibFrontier.Foundations.Combinatorics.Expander.LooplessPorts
import CslibFrontier.Foundations.Combinatorics.Expander.PoincareSuperposition

/-!
# Connected binary port graphs over a field

The field-specific ports predicate gives regular graphs of unbounded order. Pass to common
orders using the metric port theorem, add a cycle to guarantee connectivity, pad to a binary
degree, and remove holding arcs by the two-copy construction. The resulting comparison
constant and degree are the same at every order.

This supplies the normalized graphs used in “Restoring the degree” of
[OpenAI2026EuclideanSpectrum].
-/

public section

namespace Cslib.PartyTensor

open RotationMap

private theorem exists_cycle_rotation {n : ℕ} (hn : 3 ≤ n) :
    ∃ G : RotationMap (Fin n) (Fin 2), G.toSimpleGraph.Connected := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3 k]
  obtain ⟨G, _, hG⟩ := exists_isSimple_toSimpleGraph_eq
    (H := SimpleGraph.cycleGraph (k + 3)) (d := 2) (fun _ => SimpleGraph.cycleGraph_degree_three_le)
  exact ⟨G, hG ▸ SimpleGraph.connected_cycleGraph_add_one⟩

/-- Library ports give connected loop-free graphs of arbitrarily large power-of-two order
and one fixed power-of-two degree. The uniform constant bounds wire prices over the original
field, so the graphs can be used in the degree-refresh motif. -/
theorem HasPorts.exists_binary_graphs {K : Type} [Field K] (h : HasPorts K) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (d : ℕ) (γ : ℝ),
      Fintype.card D = 2 ^ d ∧ 0 < γ ∧ ∀ r : ℕ,
        ∃ G : RotationMap (Fin (2 ^ (r + 2)) × Bool) D,
          G.toSimpleGraph.Connected ∧ (∀ v i, G.neighbor v i ≠ v) ∧ G.HasWirePoincareBound K γ := by
  classical
  obtain ⟨E, fE, neE, c, hc, fam⟩ := ((hasPorts_iff_metricPorts.{0} K).mp h).exists_all_orders
  let k := Fintype.card E + 3
  let pad := 2 ^ k - (Fintype.card E + 2)
  have hk : Fintype.card E + 2 < 2 ^ k :=
    (show Fintype.card E + 2 < k by dsimp [k]; omega).trans_le (Nat.lt_two_pow_self.le)
  have hp : 0 < pad := Nat.sub_pos_of_lt hk
  let : NeZero pad := ⟨hp.ne'⟩
  let deg := (Bool × ((E ⊕ Fin 2) ⊕ Fin pad))
  let c₁ := c * (((Fintype.card E : ℝ) + 2) / Fintype.card E)
  let c₂ := c₁ * (((Fintype.card (E ⊕ Fin 2) : ℝ) + pad) / Fintype.card (E ⊕ Fin 2))
  have h₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have h₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  refine ⟨deg, inferInstance, inferInstance, k + 1, 4 * (c₂ + 1), ?_, by positivity, fun r => ?_⟩
  · simp only [deg, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin]
    rw [show Fintype.card E + 2 + pad = 2 ^ k by dsimp [pad]; omega, pow_succ 2 k, Nat.mul_comm]
  let n := 2 ^ (r + 2)
  have hn : 3 ≤ n := by dsimp [n]; rw [pow_add]; have := Nat.one_le_two_pow (n := r); omega
  obtain ⟨G, hG⟩ := fam n (by omega)
  obtain ⟨Z, hZ⟩ := exists_cycle_rotation hn
  let G₁ := G.union Z
  let G₂ := G₁.union (loops (Fin n) (Fin pad))
  refine ⟨G₂.looplessDouble, connected_looplessDouble _ (hZ.mono ?_),
    neighbor_looplessDouble_ne _, (hasWirePoincareBound_iff.{0} G₂.looplessDouble K).mpr ?_⟩
  · rintro v w ⟨hne, i, hi⟩
    exact ⟨hne, Sum.inl (Sum.inr i), hi⟩
  · intro X
    have ha : G₁.HasPoincareBound X.Carrier c₁ := by
      simpa [G₁, c₁] using (G.hasPoincareBound_union Z hc).1 (hG X)
    have hb : G₂.HasPoincareBound X.Carrier c₂ := by
      simpa [G₂, c₂] using
        (G₁.hasPoincareBound_union (loops (Fin n) (Fin pad)) h₁).1 ha
    exact hasPoincareBound_looplessDouble _ h₂ hb

end Cslib.PartyTensor
