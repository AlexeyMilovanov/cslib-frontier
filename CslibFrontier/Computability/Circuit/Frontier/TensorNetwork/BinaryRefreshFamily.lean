/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPortGraphs
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshStep
import CslibFrontier.Foundations.Combinatorics.Expander.Reindex

/-!
# Uniform binary degree-refresh family

The field's ports hypothesis supplies a fixed restored degree and a uniform upper
bound on the conversion rate. These are chosen before the port order. For every power-of-two order
at least eight there is a connected, loop-free indexed graph and an exact refresh
step on that graph.

## Main results

* `HasPorts.exists_binary_refresh_family` chooses the common degree and rate bound,
  then a graph and a uniform table family for each order.
-/

public section

namespace Cslib.RotationMap

open scoped BigOperators

variable {V W D K : Type} [Fintype V] [Fintype W] [Fintype D] [Field K]

/-- A change of vertex numbering preserves the squared wire-price inequality. -/
private theorem HasWirePoincareBound.reindex {G : RotationMap V D} {γ : ℝ}
    (h : G.HasWirePoincareBound K γ) (e : V ≃ W) : (G.reindex e).HasWirePoincareBound K γ := by
  intro I _ _ F f
  let d (a b : W) := F.wireExponent (f a) (f b) ^ 2
  have move (t : W → ℝ) : (𝔼 a : V, t (e a)) = 𝔼 b : W, t b :=
    Fintype.expect_equiv e _ _ fun _ => rfl
  have l : (𝔼 a : V, 𝔼 b : V, d (e a) (e b)) = 𝔼 a : W, 𝔼 b : W, d a b := by
    simp_rw [move]
    exact move (fun x => 𝔼 b : W, d x b)
  have r : (𝔼 a : V × D, d (e a.1) (e (G.rot a).1)) =
      𝔼 a : W × D, d a.1 (((G.reindex e).rot a).1) := by
    refine Fintype.expect_equiv (e.prodCongr (Equiv.refl D)) _ _ fun a => ?_
    obtain ⟨v, i⟩ := a
    simp [reindexRot]
  have hi := h I F (f ∘ e)
  change (𝔼 a : V, 𝔼 b : V, d (e a) (e b)) ≤ γ * 𝔼 a : V × D, d (e a.1) (e (G.rot a).1) at hi
  rwa [l, r] at hi

omit [Fintype V] [Fintype W] [Fintype D] in
/-- Renumbering ports preserves connectedness of the underlying graph. -/
private theorem connected_reindex {G : RotationMap V D}
    (hc : G.toSimpleGraph.Connected) (e : V ≃ W) :
    (G.reindex e).toSimpleGraph.Connected := by
  let f : G.toSimpleGraph →g (G.reindex e).toSimpleGraph :=
    ⟨e, fun {x y} ⟨hne, i, hi⟩ => ⟨fun h => hne (e.injective h), i, by simp [hi]⟩⟩
  exact hc.map f e.surjective

end Cslib.RotationMap

namespace Cslib.PartyTensor

open RotationMap Circuits.Frontier.PortRefresh.BundlePlan

/-- Under the ports hypothesis one restored degree and one rate bound work
at every power-of-two order at least eight. At each order one fixed table family
serves every block plan. -/
theorem HasPorts.exists_binary_refresh_family {𝕜 : Type} [Field 𝕜] (𝒯 : TableFields 𝕜)
    (h : HasPorts 𝕜) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (i₀ : D) (d k : ℕ) (γ H : ℝ),
      Fintype.card D = 2 ^ d ∧ 4 ≤ 2 ^ k ∧ 1 + Fintype.card D ≤ 2 ^ k ∧
      0 < γ ∧ H = 2 * γ * (2 ^ k : ℕ) / Fintype.card D + 1 ∧ ∀ r : ℕ,
        ∃ G : RotationMap (Fin (2 ^ (r + 3))) D, G.toSimpleGraph.Connected ∧
          (∀ j i, G.neighbor j i ≠ j) ∧ HasBinaryRefreshStep 𝒯 G i₀ γ H (2 ^ k) := by
  classical
  obtain ⟨D, _, nonempty, d, γ, hcard, hγ, graphs⟩ := h.exists_binary_graphs
  let k := d + 2
  let H := 2 * γ * (2 ^ k : ℕ) / Fintype.card D + 1
  let i₀ := nonempty.some
  have hpos := Nat.one_le_two_pow (n := d)
  refine ⟨D, inferInstance, inferInstance, i₀, d, k, γ, H, hcard, ?_, ?_, hγ, rfl, fun r => ?_⟩
  · dsimp [k]
    rw [pow_add]
    omega
  · rw [hcard, show k = d + 2 from rfl, pow_add]
    omega
  obtain ⟨G, hconn, hloop, hwire⟩ := graphs r
  let e : (Fin (2 ^ (r + 2)) × Bool) ≃ Fin (2 ^ (r + 3)) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_succ 2 (r + 2)])
  have connected := connected_reindex hconn e
  refine ⟨G.reindex e, connected, ?_, ?_⟩
  · intro j i he
    exact hloop (e.symm j) i (e.injective (by simpa using he))
  · apply exists_binary_step 𝒯 connected i₀ hγ.le (hwire.reindex e)
    · positivity
    · dsimp [H]
      linarith

end Cslib.PartyTensor
