/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.RoutingNetwork
import CslibFrontier.Computability.Circuit.Frontier.Compiler.GraphBudget
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Substitution

/-!
# Wider tagged payloads from narrow tests

Every slice checks the same address bits and a disjoint block of payload bits. A nonempty
family of slice tests checks the complete routing. Their networks are joined to a single
wiring circuit that shares each address bit among all copies, leaving one exterior port for
it. This is the payload-slicing step of the many-lists reduction in
[the Lean companion](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/Tagged/SortOne.lean#L46-L60)
to [OpenAI2026MatrixExponentNineFourths].
-/

namespace Cslib.Circuits.Boolean.ElementDistinctness

open Frontier Frontier.OpenBitNetwork Finset

private def sliceBit {h k r : ℕ} (a : Fin r) : RoutingBit h k → RoutingBit h (r * k)
  | .tag i b => .tag i b
  | .input i b => .input i (finProdFinEquiv (a, b))
  | .output i b => .output i (finProdFinEquiv (a, b))

private theorem taggedPermutation_slices {h k r : ℕ} (hr : 0 < r)
    (z : RoutingBit h (r * k) → Bool) :
    (∀ a : Fin r, TaggedPermutation (z ∘ sliceBit a)) ↔ TaggedPermutation z := by
  let dest (i : Fin (2 ^ h)) := BitString.equivFin h fun b => z (.tag i b)
  change (∀ a : Fin r, Function.Bijective dest ∧ ∀ i b,
    z (.input i (finProdFinEquiv (a, b))) = z (.output (dest i) (finProdFinEquiv (a, b)))) ↔
      (Function.Bijective dest ∧ ∀ i b, z (.input i b) = z (.output (dest i) b))
  constructor
  · intro hs
    refine ⟨(hs ⟨0, hr⟩).1, fun i b => ?_⟩
    obtain ⟨⟨a, p⟩, rfl⟩ := finProdFinEquiv.surjective b
    exact (hs a).2 i p
  · exact fun hz a => ⟨hz.1, fun i b => hz.2 i (finProdFinEquiv (a, b))⟩

private def slicePort {h k r t : ℕ} :
    (Σ _ : Fin r, Fin t × RoutingBit h k) → Fin t × RoutingBit h (r * k)
  | ⟨a, i, q⟩ => (i, sliceBit a q)

private theorem slicePort_surjective {h k r t : ℕ} (hr : 0 < r) :
    Function.Surjective (slicePort (h := h) (k := k) (r := r) (t := t)) := by
  rintro ⟨i, ⟨row, b⟩ | ⟨row, b⟩ | ⟨row, b⟩⟩
  · exact ⟨⟨⟨0, hr⟩, i, .tag _ _⟩, rfl⟩
  · obtain ⟨⟨a, p⟩, rfl⟩ := finProdFinEquiv.surjective b
    exact ⟨⟨a, i, .input row p⟩, rfl⟩
  · obtain ⟨⟨a, p⟩, rfl⟩ := finProdFinEquiv.surjective b
    exact ⟨⟨a, i, .output row p⟩, rfl⟩

open scoped Classical in
/-- Widen the payloads of a joint tagged test using `r` copies of its original network
and linear wiring overhead. The same addresses are checked by all copies and the batch
may share arbitrary internal work. -/
public theorem exists_slicedTaggedPermutationNetwork {R V E : Type} [CommSemiring R]
    [Fintype V] [Fintype E] [DecidableEq E] {h k l t r : ℕ}
    (hr : 0 < r) (hl : l ≤ r * k)
    (N : OpenBitNetwork R (Fin t × RoutingBit h k) V E) (hn : N.Trivalent)
    (hc : ∀ z, N.contraction z = ∏ i : Fin t,
      if TaggedPermutation (fun q => z (i, q)) then 1 else 0) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq F)
      (M : OpenBitNetwork R (Fin t × RoutingBit h l) W F), M.Trivalent ∧
      M.volume ≤ r * N.volume + 18 * r * Nat.card (Fin t × RoutingBit h k) ∧
      ∀ z, M.contraction z = ∏ i : Fin t,
        if TaggedPermutation (fun q => z (i, q)) then 1 else 0 := by
  classical
  let D := disjointUnion (fun _ : Fin r => N)
  have ht := trivalent_disjointUnion _ (fun _ : Fin r => hn)
  have hwire := Compiler.HasGraphNetwork.wiring (R := R)
    (slicePort (h := h) (k := k) (r := r) (t := t))
  obtain ⟨W, F, _, _, _, P, hp, hv, he⟩ := hwire.exists_pullback D ht
  have hval (x : Fin t × RoutingBit h (r * k) → Bool) :
      P.contraction x = ∏ i : Fin t, if TaggedPermutation (fun q => x (i, q)) then 1 else 0 := by
    rw [he, contraction_disjointUnion]
    simp_rw [hc]
    rw [← Fintype.prod_prod_type']
    simp only [Fintype.prod_boole]
    have hiff : (∀ p : Fin r × Fin t, TaggedPermutation (fun q => (x ∘ slicePort) ⟨p.1, p.2, q⟩)) ↔
        ∀ i : Fin t, TaggedPermutation (fun q => x (i, q)) := by
      rw [Prod.forall, forall_comm]
      exact forall_congr' (fun i => taggedPermutation_slices hr (fun q => x (i, q)))
    by_cases h : ∀ i : Fin t, TaggedPermutation (fun q => x (i, q))
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  obtain ⟨M, _, hm, hmv, hmc⟩ := exists_restrictTaggedPayload (Fin.castLEEmb hl) P hp hval
  refine ⟨W, F, inferInstance, inferInstance, inferInstance, M, hm, hmv.trans ?_, hmc⟩
  have hcard := Nat.card_le_card_of_surjective _
    (slicePort_surjective (h := h) (k := k) (t := t) hr)
  have hslots : Nat.card (Σ _ : Fin r, Fin t × RoutingBit h k) =
      r * Nat.card (Fin t × RoutingBit h k) := by
    simp
  have hvol : D.volume = r * N.volume := by simp [D, volume_disjointUnion]
  calc
    P.volume ≤ 3 * (2 * Nat.card (Fin t × RoutingBit h (r * k)) +
        4 * (r * Nat.card (Fin t × RoutingBit h k))) + r * N.volume := by
      exact (Nat.le_add_right _ _).trans (by simpa only [hslots, hvol] using hv)
    _ ≤ 3 * (2 * (r * Nat.card (Fin t × RoutingBit h k)) +
        4 * (r * Nat.card (Fin t × RoutingBit h k))) + r * N.volume := by
      rw [hslots] at hcard
      gcongr
    _ = _ := by ring

end Cslib.Circuits.Boolean.ElementDistinctness
