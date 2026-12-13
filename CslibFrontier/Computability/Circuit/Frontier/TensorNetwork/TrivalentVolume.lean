/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Substitution
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Minimum volume of a trivalent realization

Minimize over every finite internal graph realizing a specified exterior table. A minimum
for a product table may connect its factors internally. Any trivalent realization witnesses
attainment, including a disjoint union of implementations for the individual factors.

`exists_batch_of_isUnit` interpolates arbitrary batch sizes for tables with a unit entry.
-/

namespace Cslib.Circuits.Frontier.OpenBitNetwork

variable {R : Type*} [CommSemiring R]

variable {J : Type} [Fintype J] (table : (J → Bool) → R)

private def realizationVolumes : Set ℕ :=
  {s : ℕ | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
    (N : OpenBitNetwork R J V E), N.Trivalent ∧
      (∀ x, N.contraction x = table x) ∧ N.volume = s}

/-- The minimum volume among exact trivalent realizations of an exterior table with finite
vertex and edge sets in `Type`. As usual for natural infima, an empty set has infimum zero. -/
public noncomputable def minTrivalentVolume : ℕ := sInf (realizationVolumes table)

variable {V' E' : Type} [Fintype V'] [Fintype E'] [DecidableEq E']
  (N' : OpenBitNetwork R J V' E') (hN : N'.Trivalent) (htable : ∀ x, N'.contraction x = table x)

include hN htable in
/-- Every exact trivalent realization is an upper bound for the minimum. -/
public theorem minTrivalentVolume_le : minTrivalentVolume table ≤ N'.volume :=
  Nat.sInf_le ⟨V', E', inferInstance, inferInstance, inferInstance, N', hN, htable, rfl⟩

include hN htable in
/-- If there is a trivalent realization, one with minimum volume attains the same table. -/
public theorem exists_volume_eq_minTrivalentVolume :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (M : OpenBitNetwork R J V E), M.Trivalent ∧ (∀ x, M.contraction x = table x) ∧
        M.volume = minTrivalentVolume table :=
  Nat.sInf_mem (s := realizationVolumes table)
    ⟨N'.volume, V', E', inferInstance, inferInstance, inferInstance, N', hN, htable, rfl⟩

/-- Disjoint realizations give a tensor power of at most the sum of their volumes. -/
public theorem exists_tensorPower {R : Type*} {J V E : Type} [CommSemiring R] [Finite J] [Fintype V]
    [Fintype E] [DecidableEq E] (N : OpenBitNetwork R J V E) (hN : N.Trivalent) (j : ℕ) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : DecidableEq E')
      (M : OpenBitNetwork R (Fin j × J) V' E'), M.Trivalent ∧ M.volume ≤ j * N.volume ∧
        ∀ x, M.contraction x = ∏ i : Fin j, N.contraction (fun k => x (i, k)) := by
  classical
  let B := fun _ : Fin j => N
  let D := disjointUnion B
  let e := (Equiv.sigmaEquivProd (Fin j) J).symm
  obtain ⟨M, hM, hv, hc⟩ := D.exists_reindex (trivalent_disjointUnion B fun _ => hN) e
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, M, hM, ?_, fun x => ?_⟩
  · simp [hv, D, B, volume_disjointUnion]
  · rw [hc, contraction_disjointUnion]
    rfl

private def scaleVertex {R I V E : Type*} [CommSemiring R] [Finite I] [Finite V] [Finite E]
    [DecidableEq V] (N : OpenBitNetwork R I V E) (v₀ : V) (c : R) : OpenBitNetwork R I V E where
  src := N.src
  tgt := N.tgt
  site := N.site
  tensor v α x := if v = v₀ then c * N.tensor v α x else N.tensor v α x
  tensor_congr v α β h := by
    funext x
    split_ifs <;> simp only [N.tensor_congr v α β h]
  exterior_congr v α x y h := by
    split_ifs <;> simp only [N.exterior_congr v α x y h]

private theorem contraction_scaleVertex {R I V E : Type*} [CommSemiring R] [Finite I]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (N : OpenBitNetwork R I V E)
    (v₀ : V) (c : R) (x : I → Bool) :
    (N.scaleVertex v₀ c).contraction x = c * N.contraction x := by
  simp only [TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀)]
  simp only [scaleVertex, ite_true, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun v hv => ite_eq_right fun h => (Finset.ne_of_mem_erase hv h).elim

section BatchInterpolation

universe u v

/-- Keep the rows selected by an embedding and pin every other row to the same assignment.
This keeps the internal graph. Each discarded row contributes one copy of its table value
to the contraction and removes exactly one row of exterior ports from the volume. -/
public theorem exists_pin_batch {R L A B V E : Type*}
    [CommSemiring R] [Finite L] [Fintype A] [Fintype B] [Fintype V] [Fintype E] [DecidableEq E]
    (N : OpenBitNetwork R (B × L) V E) (hN : N.Trivalent) (rows : A ↪ B)
    (table : (L → Bool) → R) (a : L → Bool)
    (hc : ∀ x, N.contraction x = ∏ i : B, table (fun l => x (i, l))) :
    ∃ M : OpenBitNetwork R (A × L) V E, M.toMultigraph = N.toMultigraph ∧ M.Trivalent ∧
      M.volume + (Fintype.card B - Fintype.card A) * Nat.card L = N.volume ∧
      ∀ x, M.contraction x = table a ^ (Fintype.card B - Fintype.card A) *
        ∏ i : A, table (fun l => x (i, l)) := by
  classical
  let e := rows.prodMap (Function.Embedding.refl L)
  obtain ⟨M, hgraph, _, hM, _, hcon⟩ := N.exists_pin hN e (fun p => a p.2)
  refine ⟨M, hgraph, hM, ?_, fun x => ?_⟩
  · have hcard := Fintype.card_le_of_injective rows rows.injective
    rw [volume, volume, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := A),
      Nat.card_eq_fintype_card (α := B), Nat.sub_mul, Nat.add_assoc,
      Nat.add_sub_of_le (Nat.mul_le_mul_right _ hcard)]
  · rw [hcon, hc, ← Finset.prod_mul_prod_compl (Finset.univ.image rows), mul_comm]
    congr 1
    · have hcard : (Finset.univ.image rows)ᶜ.card = Fintype.card B - Fintype.card A := by
        rw [Finset.card_compl, Finset.card_image_of_injective _ rows.injective, Finset.card_univ]
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun b hb => congrArg table (funext fun l => ?_)
      apply Function.extend_apply'
      rintro ⟨⟨i, l'⟩, hi⟩
      exact Finset.mem_compl.mp hb (Finset.mem_image.mpr
        ⟨i, Finset.mem_univ _, congrArg Prod.fst hi⟩)
    · rw [Finset.prod_image (fun _ _ _ _ h => rows.injective h)]
      exact Finset.prod_congr rfl fun i _ =>
        congrArg table (funext fun l => e.injective.extend_apply x _ (i, l))

/-- Original batch interpolation. Repeat a joint realization, pin unused slots to an input
with unit weight, and rescale one vertex to cancel the pinned factor. Repetition includes the
entire final partial batch in the budget. -/
public theorem exists_batch_of_isUnit {R L : Type*} {V : Type u} {E : Type v}
    [CommSemiring R] [Finite L] [Fintype V] [Nonempty V] [Fintype E] [DecidableEq E] {j : ℕ}
    (N : OpenBitNetwork R (Fin j × L) V E) (hN : N.Trivalent) (hj : 0 < j) (k : ℕ)
    (table : (L → Bool) → R) (a : L → Bool) (ha : IsUnit (table a))
    (hc : ∀ x, N.contraction x = ∏ i : Fin j, table (fun l => x (i, l))) :
    ∃ (W : Type u) (F : Type v) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq F)
      (M : OpenBitNetwork R (Fin k × L) W F), M.Trivalent ∧
      M.volume ≤ (k ⌈/⌉ j) * N.volume ∧
      ∀ x, M.contraction x = ∏ i : Fin k, table (fun l => x (i, l)) := by
  classical
  obtain ⟨u, hu⟩ := ha
  let d := k ⌈/⌉ j
  have fit : k ≤ d * j := Nat.le_ceilDiv_mul hj
  let slot : Fin k ↪ Fin d × Fin j :=
    (Fin.castLEEmb fit).trans finProdFinEquiv.symm.toEmbedding
  let D := disjointUnion (fun _ : Fin d => N)
  let e := (Equiv.prodAssoc (Fin d) (Fin j) L).trans (Equiv.sigmaEquivProd _ _).symm
  obtain ⟨D', hD', hvD', hd'⟩ := D.exists_reindex (trivalent_disjointUnion _ fun _ => hN) e
  have htable (x : (Fin d × Fin j) × L → Bool) :
      D'.contraction x = ∏ i : Fin d × Fin j, table (fun l => x (i, l)) := by
    rw [hd', contraction_disjointUnion]
    simp_rw [hc]
    rw [Fintype.prod_prod_type]
    rfl
  obtain ⟨M₀, _, hM₀, hvol₀, hcon₀⟩ := D'.exists_pin_batch hD' slot table a htable
  have hvol : M₀.volume ≤ d * N.volume := by
    rw [hvD'] at hvol₀
    exact (Nat.le.intro hvol₀).trans (by simp [D, volume_disjointUnion])
  have hcon (x) : M₀.contraction x =
      (u : R) ^ (d * j - k) * ∏ i : Fin k, table (fun l => x (i, l)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin, hu] using hcon₀ x
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨_, _, inferInstance, inferInstance, inferInstance, M₀, hM₀, hvol, fun x => ?_⟩
    simpa [d] using hcon x
  · have hd : 0 < d := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at fit; lia
    let w₀ : Σ _ : Fin d, V := ⟨⟨0, hd⟩, Classical.arbitrary V⟩
    refine ⟨_, _, inferInstance, inferInstance, inferInstance,
      M₀.scaleVertex w₀ ((↑u⁻¹ : R) ^ (d * j - k)), hM₀, hvol, fun x => ?_⟩
    rw [contraction_scaleVertex, hcon, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

end BatchInterpolation

end Cslib.Circuits.Frontier.OpenBitNetwork
