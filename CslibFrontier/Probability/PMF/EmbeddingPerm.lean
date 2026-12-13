/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.UniformSubset
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Uniform permutations acting on finite embeddings

Laws connecting uniform permutations and uniform finite embeddings `T ↪ α`:

* Precomposing a uniformly chosen embedding `T ↪ α` with an independent uniform permutation
  `σ : Equiv.Perm T` of its domain leaves the distribution of a two-stage experiment unchanged
  (`uniformOfFintype_embedding_bind_perm_trans`).
* Postcomposing any fixed embedding `e₀ : T ↪ α` with a uniform permutation `π : Equiv.Perm α` of
  its codomain yields `PMF.uniformOfFintype (T ↪ α)` (`uniformOfFintype_perm_map_trans`).
* Taking the image `Finset.univ.map e` of a uniform embedding `e : Fin Q ↪ α` is uniformly
  distributed over `(Finset.univ : Finset α).powersetCard Q`
  (`uniformOfFintype_embedding_map_image`), and its event probabilities equal the uniform
  `Q`-subset ratio (`toOuterMeasure_uniformOfFintype_embedding_map_image`).

## Main results

* `Cslib.Probability.PMF.uniformOfFintype_embedding_bind_perm_trans`: binding a uniform embedding
  `T ↪ α` equals binding after precomposing with an independent uniform permutation of `T`.
* `Cslib.Probability.PMF.uniformOfFintype_perm_map_trans`: postcomposing a fixed embedding
  `e₀ : T ↪ α` with a uniform permutation of `α` yields `PMF.uniformOfFintype (T ↪ α)`.
* `Cslib.Probability.PMF.uniformOfFintype_embedding_map_image`: the `Finset.univ.map` pushforward
  of `PMF.uniformOfFintype (Fin Q ↪ α)` equals
  `PMF.uniformOfFinset ((Finset.univ : Finset α).powersetCard Q) _`.
* `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_embedding_map_image`: the `Finset.univ.map`
  image of a uniform embedding `Fin Q ↪ α` matches the uniform `Q`-subset ratio over
  `Finset.powersetCard Q`.
-/

public section

namespace Cslib.Probability.PMF

open Finset
open scoped BigOperators ENNReal Nat

/-- Binding a uniform embedding `T ↪ α` equals binding after precomposing with an independent
uniform permutation of `T`. -/
theorem uniformOfFintype_embedding_bind_perm_trans {T α β : Type*} [Fintype (T ↪ α)]
    [Nonempty (T ↪ α)] [Fintype (Equiv.Perm T)] (f : (T ↪ α) → PMF β) :
    (PMF.uniformOfFintype (T ↪ α)).bind f =
      (PMF.uniformOfFintype (T ↪ α)).bind fun j =>
        (PMF.uniformOfFintype (Equiv.Perm T)).bind fun σ => f (σ.toEmbedding.trans j) := by
  rw [PMF.bind_comm]
  have key (σ : Equiv.Perm T) :
      (PMF.uniformOfFintype (T ↪ α)).bind (fun j => f (σ.toEmbedding.trans j)) =
        (PMF.uniformOfFintype (T ↪ α)).bind f :=
    uniformOfFintype_bind_equiv (σ.symm.embeddingCongr (Equiv.refl α)) f
  simp_rw [key]
  rw [PMF.bind_const]

/-- Composing any fixed injection `e₀ : T ↪ α` with a uniformly random permutation of `α` yields
the uniform distribution on `T ↪ α`. -/
theorem uniformOfFintype_perm_map_trans {T α : Type*} [Finite T] [Finite α]
    [Fintype (T ↪ α)] [Fintype (Equiv.Perm α)] (e₀ : T ↪ α) :
    have : Nonempty (T ↪ α) := ⟨e₀⟩
    (PMF.uniformOfFintype (Equiv.Perm α)).map (fun π => e₀.trans π.toEmbedding) =
      PMF.uniformOfFintype (T ↪ α) := by
  classical
  cases nonempty_fintype T
  cases nonempty_fintype α
  have : Nonempty (T ↪ α) := ⟨e₀⟩
  ext e
  rw [uniformOfFintype_map_apply, PMF.uniformOfFintype_apply, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have hfib : #{π : Equiv.Perm α | e₀.trans π.toEmbedding = e} =
      (Fintype.card α - Fintype.card T)! := by
    convert Equiv.Perm.card_filter_forall_embedding_eq e₀ e using 1
    congr 1
    ext π
    simp [Function.Embedding.ext_iff]
  have hle : Fintype.card T ≤ Fintype.card α := Fintype.card_le_of_injective e₀ e₀.injective
  have hperm : Fintype.card (Equiv.Perm α) = (Fintype.card α)! := by
    convert Fintype.card_perm (α := α)
  have hemb : Fintype.card (T ↪ α) = (Fintype.card α).descFactorial (Fintype.card T) := by
    convert Fintype.card_embedding_eq (α := T) (β := α)
  have hmul : (Fintype.card α)! =
      (Fintype.card α).descFactorial (Fintype.card T) * (Fintype.card α - Fintype.card T)! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (Fintype.card T)!,
      Nat.choose_mul_factorial_mul_factorial hle]
  have hfac_ne0 : ((Fintype.card α - Fintype.card T)! : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfib, hperm, hemb, hmul, Nat.cast_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hle).ne'))
      (Or.inl (ENNReal.natCast_ne_top _)),
    mul_assoc, ENNReal.inv_mul_cancel hfac_ne0 (ENNReal.natCast_ne_top _), mul_one]

/-- The `Finset.univ.map` image of a uniform injection `e : Fin Q ↪ α` is uniformly distributed
over `(Finset.univ : Finset α).powersetCard Q`. -/
theorem uniformOfFintype_embedding_map_image {α : Type*} [Fintype α]
    {Q : ℕ} (hQ : Q ≤ Fintype.card α) :
    have : Nonempty (Fin Q ↪ α) := Function.Embedding.nonempty_of_card_le (by simpa using hQ)
    (PMF.uniformOfFintype (Fin Q ↪ α)).map (fun e => Finset.univ.map e) =
      PMF.uniformOfFinset ((Finset.univ : Finset α).powersetCard Q)
        (Finset.powersetCard_nonempty.mpr (by simpa using hQ)) := by
  classical
  have : Nonempty (Fin Q ↪ α) := Function.Embedding.nonempty_of_card_le (by simpa using hQ)
  obtain ⟨e₀⟩ := ‹Nonempty (Fin Q ↪ α)›
  let s : Finset α := Finset.univ.map e₀
  have hs : s.card = Q := by simp [s]
  have hlaw : (PMF.uniformOfFintype (Fin Q ↪ α)).map (fun e => Finset.univ.map e) =
      (PMF.uniformOfFintype (Equiv.Perm α)).map (fun π : Equiv.Perm α => s.image (⇑π)) := by
    rw [← uniformOfFintype_perm_map_trans e₀, PMF.map_comp]
    congr 1
    funext π
    ext y
    simp [s]
  dsimp only
  rw [hlaw]
  refine pmf_eq_uniformOfFinset_of_ite_const _
    (c := ((Q ! * (Fintype.card α - Q)! : ℕ) : ℝ≥0∞) / (Fintype.card (Equiv.Perm α) : ℝ≥0∞))
    fun U => ?_
  rw [uniformOfFintype_map_apply, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Equiv.Perm.card_filter_image_eq, hs]
  by_cases hU : U.card = Q <;> simp [Finset.mem_powersetCard, hU, Ne.symm]

/-- The image `Finset.univ.map e` of a uniform injection `e : Fin Q ↪ α` matches the uniform
`Q`-subset ratio over `(Finset.univ : Finset α).powersetCard Q`. -/
theorem toOuterMeasure_uniformOfFintype_embedding_map_image {α : Type*} [Fintype α]
    {Q : ℕ} (hQ : Q ≤ Fintype.card α) (P : Finset α → Prop) [DecidablePred P] :
    have : Nonempty (Fin Q ↪ α) := Function.Embedding.nonempty_of_card_le (by simpa using hQ)
    ((PMF.uniformOfFintype (Fin Q ↪ α)).toOuterMeasure {e | P (Finset.univ.map e)}).toReal =
      ((((Finset.univ : Finset α).powersetCard Q).filter P).card : ℝ) /
        ((Fintype.card α).choose Q : ℝ) := by
  classical
  have : Nonempty (Fin Q ↪ α) := Function.Embedding.nonempty_of_card_le (by simpa using hQ)
  dsimp only
  change ((PMF.uniformOfFintype (Fin Q ↪ α)).toOuterMeasure
    ((fun e : Fin Q ↪ α => Finset.univ.map e) ⁻¹' {U | P U})).toReal = _
  rw [← PMF.toOuterMeasure_map_apply, uniformOfFintype_embedding_map_image hQ,
    toOuterMeasure_uniformOfFinset_toReal]
  simp [Finset.card_powersetCard]

end Cslib.Probability.PMF
