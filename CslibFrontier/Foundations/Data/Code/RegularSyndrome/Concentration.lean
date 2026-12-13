/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.RegularSyndrome.Counting
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Concentration of regular syndromes under a uniform binary matrix

Fix a family of regular words and a set of target syndromes. The words can have many linear
relations, so their syndromes need not be independent. Instead count ordered independent
tuples among the words hitting the target. A low-dimensional span contains few regular words,
and a fixed independent tuple has jointly uniform syndromes. Counting the same incidences in
the two orders gives a tail bound. This is an original argument for this application.

## Main results

* `Cslib.Code.card_syndrome_hits_of_linearIndependent` counts matrices whose whole tuple of
  syndromes lies in a prescribed set.
* `Cslib.Code.pow_le_card_linearIndependent_regularWords` counts ordered independent tuples
  in an arbitrary family of regular words.
* `Cslib.Code.card_many_regularSyndrome_hits_le` bounds the number of matrices sending many
  members of a regular family into the target.
-/

public section

namespace Cslib.Code

open Finset Matrix BitString

variable {ι : Type*} {checks d : ℕ}

/-- The syndromes of a fixed linearly independent tuple under a uniform binary matrix
are jointly uniform. Any set `T` of syndrome tuples is hit with probability `#T / (2^checks)^d`. -/
theorem card_syndrome_hits_of_linearIndependent [Fintype ι] [DecidableEq ι]
    (v : Fin d → ι → Bool)
    (hv : LinearIndependent (ZMod 2) (toZModSpace ι ∘ v))
    (T : Finset (Fin d → Fin checks → Bool)) :
    #{H : Matrix (Fin checks) ι Bool | (fun i => syndrome H (v i)) ∈ T} * (2 ^ checks) ^ d =
      #T * Fintype.card (Matrix (Fin checks) ι Bool) := by
  let eval : Matrix (Fin checks) ι Bool →+ (Fin d → Fin checks → Bool) :=
    { toFun := fun H i => H *ᵥ v i
      map_zero' := by funext i; exact zero_mulVec _
      map_add' := fun H K => funext fun i => add_mulVec H K (v i) }
  have hsurj : Function.Surjective eval := by
    intro y
    have rows := LinearIndependent.mulVec_surjective
      (M := Matrix.of (toZModSpace ι ∘ v)) hv
    choose w hw using fun j => rows (fun i => bitEquiv.symm (y i j))
    refine ⟨Matrix.of fun j => (toZModSpace ι).symm (w j), ?_⟩
    funext i j
    apply bitEquiv.symm.injective
    change bitEquiv.symm ((toZModSpace ι).symm (w j) ⬝ᵥ v i) = _
    rw [← toZModSpace_dotProduct, LinearEquiv.apply_symm_apply, dotProduct_comm]
    exact congrFun (hw j) i
  simp only [syndrome_eq]
  change #{H | eval H ∈ T} * _ = _
  rw [← sum_card_fiberwise_eq_card_filter, sum_mul]
  have hcount (y : Fin d → Fin checks → Bool) :
      #{H | eval H = y} * (2 ^ checks) ^ d = Fintype.card (Matrix (Fin checks) ι Bool) := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      AddMonoidHom.card_filter_eq_mul_card_of_surjective eval hsurj y
  exact sum_const_nat (fun y _ => hcount y)

open Classical in
private noncomputable def frames (A : Finset (ι → Bool)) (k : ℕ) :
    Finset (Fin k → ι → Bool) :=
  (Fintype.piFinset fun _ : Fin k => A).filter fun v =>
    LinearIndependent (ZMod 2) (toZModSpace ι ∘ v)

private theorem mem_frames {A : Finset (ι → Bool)} {k : ℕ} {v : Fin k → ι → Bool} :
    v ∈ frames A k ↔ (∀ i, v i ∈ A) ∧ LinearIndependent (ZMod 2) (toZModSpace ι ∘ v) := by
  classical
  simp only [frames, mem_filter, Fintype.mem_piFinset]

variable {chunks chunkSize cap t : ℕ}

/-- A family of at least `cap + t` regular words contains at least `t^d` ordered linearly
independent `d`-tuples if the numerical bound from `ncard_regularWords_mul_pow_le` allows at
most `cap` words in spaces of dimension below `d`. In particular, taking `t = 1` guarantees
an independent tuple without requiring the family to be closed under addition. -/
theorem pow_le_card_linearIndependent_regularWords
    (A : Finset (Fin chunks × Fin chunkSize → Bool))
    (hA : ∀ x ∈ A, IsRegularWord x)
    (hcap : ∀ i < d, (i + chunks) ^ chunks < (cap + 1) * chunks ^ chunks)
    (hsize : cap + t ≤ #A) :
    t ^ d ≤ open scoped Classical in
      #((Fintype.piFinset fun _ : Fin d => A).filter fun v =>
        LinearIndependent (ZMod 2) (toZModSpace _ ∘ v)) := by
  classical
  change t ^ d ≤ #(frames A d)
  induction d with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨Fin.elim0, mem_frames.mpr
      ⟨fun i => Fin.elim0 i, linearIndependent_empty_type⟩⟩
  | succ k ih =>
    let W := fun v : Fin k → Fin chunks × Fin chunkSize → Bool =>
      (submoduleZModIso _).symm (Submodule.span (ZMod 2) (Set.range (toZModSpace _ ∘ v)))
    let choices := fun v => A.filter fun x => x ∉ W v
    have room (v) (hv : v ∈ frames A k) : t ≤ #(choices v) := by
      have hdim : Module.finrank Bool (W v) = k := by
        dsimp only [W]
        rw [← finrank_submoduleZModIso, OrderIso.apply_symm_apply,
          finrank_span_eq_card (mem_frames.mp hv).2, Fintype.card_fin]
      have hcount := ncard_regularWords_mul_pow_le
        (↑(A.filter fun x => x ∈ W v)) (W v) (fun x hx => hA x (mem_filter.mp hx).1)
        (fun _ hx _ hy => (W v).sub_mem (mem_filter.mp hx).2 (mem_filter.mp hy).2)
      rw [Set.ncard_coe_finset, hdim] at hcount
      have hlt := lt_of_mul_lt_mul_right (hcount.trans_lt (hcap k (by omega))) (Nat.zero_le _)
      have hs := card_filter_add_card_filter_not (s := A) (fun x => x ∈ W v)
      dsimp only [choices]
      omega
    rw [pow_succ]
    calc
      _ ≤ #(frames A k) * t := Nat.mul_le_mul_right _ (ih fun i hi => hcap i (by omega))
      _ = ∑ _v ∈ frames A k, t := by simp
      _ ≤ #((frames A k).sigma choices) := by
        rw [card_sigma]
        exact sum_le_sum room
      _ ≤ _ := by
        refine card_le_card_of_injOn (fun p => Fin.cons p.2 p.1) ?_ ?_
        · rintro ⟨v, x⟩ h
          obtain ⟨hv, hx⟩ := mem_sigma.mp h
          obtain ⟨hmem, hli⟩ := mem_frames.mp hv
          obtain ⟨hxA, hxW⟩ := mem_filter.mp hx
          rw [mem_coe, mem_frames, Fin.comp_cons]
          exact ⟨by simpa only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ] using
            And.intro hxA hmem, hli.finCons (fun hh => hxW (mem_submoduleZModIso_symm.mpr hh))⟩
        · rintro ⟨v, x⟩ _ ⟨w, y⟩ _ h
          obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp h
          rfl

/-- Let `A` be any family of regular words. Suppose `cap` bounds the number that can lie
in a span of dimension below `d`, as certified by the numerical condition `hcap`. For positive
`t`, the fraction of binary matrices sending at least `cap + t` of these words into `E` is at
most `(#A * #E / (t * 2^checks))^d`. The inequality is stated without division.

For example, with four chunks and 32 positions per chunk one can take `d = 4` and `cap = 9`.
For the full family, `t = 2^19` and a target of density `1/8` give an upper bound of `1/256`. -/
theorem card_many_regularSyndrome_hits_le
    (A : Finset (Fin chunks × Fin chunkSize → Bool))
    (hA : ∀ x ∈ A, IsRegularWord x) (E : Finset (Fin checks → Bool))
    (hcap : ∀ i < d, (i + chunks) ^ chunks < (cap + 1) * chunks ^ chunks) (t : ℕ) :
    #{H : Matrix (Fin checks) (Fin chunks × Fin chunkSize) Bool |
      cap + t ≤ #{x ∈ A | syndrome H x ∈ E}} * (t * 2 ^ checks) ^ d ≤
      (#A * #E) ^ d * Fintype.card (Matrix (Fin checks) (Fin chunks × Fin chunkSize) Bool) := by
  classical
  let hits := fun H : Matrix (Fin checks) (Fin chunks × Fin chunkSize) Bool =>
    A.filter fun x => syndrome H x ∈ E
  let bad := univ.filter fun H => cap + t ≤ #(hits H)
  let R := fun H : Matrix (Fin checks) (Fin chunks × Fin chunkSize) Bool =>
    fun v : Fin d → Fin chunks × Fin chunkSize → Bool => ∀ i, syndrome H (v i) ∈ E
  have lower (H) (hH : H ∈ bad) : t ^ d ≤ #((frames A d).bipartiteAbove R H) := by
    have hmany : t ^ d ≤ #(frames (hits H) d) :=
      pow_le_card_linearIndependent_regularWords (hits H) (fun x hx => hA x (mem_filter.mp hx).1)
        hcap (mem_filter.mp hH).2
    refine hmany.trans (card_le_card ?_)
    intro v hv
    obtain ⟨hm, hi⟩ := mem_frames.mp hv
    exact (mem_bipartiteAbove R).mpr
      ⟨mem_frames.mpr ⟨fun i => (mem_filter.mp (hm i)).1, hi⟩, fun i => (mem_filter.mp (hm i)).2⟩
  have hframes : #(frames A d) ≤ #A ^ d := by
    unfold frames
    exact (card_filter_le _ _).trans_eq (by simp [Fintype.card_piFinset])
  rw [mul_pow, mul_pow, ← mul_assoc]
  calc
    #bad * t ^ d * (2 ^ checks) ^ d
        ≤ (∑ H ∈ bad, #((frames A d).bipartiteAbove R H)) * (2 ^ checks) ^ d := by
          apply Nat.mul_le_mul_right
          simpa using bad.card_nsmul_le_sum _ _ lower
    _ = ∑ v ∈ frames A d, #(bad.bipartiteBelow R v) * (2 ^ checks) ^ d := by
          rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, sum_mul]
    _ ≤ ∑ _v ∈ frames A d, #E ^ d *
          Fintype.card (Matrix (Fin checks) (Fin chunks × Fin chunkSize) Bool) := by
          apply sum_le_sum
          intro v hv
          have heq := card_syndrome_hits_of_linearIndependent v (mem_frames.mp hv).2
            (Fintype.piFinset fun _ : Fin d => E)
          simp only [Fintype.mem_piFinset, Fintype.card_piFinset, prod_const, card_univ,
            Fintype.card_fin] at heq
          rw [← heq]
          exact Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ (subset_univ bad)))
    _ ≤ _ := by
          rw [sum_const, smul_eq_mul, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hframes)

end Cslib.Code
