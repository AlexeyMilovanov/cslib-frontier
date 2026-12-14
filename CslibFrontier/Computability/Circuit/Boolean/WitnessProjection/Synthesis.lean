/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Foundations.Data.BitString.ZModTwo

/-!
# Boolean circuits for parity tests in witness projection

The parity expansion uses two ways to evaluate polynomials over the two-element field.
One can test a system of affine equations directly by conjoining their indicators.
Alternatively, one can expand a low-degree polynomial once as a sum of monomials, even
when the original expression has many more terms. These nonuniform bounds charge one gate
for a constant and four for an exclusive or in the De Morgan basis.

## Main results

* `synthesis_of_complexity_le` applies a single-output circuit to available wires.
* `complexity_add_le` and `complexity_sum_le` bound the cost of adding field-valued functions.
* `complexity_lowDegree_le` charges `min n d + 6` gates per candidate monomial for a function
  of degree at most d on n inputs.
* `prod_affine_mem_lowDegree` gives the degree bound for a product of affine forms.
* `complexity_affine_le` and `complexity_prod_affine_le` give direct bounds linear in the
  number of inputs for a fixed number of forms.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection

open BitString Finset

variable {n : ℕ}

/-- Apply a function of complexity at most `c` to any family of available wires. -/
theorem synthesis_of_complexity_le {m c : ℕ} {f : BooleanFunction m}
    (h : complexity interpretation (single f) ≤ c) {s : Set (BooleanFunction n)}
    (g : Fin m → BooleanFunction n) (hg : ∀ i, g i ∈ s) :
    Synthesis interpretation s {fun x => f (fun i => g i x)} c := by
  obtain ⟨C, hC, hsize⟩ := complexity_le_iff.mp h
  exact (Synthesis.circuit (I := interpretation) C g hg).mono .rfl
    (Set.singleton_subset_iff.2 ⟨0, funext fun _ => Circuit.computes_single_iff.mp hC _⟩) hsize

/-- Adding two functions over the two-element field costs four extra gates. -/
theorem complexity_add_le (f g : (Fin n → Bool) → ZMod 2) :
    complexity interpretation (single fun x => decide (f x + g x = 1)) ≤
      complexity interpretation (single fun x => decide (f x = 1)) +
      complexity interpretation (single fun x => decide (g x = 1)) + 4 := by
  change complexity interpretation (single fun x => bitEquiv (f x + g x)) ≤ _
  simp_rw [map_add, Bool.add_eq_xor]
  exact complexity_xor_le (fun x => bitEquiv (f x)) (fun x => bitEquiv (g x))

/-- Sum a family of functions over the two-element field, charging one gate for the empty sum
and four per addition. -/
theorem complexity_sum_le {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Bool) → ZMod 2)
    {c : ℕ} (h : ∀ i ∈ s, complexity interpretation (single fun x => decide (f i x = 1)) ≤ c) :
    complexity interpretation (single fun x => decide ((∑ i ∈ s, f i x) = 1)) ≤
      #s * (c + 4) + 1 := by
  change complexity interpretation (single fun x => bitEquiv (∑ i ∈ s, f i x)) ≤ _
  simp_rw [map_sum]
  simpa only [sum_const, Nat.nsmul_eq_mul] using
    (Synthesis.sum (s := inputs n) s (fun i x => bitEquiv (f i x)) (fun _ => c)
      fun i hi => synthesis_of_complexity_le (h i hi) (fun j x => x j)
        (fun j => ⟨j, rfl⟩)).complexity_le

private theorem complexity_prod_le {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Bool) → ZMod 2)
    {c : ℕ} (h : ∀ i ∈ s, complexity interpretation (single fun x => decide (f i x = 1)) ≤ c) :
    complexity interpretation (single fun x => decide ((∏ i ∈ s, f i x) = 1)) ≤
      #s * (c + 1) + 1 := by
  change complexity interpretation (single fun x => bitEquiv (∏ i ∈ s, f i x)) ≤ _
  simp_rw [map_prod]
  simpa only [sum_const, Nat.nsmul_eq_mul, prod_eq_fold, Bool.one_eq_true] using
    (Synthesis.finset_fold (I := interpretation) (s := inputs n) (· * ·) 1
      (fun _ _ => (Synthesis.of_mem (by simp)).and (Synthesis.of_mem (by simp))) s
      (f := fun i x => bitEquiv (f i x)) (cost := fun _ => c) (.const true)
      fun i hi => synthesis_of_complexity_le (h i hi) (fun j x => x j)
        (fun j => ⟨j, rfl⟩)).complexity_le

/-- Fix the coefficients of a multilinear representation and evaluate at most one monomial
per set of at most `d` coordinates. The empty set supplies room for the initial zero gate. -/
theorem complexity_lowDegree_le {f : (Fin n → Bool) → ZMod 2} {d : ℕ}
    (hf : f ∈ lowDegree (ZMod 2) (Fin n) d) :
    complexity interpretation (single fun x => decide (f x = 1)) ≤
      #{S : Finset (Fin n) | #S ≤ d} * (min n d + 6) := by
  rw [lowDegree, ← coe_filter_univ, Submodule.mem_span_image_finset_iff_exists_fun'] at hf
  obtain ⟨c, rfl⟩ := hf
  simp_rw [Finset.sum_apply]
  refine (complexity_sum_le _ (fun S => c S • monomial (ZMod 2) S) (c := min n d + 1)
    ?_).trans ?_
  · intro S hS
    have hm : #S ≤ min n d := le_min (by simpa using card_le_univ S) (mem_filter.mp hS).2
    obtain ⟨b, hb⟩ := bitVal_zmod_two_surjective (c S)
    rw [← hb]
    cases b with
    | false =>
      simp only [bitVal_false, zero_smul, Pi.zero_apply]
      exact (Synthesis.const _).complexity_le.trans (Nat.le_add_left _ _)
    | true =>
      simp only [bitVal_true, one_smul]
      refine (complexity_prod_le S (fun i x => bitVal (ZMod 2) (x i)) (c := 0) ?_).trans
        (by simpa using hm)
      intro i _
      change complexity interpretation (single fun x => bitEquiv (bitVal (ZMod 2) (x i))) ≤ 0
      simp [← bitEquiv_symm_apply]
  · rw [show min n d + 6 = min n d + 1 + 4 + 1 from rfl, Nat.mul_succ]
    exact Nat.add_le_add_left (card_filter_card_le_pos (ι := Fin n) d) _

private theorem affineMap_mem_lowDegree {R ι : Type*} [CommRing R] [Finite ι]
    (a : (ι → R) →ᵃ[R] R) :
    (fun x : ι → Bool => a (fun j => bitVal R (x j))) ∈ lowDegree R ι 1 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have heq : (fun x : ι → Bool => a (fun j => bitVal R (x j))) =
      (∑ i, a.linear (fun j => if i = j then 1 else 0) • fun x : ι → Bool => bitVal R (x i)) +
        fun _ => a 0 := by
    funext x
    rw [a.decomp, Pi.add_apply, LinearMap.pi_apply_eq_sum_univ]
    simp [Finset.sum_apply, mul_comm]
  rw [heq]
  exact Submodule.add_mem _ (sum_mem_lowDegree univ fun i _ =>
    Submodule.smul_mem _ _ (bitVal_mem_lowDegree i)) (const_mem_lowDegree 1 _)

/-- A product of `p` affine forms on the Boolean cube has degree at most `p`. -/
theorem prod_affine_mem_lowDegree {p : ℕ}
    (a : Fin p → ((Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2)) :
    (fun x => ∏ i, a i (fun j => bitVal (ZMod 2) (x j))) ∈ lowDegree (ZMod 2) (Fin n) p := by
  simpa only [card_univ, Fintype.card_fin, mul_one, prod_fn] using
    prod_mem_lowDegree univ (fun i _ => affineMap_mem_lowDegree (a i))

/-- At most `n + 1` coefficients occur in an affine form on `n` bits. -/
theorem complexity_affine_le (a : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2) :
    complexity interpretation (single fun x => decide (a (fun j => bitVal (ZMod 2) (x j)) = 1)) ≤
      (n + 1) * 7 := by
  refine (complexity_lowDegree_le (affineMap_mem_lowDegree a)).trans (Nat.mul_le_mul ?_ ?_)
  · simpa using card_filter_card_le_le_pow (ι := Fin n) 1
  · omega

/-- Conjoin the values of the `p` affine forms directly, without expanding their product. -/
theorem complexity_prod_affine_le {p : ℕ}
    (a : Fin p → ((Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2)) :
    complexity interpretation
      (single fun x => decide ((∏ i, a i (fun j => bitVal (ZMod 2) (x j))) = 1)) ≤
        p * ((n + 1) * 7 + 1) + 1 := by
  simpa only [card_univ, Fintype.card_fin] using
    complexity_prod_le univ (fun i x => a i (fun j => bitVal (ZMod 2) (x j)))
      (fun i _ => complexity_affine_le (a i))

end Cslib.Circuits.Boolean.WitnessProjection
