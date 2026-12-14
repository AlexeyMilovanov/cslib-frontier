/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierSector
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Placed
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Specialization

/-!
# Polynomial deformations of exterior sector tensors

If the supplier maps depend affinely on a parameter, the exterior sector tensor has
polynomial entries in fixed bases. Multilinearity proves the claim on pure wedges,
and these wedges span each exterior power.

## Main results

* `exteriorSectorTensor_affine_entries` constructs one polynomial for each entry.
* `exteriorSectorTensor_price_le_at_zero` passes a uniform price bound to the zero fiber
  of the deformation by polynomial specialization.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Module

namespace Cslib.PartyTensor

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

private def polynomialCurve (v : K → E) : Prop :=
  ∀ L : E →ₗ[K] K, ∃ q : Polynomial K, ∀ t, q.eval t = L (v t)

private theorem multilinear_curve {ι : Type} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)]
    (F : MultilinearMap (RingHom.id K) M E) (v : ∀ i, K → M i)
    (h : ∀ i, polynomialCurve (v i)) : polynomialCurve (fun t => F (fun i => v i t)) := by
  classical
  let := Fintype.ofFinite ι
  intro L
  let b i := finBasis K (M i)
  choose q hq using fun i j => h i ((b i).coord j)
  refine ⟨∑ x : ∀ i, Fin (finrank K (M i)),
    (∏ i, q i (x i)) * Polynomial.C (L (F (fun i => b i (x i)))), ?_⟩
  intro t
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_C, hq, Basis.coord_apply]
  have he : F (fun i => v i t) =
      ∑ x : ∀ i, Fin (finrank K (M i)),
        (∏ i, (b i).repr (v i t) (x i)) • F (fun i => b i (x i)) := by
    calc _ = F (fun i => ∑ j, (b i).repr (v i t) j • b i j) := by simp only [Basis.sum_repr]
         _ = _ := by
           rw [F.map_sum]
           simp only [F.map_smul_univ, RingHom.id_apply]
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul]

private theorem affine_wedge_curve {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K E]
    (f g : M →ₗ[K] E) (p : ℕ) (v : ⋀[K]^p M) :
    polynomialCurve (fun t : K => exteriorPower.map p (f + t • g) v) := by
  have hv : v ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K p (M := M))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    simp only [exteriorPower.map_apply_ιMulti]
    apply multilinear_curve (exteriorPower.ιMulti K p (M := E)).toMultilinearMap
      (fun i t => (f + t • g) (a i))
    intro i L
    exact ⟨Polynomial.C (L (f (a i))) + Polynomial.X * Polynomial.C (L (g (a i))), fun t => by
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul]⟩
  | zero => exact fun L => ⟨0, fun t => by simp⟩
  | add v w _ _ ihv ihw =>
    intro L
    obtain ⟨q, hq⟩ := ihv L
    obtain ⟨r, hr⟩ := ihw L
    exact ⟨q + r, fun t => by simp [hq, hr]⟩
  | smul a v _ ih =>
    intro L
    obtain ⟨q, hq⟩ := ih L
    exact ⟨Polynomial.C a * q, fun t => by simp [hq, smul_eq_mul]⟩

variable {n : ℕ} {M : Fin n → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
  [∀ i, FiniteDimensional K (M i)] [FiniteDimensional K E]

/-- Every entry of a fixed-degree sector with affine supplier maps is polynomial in the
deformation parameter. The coordinate alphabets are independent of the parameter. -/
theorem exteriorSectorTensor_affine_entries (f g : ∀ i, M i →ₗ[K] E) (p : Fin n → ℕ)
    (vol : ⋀[K]^(finrank K E) E ≃ₗ[K] K) :
    ∃ q : (∀ i, Fin (finrank K (⋀[K]^(p i) (M i)))) → Polynomial K, ∀ t x,
      (q x).eval t = (exteriorSectorTensor (fun i => f i + t • g i) p vol).entry x := by
  let F := exteriorSectorForm (fun _ : Fin n => LinearMap.id (R := K) (M := E)) p vol
  let b i := finBasis K (⋀[K]^(p i) (M i))
  have hc (x : ∀ i, Fin (finrank K (⋀[K]^(p i) (M i)))) := multilinear_curve F
    (fun i t => exteriorPower.map (p i) (f i + t • g i) (b i (x i)))
    (fun i => affine_wedge_curve (f i) (g i) (p i) (b i (x i)))
  choose q hq using fun x => hc x (LinearMap.id (R := K) (M := K))
  refine ⟨q, fun t x => (hq x t).trans ?_⟩
  have he := exteriorSectorForm_comp (fun _ : Fin n => LinearMap.id (R := K) (M := E))
    (fun i => f i + t • g i) p vol
  simp only [LinearMap.id_comp] at he
  change F _ = exteriorSectorForm (fun i => f i + t • g i) p vol _
  rw [he]
  rfl

/-- Specializing affine supplier maps at zero cannot increase the price of a nonzero
fixed-degree exterior sector over an infinite field. -/
theorem exteriorSectorTensor_price_le_at_zero {X : Type*} [PseudoMetricSpace X]
    [Infinite K] (P : PricedSpace K X) (z : Fin n → X)
    (f g : ∀ i, M i →ₗ[K] E) (p : Fin n → ℕ) (vol : ⋀[K]^(finrank K E) E ≃ₗ[K] K)
    {b : ℝ} (hb : ∀ t : K, t ≠ 0 →
      (∃ x, (exteriorSectorTensor (fun i => f i + t • g i) p vol).entry x ≠ 0) →
        P.price z (exteriorSectorTensor (fun i => f i + t • g i) p vol) ≤ b)
    (h₀ : ∃ x, (exteriorSectorTensor f p vol).entry x ≠ 0) :
    P.price z (exteriorSectorTensor f p vol) ≤ b := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · have he : (fun i => f i + (1 : K) • g i) = f := Subsingleton.elim _ _
    rw [← he] at h₀ ⊢
    exact hb 1 one_ne_zero h₀
  let T := exteriorSectorTensor f p vol
  obtain ⟨q, hq⟩ := exteriorSectorTensor_affine_entries f g p vol
  have he (t : K) : (T.withEntry fun y => (q y).eval t) =
      exteriorSectorTensor (fun i => f i + t • g i) p vol := by
    change T.withEntry (fun y => (q y).eval t) =
      T.withEntry (exteriorSectorTensor (fun i => f i + t • g i) p vol).entry
    exact congrArg T.withEntry (funext fun x => hq t x)
  have he₀ : (T.withEntry fun y => (q y).eval 0) = T := by
    simpa only [zero_smul, add_zero, T] using he 0
  rw [show exteriorSectorTensor f p vol = T from rfl, ← he₀]
  apply P.price_le_at_zero
  · intro t ht hne
    rw [he]
    obtain ⟨x, hx⟩ := hne
    exact hb t ht ⟨x, (hq t x) ▸ hx⟩
  · change ∃ x, (T.withEntry fun y => (q y).eval 0).entry x ≠ 0
    rwa [he₀]

end Cslib.PartyTensor
