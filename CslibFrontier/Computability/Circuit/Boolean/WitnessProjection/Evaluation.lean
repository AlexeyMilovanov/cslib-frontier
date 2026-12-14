/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Program
public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Foundations.Data.BitString.Sign
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Iteration
import CslibFrontier.Foundations.Data.BitString.ZModTwo

/-!
# Boolean circuits for evaluating a product program

For a point test, fixing the witness leaves an affine map from the ordinary input bits to
the input of the product program. We compose this map into the factors and the output.
Building one product at a time makes each value available to every later gate.

## Main results

* `ProductProgram.complexity_eval_le` bounds the De Morgan circuit size for evaluation on
  affine inputs in terms of the number of bits and the number of products.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection.ProductProgram

open BitString

local notation "F" => ZMod 2

variable {X : Type*} [AddCommGroup X] [Module F X] {k n : ℕ}

/-- A form using only the first `t` products can be evaluated once they are available.
Pad the remaining positions by zeros in the affine map. -/
private theorem synthesis_form (a : (Fin n → F) →ᵃ[F] X)
    (z : (Fin n → Bool) → Fin k → F) {t : ℕ} (ht : t ≤ k)
    {s : Set (BooleanFunction n)} (hs : inputs n ⊆ s)
    (hz : ∀ j : Fin k, j.val < t → (fun x => bitEquiv (z x j)) ∈ s)
    (f : X × (Fin k → F) →ᵃ[F] F)
    (hf : ∀ (x : X) (w w' : Fin k → F), (∀ j : Fin k, j.val < t → w j = w' j) →
      f (x, w) = f (x, w')) :
    Synthesis interpretation s
      {fun x => bitEquiv (f (a fun j => bitVal F (x j), z x))} ((n + k + 1) * 7) := by
  let first := LinearMap.funLeft F F (Fin.castAdd t : Fin n → Fin (n + t))
  let last : (Fin (n + t) → F) →ₗ[F] (Fin k → F) :=
    LinearMap.pi fun j => if h : j.val < t then LinearMap.proj (Fin.natAdd n ⟨j.val, h⟩) else 0
  let packed := (a.comp first.toAffineMap).prod last.toAffineMap
  let g : Fin (n + t) → BooleanFunction n :=
    Fin.append (fun i x => x i) (fun j x => bitEquiv (z x (j.castLE ht)))
  have hg (i) : g i ∈ s := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa only [g, Fin.append_left] using hs (show (fun x => x i) ∈ inputs n from ⟨i, rfl⟩)
    · simpa only [g, Fin.append_right] using hz (j.castLE ht) j.isLt
  have h := synthesis_of_complexity_le (complexity_affine_le (f.comp packed)) g hg
  refine (h.mono .rfl .rfl (Nat.mul_le_mul_right 7 (by omega))).congr_iff fun x => ?_
  change bitEquiv (f (a (fun j => bitVal F (g (j.castAdd t) x)),
    last fun i => bitVal F (g i x))) = true ↔ _
  simp only [g, Fin.append_left]
  rw [hf _ _ (z x)]
  intro i hi
  simp only [last, LinearMap.pi_apply, dite_eq_left hi, LinearMap.proj_apply, Fin.append_right,
    ← bitEquiv_symm_apply, RingEquiv.symm_apply_apply]
  rfl

/-- Evaluation on affine inputs costs two affine forms and an AND per product, and one final
affine form. The input map is composed into each form before building the circuit. -/
theorem complexity_eval_le (P : ProductProgram X k) (a : (Fin n → F) →ᵃ[F] X) :
    complexity interpretation
      (single fun x : Fin n → Bool => decide (P.eval (a fun i => bitVal F (x i)) = 1)) ≤
      k * ((n + k + 1) * 14 + 1) + (n + k + 1) * 7 := by
  let z (x : Fin n → Bool) := P.values (a fun i => bitVal F (x i))
  let q (t : ℕ) : Set (BooleanFunction n) :=
    {f | ∃ i : Fin k, i.val + 1 = t ∧ f = fun x => bitEquiv (z x i)}
  have hz (x : Fin n → Bool) := (P.values_eq_iff (a fun i => bitVal F (x i)) (z x)).mp rfl
  have form (t : ℕ) (ht : t ≤ k) := synthesis_form a z ht
    (Set.subset_union_left (t := Synthesis.stages q t))
    fun j hj => Or.inr (Synthesis.subset_stages q hj ⟨j, rfl, rfl⟩)
  have steps : Synthesis interpretation (inputs n) (Synthesis.stages q k)
      (k * ((n + k + 1) * 14 + 1)) := by
    refine Synthesis.steps q _ _ (by simp [q]) fun t ht => ?_
    let i : Fin k := ⟨t, ht⟩
    have hl := form t ht.le (P.left i) fun x w w' hw => (P.previous i x w w' hw).1
    have hr := form t ht.le (P.right i) fun x w w' hw => (P.previous i x w w' hw).2
    refine (hl.and hr).mono .rfl ?_ (by omega)
    rintro _ ⟨j, h, rfl⟩
    have hji : j = i := Fin.ext (Nat.succ.inj h)
    subst j
    apply Set.mem_singleton_iff.mpr
    funext x
    rw [hz x i, map_mul]
    rfl
  have out := form k le_rfl P.output fun _ w w' h => by
    rw [show w = w' from funext fun j => h j j.isLt]
  refine (steps.trans (out.congr_iff fun x => ?_)).complexity_le
  rw [P.eval_eq_of_consistent _ _ (hz x)]
  rfl

end Cslib.Circuits.Boolean.WitnessProjection.ProductProgram
