/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Program
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Basis
public import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Offset
import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Decomposition
import CslibFrontier.Foundations.Data.BitString.ZModTwo

/-!
# A product program for a Zhegalkin verifier

The affine decomposition of a Zhegalkin circuit has two rows per conjunction and one
final output row. Each row splits into an affine offset on the ordinary input bits, a
linear form in the witness bits, and a sum of earlier products. Only the first two parts
contribute to the input vector of the product program.

## Main results

* `Cslib.Circuits.Boolean.WitnessProjection.exists_offset_of_zhegalkin` realizes a verifier
  with `k` conjunctions as a product program on `2 * k + 1` such signals and bounds the cost
  of computing their ordinary offsets.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection

open BitString

local notation "F" => ZMod 2

private def selected {n : ℕ} (w : Fin n → Bool) : (Fin n → F) →ₗ[F] F :=
  ∑ j with w j, LinearMap.proj j

private theorem selected_apply {n : ℕ} (w : Fin n → Bool) (x : Fin n → F) :
    selected w x = ∑ j, if w j then x j else 0 := by
  rw [selected, LinearMap.sum_apply]
  simp [Finset.sum_filter]

private def productProgram {p k : ℕ} {f : BooleanFunction p} (d : Zhegalkin.PaddedDecomp f k k) :
    ProductProgram (Fin (2 * k + 1) → F) k :=
  let gate (r : Fin (2 * k)) : (Fin (2 * k + 1) → F) × (Fin k → F) →ᵃ[F] F :=
    ((LinearMap.proj r.castSucc).coprod (selected (d.aG r))).toAffineMap
  { left := fun i => gate ⟨2 * i.val, by omega⟩
    right := fun i => gate ⟨2 * i.val + 1, by omega⟩
    output := ((LinearMap.proj (Fin.last (2 * k))).coprod (selected d.outG)).toAffineMap
    previous := by
      intro i v z z' hz
      have eq (r : Fin (2 * k)) (hr : r.val / 2 = i.val) : gate r (v, z) = gate r (v, z') := by
        change v r.castSucc + selected (d.aG r) z = v r.castSucc + selected (d.aG r) z'
        rw [selected_apply, selected_apply]
        apply congrArg (v r.castSucc + ·)
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j < i
        · rw [hz j hj]
        · simp [d.causal r j (by omega)]
      exact ⟨eq _ (Nat.mul_div_cancel_left i.val (by decide)),
        eq _ (Nat.mul_add_div (m := 2) (by decide) i.val 1)⟩ }

/-- Split the ordinary and witness inputs of a Zhegalkin verifier into an affine offset
and a linear map. The number of input rows depends only on the conjunction count. -/
theorem exists_offset_of_zhegalkin {n m : ℕ} {f : BooleanFunction (n + m)}
    (c : Circuit Zhegalkin.signature (n + m) 1)
    (hc : c.Computes Zhegalkin.interpretation (single f)) :
    let k := c.program.cost Zhegalkin.andCost
    ∃ (g : (Fin n → Bool) → Fin (2 * k + 1) → Bool)
      (P : ProductProgram (Fin (2 * k + 1) → F) k)
      (M : (Fin m → F) →ₗ[F] (Fin (2 * k + 1) → F)),
      complexity interpretation g ≤ (2 * k + 1) * ((n + 1) * 7) ∧
      ∀ x y, f (Fin.append x y) =
        decide (P.eval ((fun i => bitVal F (g x i)) + M (fun j => bitVal F (y j))) = 1) := by
  let k := c.program.cost Zhegalkin.andCost
  obtain ⟨d⟩ := Zhegalkin.exists_paddedDecomp c hc le_rfl
  let C : Fin (2 * k + 1) → Bool := Fin.snoc d.cH d.outC
  let X : Fin (2 * k + 1) → Fin (n + m) → Bool := Fin.snoc d.aX d.outX
  let A (r : Fin (2 * k + 1)) : (Fin n → F) →ᵃ[F] F :=
    AffineMap.const F _ (bitEquiv.symm (C r)) +
      (selected (fun j : Fin n => X r (j.castAdd m))).toAffineMap
  let M : (Fin m → F) →ₗ[F] (Fin (2 * k + 1) → F) :=
    LinearMap.pi (fun r => selected (fun j : Fin m => X r (Fin.natAdd n j)))
  let g (x : Fin n → Bool) (i : Fin (2 * k + 1)) := bitEquiv (A i (fun j => bitVal F (x j)))
  let P := productProgram d
  refine ⟨g, P, M, complexity_affineVector_le A, ?_⟩
  intro x y
  let v := (fun i => bitVal F (g x i)) + M (fun i => bitVal F (y i))
  let z := fun i => bitEquiv.symm (d.gFn i (Fin.append x y))
  have h (r : Fin (2 * k + 1)) (G : Fin k → Bool) :
      v r + selected G z =
        bitEquiv.symm (Zhegalkin.linForm (C r) (X r) G d.gFn (Fin.append x y)) := by
    have hg : bitVal F (g x r) = A r (fun j => bitVal F (x j)) := by
      rw [← bitEquiv_symm_apply]
      exact bitEquiv.symm_apply_apply _
    change bitVal F (g x r) + selected (fun j : Fin m => X r (Fin.natAdd n j))
      (fun i => bitVal F (y i)) + selected G z = _
    rw [hg]
    change bitEquiv.symm (C r) + selected (fun j : Fin n => X r (j.castAdd m))
      (fun i => bitVal F (x i)) + _ + _ = _
    rw [Zhegalkin.linForm, Fin.sum_univ_add]
    cases C r <;> simp [selected_apply, map_sum, apply_ite, z, ← bitEquiv_symm_apply, add_assoc]
  have hgate (r : Fin (2 * k)) :
      v r.castSucc + selected (d.aG r) z =
        bitEquiv.symm (Zhegalkin.linForm (d.cH r) (d.aX r) (d.aG r) d.gFn (Fin.append x y)) := by
    simpa only [C, X, Fin.snoc_castSucc] using h r.castSucc (d.aG r)
  have hz (i : Fin k) : z i = P.left i (v, z) * P.right i (v, z) := by
    change bitEquiv.symm (d.gFn i (Fin.append x y)) = _
    rw [d.gFn_lt i i.isLt, ← Bool.mul_eq_and, map_mul, ← hgate, ← hgate]
    rfl
  change _ = bitEquiv (P.eval v)
  rw [P.eval_eq_of_consistent v z hz]
  change _ = bitEquiv (v (Fin.last _) + selected d.outG z)
  rw [h, bitEquiv.apply_symm_apply]
  simpa only [C, X, Fin.snoc_last] using d.out_eq (Fin.append x y)

end Cslib.Circuits.Boolean.WitnessProjection
