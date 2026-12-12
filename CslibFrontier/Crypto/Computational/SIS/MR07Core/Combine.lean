/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.Ell2
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid

import CslibFrontier.Probability.IID
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Order.Chebyshev

/-!
# Sublattice quotient sampling and discrete-grid combining procedure

This module formalizes the finite sublattice quotient `SublatticeQuot B S` (`L(B) ∩ P(S)`), the
HNF-free uniform quotient surjection `(ℤ / D ℤ)ⁿ ↠ L(B) ∩ P(S)` (`D = |det(B⁻¹ S)|`), and the
discrete-grid combining procedure (discrete-grid step toward [MicciancioRegev2007], Lemma 5.8,
§5.2, pp. 20–21).

## Main definitions

* `Cslib.Crypto.SIS.MR07.sublatticeMat`: integer transition matrix `U` with `B * U = S` for
  `intLattice S ≤ intLattice B`.
* `Cslib.Crypto.SIS.MR07.SublatticeQuot`, `SublatticeQuot.toVec`, `SublatticeQuot.zero`: finite
  set of quotient representatives `L(B) ∩ P(S)`.
* `Cslib.Crypto.SIS.MR07.quotientHom`: HNF-free surjection `(ℤ / D ℤ)ⁿ → SublatticeQuot B S`.
* `Cslib.Crypto.SIS.MR07.combineColumn`, `combineMatrix`, `combineOutput`: single-column and
  matrix combining maps producing the `ℓ₂`-SIS query matrix `A ∈ ZMod q^{n×m}` and recombined
  lattice vector `x ∈ L(B)`.

## Main results

* `Cslib.Crypto.SIS.MR07.card_sublatticeQuot`: exact cardinality `|SublatticeQuot B S| =
  |det(B⁻¹ S)|`.
* `Cslib.Crypto.SIS.MR07.map_quotientHom_uniform_eq_uniform_sublatticeQuot`: pushing the uniform
  distribution on `(ZMod D)ⁿ` through `quotientHom` yields the exact uniform distribution on
  `SublatticeQuot B S` without computing a Hermite normal form.
* `Cslib.Crypto.SIS.MR07.idealCombine_matrix_eq_uniform`: exact uniformity of the combining query
  matrix `A ∈ ZMod q^{n×m}` when `C` and `V` are uniform ([MicciancioRegev2007], Lemma 5.8,
  item 1).
* `Cslib.Crypto.SIS.MR07.combineOutput_mem_intLattice`,
  `combineOutput_mem_intLattice_and_norm_sub_le`: unconditional membership `combineOutput ∈ L(B)`
  for every `z : Fin m → ℤ`, and discretization error bound `‖x - ∑ z_j c_j‖ ≤ √m · n · ‖S‖ ·
  ‖z‖₂ / q` whenever `A z ≡ 0 (mod q)` ([MicciancioRegev2007], Lemma 5.8, items 2–3).

## Implementation notes

* Uniformity of `quotientHom` avoids Hermite normal form computation by observing via Cramer's rule
  (`Matrix.mul_adjugate`) that every integer vector divisible by `D = |det U|` lies in
  `range U.mulVecLin`, so reduction modulo `D` factors as a surjective group homomorphism onto the
  finite quotient `ℤⁿ ⧸ U ℤⁿ ≃ SublatticeQuot B S`.
* Defining `combineOutput` with integer Euclidean division `((A_int *ᵥ z) k) / q` guarantees
  unconditional membership in `intLattice B` for every `z : Fin m → ℤ` (even when an SIS solver
  outputs an invalid vector), while agreeing with exact real division whenever `A z ≡ 0 (mod q)`.
* Uniformity of `gridRepToZMod` is proved via the explicit shift action `zmodShiftGridRep` on
  `GridRep S q`, which translates `gridRepToZMod` by `+ b` in `(Fin n → ZMod q)`.

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], §5.2 (Lemma 5.8, pp. 20–21 of the December 27, 2005 author's
  copy).
-/

public section

namespace Cslib.Crypto.SIS.MR07

open ZLattice Module Cslib.Probability
open scoped _root_.Matrix BigOperators

variable {n : ℕ}

/-! ### Sublattice transition matrix and quotient representatives `L(B) ∩ P(S)` -/

/-- For `L(S) ≤ L(B)`, construct the integer transition matrix `U` satisfying `B * U = S`. -/
noncomputable def sublatticeMat (B S : Matrix (Fin n) (Fin n) ℤ)
    (hSB : intLattice S ≤ intLattice B) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => Classical.choose ((mem_intLattice_iff B (intCol S j)).1
    (hSB (Submodule.subset_span ⟨j, rfl⟩))) i

/-- The integer transition matrix `sublatticeMat B S hSB` satisfies
`B * sublatticeMat B S hSB = S`. -/
theorem mul_sublatticeMat (B S : Matrix (Fin n) (Fin n) ℤ)
    (hSB : intLattice S ≤ intLattice B) : B * sublatticeMat B S hSB = S := by
  ext i j
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i)
    (Classical.choose_spec ((mem_intLattice_iff B (intCol S j)).1
      (hSB (Submodule.subset_span ⟨j, rfl⟩))))
  exact Int.cast_injective (α := ℝ) <| by
    simpa only [Matrix.mul_apply, sublatticeMat, intCol, Matrix.mulVec, dotProduct,
      Int.cast_sum, Int.cast_mul] using hi.symm

/-- For invertible `B` and `L(S) ≤ L(B)`, `(sublatticeMat B S hSB).det = S.det / B.det`. -/
theorem det_sublatticeMat {B S : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (hSB : intLattice S ≤ intLattice B) : (sublatticeMat B S hSB).det = S.det / B.det := by
  have hdet : B.det * (sublatticeMat B S hSB).det = S.det := by
    rw [← Matrix.det_mul, mul_sublatticeMat]
  rw [← hdet, Int.mul_ediv_cancel_left _ hB]

/-- For invertible `S` and `L(S) ≤ L(B)`, `sublatticeMat B S hSB` has nonzero determinant. -/
theorem det_sublatticeMat_ne_zero {B S : Matrix (Fin n) (Fin n) ℤ}
    (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B) :
    (sublatticeMat B S hSB).det ≠ 0 := fun h0 =>
  hS (by rw [← mul_sublatticeMat B S hSB, Matrix.det_mul, h0, mul_zero])

/-- Canonical finite set of quotient representatives `L(B) ∩ P(S)` (cardinality `|det(B⁻¹ S)|`). -/
@[expose] def SublatticeQuot (B S : Matrix (Fin n) (Fin n) ℤ) : Type :=
  { v : Fin n → ℤ //
      (∀ i, |v i| ≤ ∑ j : Fin n, |S i j|) ∧
      WithLp.toLp 2 (fun i => (v i : ℝ)) ∈ intLattice B ∧
      modParallelepiped S (WithLp.toLp 2 (fun i => (v i : ℝ))) =
        WithLp.toLp 2 (fun i => (v i : ℝ)) }

/-- Embed a `SublatticeQuot B S` representative into `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def SublatticeQuot.toVec {B S : Matrix (Fin n) (Fin n) ℤ}
    (v : SublatticeQuot B S) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (v.val i : ℝ))

private theorem SublatticeQuot.mem_intLattice {B S : Matrix (Fin n) (Fin n) ℤ}
    (v : SublatticeQuot B S) : v.toVec ∈ intLattice B :=
  match v.property with
  | ⟨_, hmem, _⟩ => hmem

private theorem SublatticeQuot.modParallelepiped_toVec {B S : Matrix (Fin n) (Fin n) ℤ}
    (v : SublatticeQuot B S) : modParallelepiped S v.toVec = v.toVec :=
  match v.property with
  | ⟨_, _, hidemp⟩ => hidemp

private theorem SublatticeQuot.ext_toVec {B S : Matrix (Fin n) (Fin n) ℤ}
    {v₁ v₂ : SublatticeQuot B S} (h : v₁.toVec = v₂.toVec) : v₁ = v₂ :=
  Subtype.ext (toVecℤ_injective h)

private theorem toVecℤ_zero : toVecℤ (0 : Fin n → ℤ) = 0 := by
  ext i
  simp

/-- The zero representative `0 ∈ L(B) ∩ P(S)`. -/
def SublatticeQuot.zero (B S : Matrix (Fin n) (Fin n) ℤ) : SublatticeQuot B S :=
  ⟨0,
   fun _ => by
     simpa only [Pi.zero_apply, abs_zero] using Finset.sum_nonneg fun _ _ => abs_nonneg _,
   by
     change toVecℤ 0 ∈ intLattice B
     rw [toVecℤ_zero]
     exact (intLattice B).zero_mem,
   by
     change modParallelepiped S (toVecℤ 0) = toVecℤ 0
     rw [toVecℤ_zero, modParallelepiped_zero]⟩

/-- The coordinate vector of `SublatticeQuot.zero B S` is `0`. -/
@[simp] theorem SublatticeQuot.zero_val (B S : Matrix (Fin n) (Fin n) ℤ) :
    (SublatticeQuot.zero B S).val = 0 := by
  rfl

/-- `SublatticeQuot B S` is always nonempty (`0` is a representative). -/
instance (B S : Matrix (Fin n) (Fin n) ℤ) : Nonempty (SublatticeQuot B S) :=
  ⟨SublatticeQuot.zero B S⟩

/-- `SublatticeQuot B S` is finite via the explicit coordinate box `[-∑_j |S i j|, ∑_j |S i j|]`. -/
noncomputable instance (B S : Matrix (Fin n) (Fin n) ℤ) :
    Fintype (SublatticeQuot B S) :=
  let M : Fin n → ℤ := fun i => ∑ j : Fin n, |S i j|
  letI : Finite (SublatticeQuot B S) := Finite.of_injective
    (fun v : SublatticeQuot B S =>
      (fun i => ⟨v.val i, Finset.mem_Icc.mpr (abs_le.mp (v.property.1 i))⟩ :
        ∀ i : Fin n, { x : ℤ // x ∈ Finset.Icc (-M i) (M i) }))
    fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  Fintype.ofFinite (SublatticeQuot B S)

instance (B S : Matrix (Fin n) (Fin n) ℤ) : DecidableEq (SublatticeQuot B S) :=
  inferInstanceAs (DecidableEq (Subtype _))

/-- Construct a `SublatticeQuot B S` representative from an integer coordinate vector `k`
for `B`. -/
private noncomputable def mkSublatticeQuot (B S : Matrix (Fin n) (Fin n) ℤ)
    (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B) (k : Fin n → ℤ) :
    SublatticeQuot B S :=
  let hw : modParallelepiped S (toVecℤ (B *ᵥ k)) ∈ intLattice B :=
    modParallelepiped_mem_of_le hS hSB ((mem_intLattice_iff B _).2 ⟨k, rfl⟩)
  let m := Classical.choose ((mem_intLattice_iff B _).1 hw)
  have hm : modParallelepiped S (toVecℤ (B *ᵥ k)) =
      WithLp.toLp 2 (fun i => ((B *ᵥ m) i : ℝ)) :=
    Classical.choose_spec ((mem_intLattice_iff B _).1 hw)
  ⟨B *ᵥ m, fun i => by
      have h1 := modParallelepiped_abs_le S (toVecℤ (B *ᵥ k)) i
      rw [hm] at h1
      exact_mod_cast (by simpa [Int.cast_abs, Int.cast_sum] using h1 :
        (|(B *ᵥ m) i| : ℝ) ≤ (∑ j : Fin n, |S i j| : ℤ)),
    hm ▸ hw,
    hm ▸ modParallelepiped_idemp hS _⟩

private theorem mkSublatticeQuot_toVec (B S : Matrix (Fin n) (Fin n) ℤ)
    (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B) (k : Fin n → ℤ) :
    (mkSublatticeQuot B S hS hSB k).toVec = modParallelepiped S (toVecℤ (B *ᵥ k)) :=
  (Classical.choose_spec ((mem_intLattice_iff B _).1
    (modParallelepiped_mem_of_le hS hSB ((mem_intLattice_iff B _).2 ⟨k, rfl⟩)))).symm

private noncomputable def sublatticeQuotCoord {B S : Matrix (Fin n) (Fin n) ℤ}
    (v : SublatticeQuot B S) : Fin n → ℤ :=
  Classical.choose ((mem_intLattice_iff B v.toVec).1 v.mem_intLattice)

private theorem sublatticeQuotCoord_spec {B S : Matrix (Fin n) (Fin n) ℤ}
    (v : SublatticeQuot B S) : v.toVec = toVecℤ (B *ᵥ sublatticeQuotCoord v) :=
  Classical.choose_spec ((mem_intLattice_iff B v.toVec).1 v.mem_intLattice)

private theorem sublatticeQuotCoord_mk (B S : Matrix (Fin n) (Fin n) ℤ)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B) (k : Fin n → ℤ) :
    Submodule.Quotient.mk (p := LinearMap.range (sublatticeMat B S hSB).mulVecLin)
      (sublatticeQuotCoord (mkSublatticeQuot B S hS hSB k)) = Submodule.Quotient.mk k := by
  set v := mkSublatticeQuot B S hS hSB k
  have hdiff : toVecℤ (B *ᵥ k) - v.toVec ∈ intLattice S :=
    mkSublatticeQuot_toVec B S hS hSB k ▸ sub_modParallelepiped_mem hS _
  obtain ⟨m, hm⟩ := (mem_intLattice_iff S _).1 hdiff
  rw [Submodule.Quotient.eq]
  refine ⟨-m, (Matrix.mulVec_injective_of_det_ne_zero hB ?_).symm⟩
  change B *ᵥ (sublatticeQuotCoord v - k) = B *ᵥ (sublatticeMat B S hSB *ᵥ (-m))
  rw [Matrix.mulVec_mulVec, mul_sublatticeMat, Matrix.mulVec_neg, Matrix.mulVec_sub]
  have hvi : toVecℤ (B *ᵥ k - B *ᵥ sublatticeQuotCoord v) = toVecℤ (S *ᵥ m) := by
    convert hm using 1
    ext i
    simp [sublatticeQuotCoord_spec v]
  have hz := toVecℤ_injective hvi
  funext i
  have hi := congrFun hz i
  simp only [Pi.sub_apply, Pi.neg_apply] at hi ⊢
  omega

private noncomputable def sublatticeQuotEquivQuot (B S : Matrix (Fin n) (Fin n) ℤ)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B) :
    SublatticeQuot B S ≃ (Fin n → ℤ) ⧸ LinearMap.range (sublatticeMat B S hSB).mulVecLin :=
  Equiv.ofBijective
    (fun v : SublatticeQuot B S => Submodule.Quotient.mk (sublatticeQuotCoord v))
    ⟨fun v₁ v₂ h => by
      rw [Submodule.Quotient.eq] at h
      obtain ⟨m, hm⟩ := h
      have hsub : v₁.toVec - v₂.toVec ∈ intLattice S := (mem_intLattice_iff S _).2 ⟨m, by
        have hBU : B *ᵥ (sublatticeQuotCoord v₁ - sublatticeQuotCoord v₂) = S *ᵥ m := by
          have hhm : sublatticeMat B S hSB *ᵥ m =
              sublatticeQuotCoord v₁ - sublatticeQuotCoord v₂ := hm
          rw [← hhm, Matrix.mulVec_mulVec, mul_sublatticeMat]
        ext i
        have hi := congrFun hBU i
        simp only [Matrix.mulVec_sub, Pi.sub_apply] at hi
        rw [PiLp.sub_apply, sublatticeQuotCoord_spec v₁, sublatticeQuotCoord_spec v₂]
        change ((B *ᵥ sublatticeQuotCoord v₁) i : ℝ) - ((B *ᵥ sublatticeQuotCoord v₂) i : ℝ) =
          ((S *ᵥ m) i : ℝ)
        exact_mod_cast hi⟩
      exact SublatticeQuot.ext_toVec <| by
        rw [← v₁.modParallelepiped_toVec, ← v₂.modParallelepiped_toVec]
        exact (modParallelepiped_eq_iff_sub_mem hS _ _).2 hsub,
    fun qx => Quotient.inductionOn qx fun k =>
      ⟨mkSublatticeQuot B S hS hSB k, sublatticeQuotCoord_mk B S hB hS hSB k⟩⟩

/-- Exact cardinality `Fintype.card (SublatticeQuot B S) = |det(B⁻¹ S)|`. -/
theorem card_sublatticeQuot {B S : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B) :
    Fintype.card (SublatticeQuot B S) = (S.det / B.det).natAbs := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (sublatticeQuotEquivQuot B S hB hS hSB),
    card_quot_range_mulVecLin _ (det_sublatticeMat_ne_zero hS hSB), det_sublatticeMat hB hSB]

/-- HNF-free quotient surjection `(ZMod D)^n → SublatticeQuot B S` with `D = |det(B⁻¹ S)|`. -/
noncomputable def quotientHom (B S : Matrix (Fin n) (Fin n) ℤ)
    (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B)
    (x : Fin n → ZMod (S.det / B.det).natAbs) : SublatticeQuot B S :=
  mkSublatticeQuot B S hS hSB (fun j => ((x j).val : ℤ))

/-- Explicit parallelepiped characterization of `quotientHom`. -/
theorem quotientHom_toVec (B S : Matrix (Fin n) (Fin n) ℤ)
    (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B)
    (x : Fin n → ZMod (S.det / B.det).natAbs) :
    (quotientHom B S hS hSB x).toVec =
      modParallelepiped S (WithLp.toLp 2 (fun i => ((B *ᵥ fun j => ((x j).val : ℤ)) i : ℝ))) :=
  mkSublatticeQuot_toVec B S hS hSB _

/-- Any integer vector congruent to `0` modulo `|det U|` lies in `range U.mulVecLin` (via Cramer's
rule `U * adjugate U = det U • 1`). -/
private theorem sub_mem_range_of_zmod_eq (U : Matrix (Fin n) (Fin n) ℤ)
    {u v : Fin n → ℤ} (h : ∀ j : Fin n, (u j : ZMod U.det.natAbs) = (v j : ZMod U.det.natAbs)) :
    u - v ∈ LinearMap.range U.mulVecLin := by
  set w : Fin n → ℤ := fun j => (u j - v j) / (U.det.natAbs : ℤ)
  have heq : u - v = (U.det.natAbs : ℤ) • w := funext fun j =>
    (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd (u j - v j) _).1
      (by rw [Int.cast_sub, h j, sub_self]))).symm
  rw [heq]
  have hmul (c : ℤ) : U *ᵥ (c • (U.adjugate *ᵥ w)) = (c * U.det) • w := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul]
  rcases abs_choice U.det with hpos | hneg
  · exact ⟨U.adjugate *ᵥ w, by simpa [hpos, Int.natCast_natAbs] using hmul 1⟩
  · exact ⟨-(U.adjugate *ᵥ w), by simpa [hneg, Int.natCast_natAbs] using hmul (-1)⟩

/-- HNF-free exact uniform sampling on `SublatticeQuot B S` via `(ZMod D)^n ↠ SublatticeQuot B S`
with `D = |det(B⁻¹ S)|` (Cramer's rule `Matrix.mul_adjugate`). -/
theorem map_quotientHom_uniform_eq_uniform_sublatticeQuot
    (B S : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (hS : S.det ≠ 0)
    (hSB : intLattice S ≤ intLattice B) :
    letI : NeZero (S.det / B.det).natAbs :=
      ⟨card_sublatticeQuot hB hS hSB ▸ Fintype.card_ne_zero⟩
    (PMF.uniformOfFintype (Fin n → ZMod (S.det / B.det).natAbs)).map
        (quotientHom B S hS hSB) =
      PMF.uniformOfFintype (SublatticeQuot B S) := by
  set U := sublatticeMat B S hSB
  set e := sublatticeQuotEquivQuot B S hB hS hSB
  have hD : (S.det / B.det).natAbs = U.det.natAbs :=
    congrArg Int.natAbs (det_sublatticeMat hB hSB).symm
  have : NeZero (S.det / B.det).natAbs := ⟨card_sublatticeQuot hB hS hSB ▸ Fintype.card_ne_zero⟩
  -- Build the surjective additive homomorphism `φ : (ZMod D)ⁿ ↠ ℤⁿ ⧸ U ℤⁿ` via Cramer's rule.
  have hsub (u v : Fin n → ℤ)
      (h : ∀ j, (u j : ZMod (S.det / B.det).natAbs) = (v j : ZMod (S.det / B.det).natAbs)) :
      u - v ∈ LinearMap.range U.mulVecLin :=
    sub_mem_range_of_zmod_eq U fun j => hD ▸ h j
  have : Fintype ((Fin n → ℤ) ⧸ LinearMap.range U.mulVecLin) := Fintype.ofEquiv _ e
  let φ : (Fin n → ZMod (S.det / B.det).natAbs) →+
      ((Fin n → ℤ) ⧸ LinearMap.range U.mulVecLin) :=
    { toFun := fun x => Submodule.Quotient.mk fun j => ((x j).val : ℤ)
      map_zero' := by
        change Submodule.Quotient.mk (fun _ : Fin n => (((0 : ZMod _).val : ℤ))) = 0
        simp only [ZMod.val_zero, Nat.cast_zero]
        exact Submodule.Quotient.mk_zero _
      map_add' := fun x y => by
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
        exact hsub _ _ fun j => by simp }
  have hsurj : Function.Surjective φ := fun qk => Quotient.inductionOn qk fun k =>
    ⟨fun j => (k j : ZMod _), by
      change Submodule.Quotient.mk (fun j => (((k j : ZMod _).val : ℤ))) = Submodule.Quotient.mk k
      rw [Submodule.Quotient.eq]
      exact hsub _ _ fun j => by simp⟩
  -- Factor `quotientHom = e.symm ∘ φ` and push uniform through the surjective homomorphism.
  have hcomp : quotientHom B S hS hSB = e.symm ∘ φ := funext fun x =>
    e.injective <| by
      rw [Function.comp_apply, Equiv.apply_symm_apply]
      exact sublatticeQuotCoord_mk B S hB hS hSB fun j => ((x j).val : ℤ)
  rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_addHom φ hsurj,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv e.symm]

/-! ### Discrete-grid combining procedure (finite MR07 Lemma 5.8, pp. 20–21) -/

/-- Discretized parallelepiped coordinate `a(w) = ⌊q · S⁻¹ w⌋ mod q` for `w ∈ GridRep S q`. -/
private noncomputable def gridRepToZMod (S : Matrix (Fin n) (Fin n) ℤ) (q : ℕ)
    (w : GridRep S q) : Fin n → ZMod q :=
  fun k => (Int.floor ((q : ℝ) * ((matR S)⁻¹ *ᵥ WithLp.ofLp w.toVec) k) : ZMod q)

private theorem gridRepToZMod_val {S : Matrix (Fin n) (Fin n) ℤ} (hS : S.det ≠ 0)
    {q : ℕ} (hq : 0 < q) (w : GridRep S q) (k : Fin n) :
    ((gridRepToZMod S q w k).val : ℤ) =
      Int.floor ((q : ℝ) * ((matR S)⁻¹ *ᵥ WithLp.ofLp w.toVec) k) := by
  have hξ : ((matR S)⁻¹ *ᵥ WithLp.ofLp w.toVec) k =
      Int.fract (((matR S)⁻¹ *ᵥ WithLp.ofLp w.toVec) k) := by
    conv_lhs => rw [← w.modParallelepiped_toVec]
    exact congrFun (inv_mulVec_modParallelepiped hS w.toVec) k
  set m : ℤ := Int.floor ((q : ℝ) * ((matR S)⁻¹ *ᵥ WithLp.ofLp w.toVec) k)
  have hm0 : 0 ≤ m := Int.floor_nonneg.mpr <| by
    rw [hξ]
    positivity
  have hm1 : m < (q : ℤ) := Int.floor_lt.2 <| by
    rw [hξ]
    simpa using mul_lt_mul_of_pos_left
      (Int.fract_lt_one (((matR S)⁻¹ *ᵥ WithLp.ofLp w.toVec) k)) (Nat.cast_pos.mpr hq)
  change ((m : ZMod q).val : ℤ) = m
  have hlt : m.toNat < q := by omega
  have hcast : (m : ZMod q) = ((m.toNat : ℕ) : ZMod q) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
  rw [hcast, ZMod.val_natCast_of_lt hlt, Int.toNat_of_nonneg hm0]

/-- Single-column combining map `(v, c) ↦ (w, a)` where `w = (v + c) mod P(S)` and
`a = ⌊q S⁻¹ w⌋ mod q` (MR07 Lemma 5.8, p. 21). -/
noncomputable def combineColumn (B S : Matrix (Fin n) (Fin n) ℤ) (q : ℕ)
    (v : SublatticeQuot B S) (c : GridRep B q) : GridRep S q × (Fin n → ZMod q) :=
  if h : S.det ≠ 0 ∧ 0 < q then
    let w := mkGridRep S h.1 q h.2 (v.toVec + c.toVec)
      (Submodule.add_mem _ (intLattice_le_gridLattice h.2 B v.mem_intLattice) c.mem_gridLattice)
    (w, gridRepToZMod S q w)
  else
    (Classical.arbitrary (GridRep S q), 0)

/-- The first component of `combineColumn B S q v c` represents `(v + c) mod P(S)`. -/
theorem combineColumn_fst_toVec {B S : Matrix (Fin n) (Fin n) ℤ}
    (hS : S.det ≠ 0) {q : ℕ} (hq : 0 < q) (v : SublatticeQuot B S) (c : GridRep B q) :
    (combineColumn B S q v c).1.toVec = modParallelepiped S (v.toVec + c.toVec) := by
  unfold combineColumn
  split_ifs with h
  · exact mkGridRep_toVec S h.1 q h.2 (v.toVec + c.toVec)
      (Submodule.add_mem _ (intLattice_le_gridLattice h.2 B v.mem_intLattice) c.mem_gridLattice)
  · exact (h ⟨hS, hq⟩).elim

private theorem combineColumn_snd_eq {B S : Matrix (Fin n) (Fin n) ℤ}
    (hS : S.det ≠ 0) {q : ℕ} (hq : 0 < q) (v : SublatticeQuot B S) (c : GridRep B q) :
    (combineColumn B S q v c).2 = gridRepToZMod S q (combineColumn B S q v c).1 := by
  unfold combineColumn
  split_ifs with h
  · rfl
  · exact (h ⟨hS, hq⟩).elim

/-- Canonical residue value of the second component of `combineColumn`:
`((combineColumn B S q v c).2 k).val = ⌊q · (S⁻¹ w)_k⌋`, where `w = (combineColumn B S q v c).1`.
-/
theorem combineColumn_snd_val {B S : Matrix (Fin n) (Fin n) ℤ}
    (hS : S.det ≠ 0) {q : ℕ} (hq : 0 < q) (v : SublatticeQuot B S) (c : GridRep B q)
    (k : Fin n) :
    (((combineColumn B S q v c).2 k).val : ℤ) =
      Int.floor ((q : ℝ) * (((S.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ
        WithLp.ofLp (combineColumn B S q v c).1.toVec) k)) := by
  rw [combineColumn_snd_eq hS hq]
  exact gridRepToZMod_val hS hq _ k

/-- Query matrix `A ∈ ZMod q^{n×m}` produced by the combining procedure from `(V, C)`. -/
@[expose] noncomputable def combineMatrix {m : ℕ} (B S : Matrix (Fin n) (Fin n) ℤ) (q : ℕ)
    (V : Fin m → SublatticeQuot B S) (C : Fin m → GridRep B q) :
    Matrix (Fin n) (Fin m) (ZMod q) :=
  fun i j => (combineColumn B S q (V j) (C j)).2 i

/-- Output vector `x = ∑_j z_j (c_j - w_j) + S * ((A_int *ᵥ z) / q)` of the combining procedure.
Using integer Euclidean division `((A_int *ᵥ z) k) / q` ensures `combineOutput ∈ L(B)` holds
unconditionally for every `z : Fin m → ℤ`, and coincides with `S * (A_int *ᵥ z / q)` whenever
`A *ᵥ z ≡ 0 (mod q)`. -/
@[expose] noncomputable def combineOutput {m : ℕ} (B S : Matrix (Fin n) (Fin n) ℤ) (q : ℕ)
    (V : Fin m → SublatticeQuot B S) (C : Fin m → GridRep B q) (z : Fin m → ℤ) :
    EuclideanSpace ℝ (Fin n) :=
  let W := fun j => (combineColumn B S q (V j) (C j)).1
  let A_int : Matrix (Fin n) (Fin m) ℤ :=
    fun i j => (((combineColumn B S q (V j) (C j)).2 i).val : ℤ)
  (∑ j : Fin m, z j • ((C j).toVec - (W j).toVec)) +
    WithLp.toLp 2 (fun i => ((S *ᵥ fun k => ((A_int *ᵥ z) k) / (q : ℤ)) i : ℝ))

/-- Unconditional lattice membership of `combineOutput` for every `z : Fin m → ℤ`. -/
theorem combineOutput_mem_intLattice {m : ℕ} (B S : Matrix (Fin n) (Fin n) ℤ)
    (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B) (q : ℕ) (hq : 0 < q)
    (V : Fin m → SublatticeQuot B S) (C : Fin m → GridRep B q) (z : Fin m → ℤ) :
    combineOutput B S q V C z ∈ intLattice B := by
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (z j) ?_)
    (hSB ((mem_intLattice_iff S _).2 ⟨_, rfl⟩))
  have hdiff : (C j).toVec - (combineColumn B S q (V j) (C j)).1.toVec =
      ((V j).toVec + (C j).toVec - modParallelepiped S ((V j).toVec + (C j).toVec)) -
        (V j).toVec := by
    rw [combineColumn_fst_toVec hS hq]
    abel
  rw [hdiff]
  exact Submodule.sub_mem _ (hSB (sub_modParallelepiped_mem hS _)) (V j).mem_intLattice

private theorem combineColumn_fst_bijective (B S : Matrix (Fin n) (Fin n) ℤ)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B)
    (q : ℕ) (hq : 0 < q) :
    Function.Bijective
      (fun p : SublatticeQuot B S × GridRep B q => (combineColumn B S q p.1 p.2).1) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · -- Injectivity: `(v₁ + c₁) - (v₂ + c₂) ∈ L(S) ≤ L(B)` pins `c₁ = c₂` first, then `v₁ = v₂`.
    rintro ⟨v₁, c₁⟩ ⟨v₂, c₂⟩ h
    dsimp only at h
    have hSdiff : (v₁.toVec + c₁.toVec) - (v₂.toVec + c₂.toVec) ∈ intLattice S :=
      (modParallelepiped_eq_iff_sub_mem hS _ _).1 <| by
        rw [← combineColumn_fst_toVec hS hq, ← combineColumn_fst_toVec hS hq, h]
    have hc_diff : c₁.toVec - c₂.toVec =
        ((v₁.toVec + c₁.toVec) - (v₂.toVec + c₂.toVec)) - (v₁.toVec - v₂.toVec) := by abel
    have hc_eq : c₁ = c₂ := GridRep.ext_toVec hq <| by
      rw [← c₁.modParallelepiped_toVec, ← c₂.modParallelepiped_toVec,
        modParallelepiped_eq_iff_sub_mem hB, hc_diff]
      exact Submodule.sub_mem _ (hSB hSdiff)
        (Submodule.sub_mem _ v₁.mem_intLattice v₂.mem_intLattice)
    subst hc_eq
    refine Prod.ext (SublatticeQuot.ext_toVec ?_) rfl
    rw [← v₁.modParallelepiped_toVec, ← v₂.modParallelepiped_toVec,
      modParallelepiped_eq_iff_sub_mem hS]
    simpa [add_sub_add_right_eq_sub] using hSdiff
  · -- Cardinality match: `|det(B⁻¹ S)| * (q^n * |det B|) = q^n * |det S|`.
    have hdvd : B.det ∣ S.det :=
      ⟨(sublatticeMat B S hSB).det, by rw [← Matrix.det_mul, mul_sublatticeMat]⟩
    rw [Fintype.card_prod, card_sublatticeQuot hB hS hSB, card_gridRep hB hq, card_gridRep hS hq,
      mul_left_comm, ← Int.natAbs_mul, Int.ediv_mul_cancel hdvd]

/-- Grid shift vector `(1 / q) * S * b` for `b : Fin n → ZMod q`. -/
private noncomputable def zmodShiftVec {q : ℕ} (S : Matrix (Fin n) (Fin n) ℤ)
    (b : Fin n → ZMod q) : EuclideanSpace ℝ (Fin n) :=
  ((q : ℝ)⁻¹ : ℝ) • toVecℤ (S *ᵥ fun k => ((b k).val : ℤ))

private theorem zmodShiftVec_add_neg_mem {q : ℕ} [NeZero q] (S : Matrix (Fin n) (Fin n) ℤ)
    (b : Fin n → ZMod q) : zmodShiftVec S b + zmodShiftVec S (-b) ∈ intLattice S := by
  have hdvd (k : Fin n) : (q : ℤ) ∣ (((b k).val : ℤ) + (((-b) k).val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 <| by
      push_cast
      simp
  refine (mem_intLattice_iff S _).2
    ⟨fun k => (((b k).val : ℤ) + (((-b) k).val : ℤ)) / (q : ℤ), ?_⟩
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos q).ne'
  have hvec : (q : ℤ) • (S *ᵥ fun k => (((b k).val : ℤ) + (((-b) k).val : ℤ)) / (q : ℤ)) =
      S *ᵥ ((fun k => ((b k).val : ℤ)) + fun k => (((-b) k).val : ℤ)) := by
    rw [← Matrix.mulVec_smul]
    exact congrArg S.mulVec (funext fun k => Int.mul_ediv_cancel' (hdvd k))
  ext i
  have hi := congrArg (Int.cast (R := ℝ)) (congrFun hvec i)
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast] at hi
  simp only [zmodShiftVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← mul_add,
    ← Int.cast_add]
  change (q : ℝ)⁻¹ * (((S *ᵥ _ + S *ᵥ _) i : ℤ) : ℝ) = _
  rw [← Matrix.mulVec_add, ← hi, inv_mul_cancel_left₀ hq0]

private theorem inv_mulVec_zmodShiftVec {q : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (hS : S.det ≠ 0)
    (b : Fin n → ZMod q) :
    (matR S)⁻¹ *ᵥ WithLp.ofLp (zmodShiftVec S b) = fun j => ((b j).val : ℝ) / q := by
  have hof : WithLp.ofLp (zmodShiftVec S b) = matR S *ᵥ fun j => ((b j).val : ℝ) / q := by
    change (q : ℝ)⁻¹ • WithLp.ofLp (toVecℤ (S *ᵥ _)) = _
    rw [ofLp_toVecℤ_mulVec, ← Matrix.mulVec_smul]
    congr 1
    funext j
    simp [div_eq_inv_mul]
  rw [hof, Matrix.mulVec_mulVec, matR_inv_mul hS, Matrix.one_mulVec]

/-- Translation action of `Fin n → ZMod q` on `GridRep S q` by `(1 / q) * S * b mod P(S)`. -/
private noncomputable def zmodShiftGridRep {q : ℕ} [NeZero q] (S : Matrix (Fin n) (Fin n) ℤ)
    (hS : S.det ≠ 0) (b : Fin n → ZMod q) (w : GridRep S q) : GridRep S q :=
  mkGridRep S hS q (NeZero.pos q) (w.toVec + zmodShiftVec S b)
    (Submodule.add_mem _ w.mem_gridLattice ((mem_gridLattice_iff _).2 ⟨_, rfl⟩))

private theorem zmodShiftGridRep_cancel {q : ℕ} [NeZero q] (S : Matrix (Fin n) (Fin n) ℤ)
    (hS : S.det ≠ 0) (b : Fin n → ZMod q) (w : GridRep S q) :
    zmodShiftGridRep S hS (-b) (zmodShiftGridRep S hS b w) = w :=
  GridRep.ext_toVec (NeZero.pos q) <| by
    simp only [zmodShiftGridRep, mkGridRep_toVec]
    conv_rhs => rw [← w.modParallelepiped_toVec]
    have hdiff :
        modParallelepiped S (w.toVec + zmodShiftVec S b) + zmodShiftVec S (-b) - w.toVec =
          (zmodShiftVec S b + zmodShiftVec S (-b)) -
            (w.toVec + zmodShiftVec S b - modParallelepiped S (w.toVec + zmodShiftVec S b)) := by
      abel
    rw [modParallelepiped_eq_iff_sub_mem hS, hdiff]
    exact Submodule.sub_mem _ (zmodShiftVec_add_neg_mem S b) (sub_modParallelepiped_mem hS _)

private theorem gridRepToZMod_zmodShiftGridRep {q : ℕ} [NeZero q] (S : Matrix (Fin n) (Fin n) ℤ)
    (hS : S.det ≠ 0) (b : Fin n → ZMod q) (w : GridRep S q) :
    gridRepToZMod S q (zmodShiftGridRep S hS b w) = gridRepToZMod S q w + b := funext fun k => by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos q).ne'
  have hto : (matR S)⁻¹ *ᵥ WithLp.ofLp (zmodShiftGridRep S hS b w).toVec =
      fun j => Int.fract (((matR S)⁻¹ *ᵥ WithLp.ofLp w.toVec) j + ((b j).val : ℝ) / q) := by
    rw [zmodShiftGridRep, mkGridRep_toVec, inv_mulVec_modParallelepiped hS,
      WithLp.ofLp_add, Matrix.mulVec_add, inv_mulVec_zmodShiftVec S hS b]
    rfl
  simp only [gridRepToZMod, Pi.add_apply, hto, Int.fract]
  set ξ := ((matR S)⁻¹ *ᵥ WithLp.ofLp w.toVec) k
  set m := Int.floor (ξ + ((b k).val : ℝ) / q)
  have hmul : (q : ℝ) * (ξ + ((b k).val : ℝ) / q - (m : ℝ)) =
      (q : ℝ) * ξ + ((b k).val : ℤ) - ((q : ℤ) * m : ℤ) := by
    push_cast
    field_simp [hq0]
  rw [hmul, Int.floor_sub_intCast, Int.floor_add_intCast]
  simp

private theorem map_gridRepToZMod_uniform {q : ℕ} [NeZero q] (S : Matrix (Fin n) (Fin n) ℤ)
    (hS : S.det ≠ 0) :
    (PMF.uniformOfFintype (GridRep S q)).map (gridRepToZMod S q) =
      PMF.uniformOfFintype (Fin n → ZMod q) :=
  Cslib.Probability.PMF.uniformOfFintype_map_of_shift fun c =>
    ⟨⟨zmodShiftGridRep S hS c, zmodShiftGridRep S hS (-c),
        zmodShiftGridRep_cancel S hS c,
        fun w => by simpa [neg_neg] using zmodShiftGridRep_cancel S hS (-c) w⟩,
      gridRepToZMod_zmodShiftGridRep S hS c⟩

/-- Exact uniformity of the combining query matrix `A ∈ ZMod q^{n×m}` when `C` and `V` are
uniformly random (MR07 Lemma 5.8, item 1, pp. 20–21). -/
theorem idealCombine_matrix_eq_uniform
    {m q : ℕ} [NeZero q] (B S : Matrix (Fin n) (Fin n) ℤ)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B) :
    (PMF.uniformOfFintype (Fin m → GridRep B q)).bind
      (fun C => (PMF.uniformOfFintype (Fin m → SublatticeQuot B S)).map
        (fun V => combineMatrix B S q V C)) =
      PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q)) := by
  have hq : 0 < q := NeZero.pos q
  -- Single column: combining `(v, c) ↦ w` is bijective and `w ↦ a(w)` is uniform on `(ZMod q)ⁿ`.
  have hcol : (PMF.uniformOfFintype (SublatticeQuot B S × GridRep B q)).map
      (fun p => (combineColumn B S q p.1 p.2).2) = PMF.uniformOfFintype (Fin n → ZMod q) := by
    rw [← map_gridRepToZMod_uniform S hS]
    relabel_uniform (Equiv.ofBijective _ (combineColumn_fst_bijective B S hB hS hSB q hq)) with p
    exact combineColumn_snd_eq hS hq p.1 p.2
  -- Product over all `m` independent columns, transposed into an `n × m` matrix.
  let eMat : (Fin m → Fin n → ZMod q) ≃ Matrix (Fin n) (Fin m) (ZMod q) :=
    ⟨fun cols i j => cols j i, fun A j i => A i j, fun _ => rfl, fun _ => rfl⟩
  have hlhs : (PMF.uniformOfFintype (Fin m → GridRep B q)).bind
      (fun C => (PMF.uniformOfFintype (Fin m → SublatticeQuot B S)).map
        (fun V => combineMatrix B S q V C)) =
      ((PMF.uniformOfFintype (Fin m → SublatticeQuot B S × GridRep B q)).map
        (fun f j => (combineColumn B S q (f j).1 (f j).2).2)).map eMat := by
    relabel_uniform ((Equiv.prodComm _ _).trans
      (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => SublatticeQuot B S)
        (fun _ => GridRep B q)).symm)
  rw [hlhs, ← Cslib.Probability.PMF.pi_uniformOfFintype,
    ← Cslib.Probability.PMF.pi_map
      (p := fun _ : Fin m => PMF.uniformOfFintype (SublatticeQuot B S × GridRep B q))
      (f := fun _ (p : SublatticeQuot B S × GridRep B q) => (combineColumn B S q p.1 p.2).2)]
  simp_rw [hcol]
  rw [Cslib.Probability.PMF.pi_uniformOfFintype,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv eMat]

/-- Real matrix-vector multiplication `matR B *ᵥ v` expands as a linear combination of columns
`intCol B j`. -/
private theorem matR_mulVec_eq_sum_intCol (B : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℝ) :
    WithLp.toLp 2 (matR B *ᵥ v) = ∑ j : Fin n, v j • intCol B j := by
  ext i
  simp [intCol, matR, Matrix.mulVec, dotProduct, mul_comm]

/-- Cauchy–Schwarz bound `‖z‖₁ ≤ √m · ‖z‖₂` for an integer vector `z : Fin m → ℤ`. -/
private theorem sum_abs_le_sqrt_mul_norm {m : ℕ} (z : Fin m → ℤ) :
    ∑ j : Fin m, |(z j : ℝ)| ≤ Real.sqrt m * ‖toVecℤ z‖ := by
  have hsq : (∑ j : Fin m, |(z j : ℝ)|) ^ 2 ≤ (Real.sqrt m * ‖toVecℤ z‖) ^ 2 :=
    calc (∑ j : Fin m, |(z j : ℝ)|) ^ 2
        ≤ ((Finset.univ : Finset (Fin m)).card : ℝ) * ∑ j : Fin m, |(z j : ℝ)| ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (m : ℝ) * ‖toVecℤ z‖ ^ 2 := by
          simp [sq_abs, norm_sq_toVecℤ]
      _ = (Real.sqrt m * ‖toVecℤ z‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Scaled `S⁻¹`-coordinates `q · (S⁻¹ w_j)_k` of the combined parallelepiped representatives. -/
private noncomputable def scaledCombineCoord {m : ℕ} (B S : Matrix (Fin n) (Fin n) ℤ) (q : ℕ)
    (V : Fin m → SublatticeQuot B S) (C : Fin m → GridRep B q) (j : Fin m) (k : Fin n) : ℝ :=
  (q : ℝ) * ((matR S)⁻¹ *ᵥ WithLp.ofLp (combineColumn B S q (V j) (C j)).1.toVec) k

/-- Fractional-part expansion of the discretization error `combineOutput - ∑ z_j • c_j` for a
kernel vector `z`. -/
private theorem combineOutput_sub_eq_fract
    {m q : ℕ} (hq : 0 < q) (B S : Matrix (Fin n) (Fin n) ℤ) (hS : S.det ≠ 0)
    (V : Fin m → SublatticeQuot B S) (C : Fin m → GridRep B q) (z : Fin m → ℤ)
    (hker : InKernelLattice (combineMatrix B S q V C) z) :
    combineOutput B S q V C z - ∑ j : Fin m, z j • (C j).toVec =
      (-((q : ℝ)⁻¹)) • ∑ k : Fin n,
        (∑ j : Fin m, (z j : ℝ) * Int.fract (scaledCombineCoord B S q V C j k)) • intCol S k := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have : NeZero q := ⟨hq.ne'⟩
  set W := fun j => (combineColumn B S q (V j) (C j)).1
  set A_int : Matrix (Fin n) (Fin m) ℤ :=
    fun i j => (((combineColumn B S q (V j) (C j)).2 i).val : ℤ)
  -- Express integer division `(A_int *ᵥ z)_k / q` as `(1 / q) * ∑ z_j * ⌊u_{j,k}⌋` via `hker`.
  have hdiv (k : Fin n) : (((A_int *ᵥ z) k / (q : ℤ) : ℤ) : ℝ) =
      (q : ℝ)⁻¹ * ∑ j : Fin m, (z j : ℝ) * (Int.floor (scaledCombineCoord B S q V C j k) : ℝ) := by
    have hdvd : (q : ℤ) ∣ (A_int *ᵥ z) k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 <| by
      simpa [A_int, combineMatrix, Matrix.mulVec, dotProduct, ZMod.natCast_zmod_val] using
        congrFun hker k
    have hcast : (q : ℝ) * (((A_int *ᵥ z) k / (q : ℤ) : ℤ) : ℝ) = ((A_int *ᵥ z) k : ℝ) := by
      exact_mod_cast Int.mul_ediv_cancel' hdvd
    rw [inv_mul_eq_div, eq_div_iff hq0, mul_comm, hcast]
    simp [A_int, scaledCombineCoord, Matrix.mulVec, dotProduct, combineColumn_snd_eq hS hq,
      gridRepToZMod_val hS hq, mul_comm]
  -- Expand each `W j` and the integer-quotient lattice term in the column basis `intCol S`.
  have hW_eq (j : Fin m) : (W j).toVec =
      ∑ k : Fin n, ((q : ℝ)⁻¹ * scaledCombineCoord B S q V C j k) • intCol S k := by
    have hinv : (W j).toVec =
        WithLp.toLp 2 (matR S *ᵥ ((matR S)⁻¹ *ᵥ WithLp.ofLp (W j).toVec)) := by
      rw [Matrix.mulVec_mulVec, matR_mul_inv hS, Matrix.one_mulVec]
    rw [hinv, matR_mulVec_eq_sum_intCol]
    exact Finset.sum_congr rfl fun k _ => by simp [scaledCombineCoord, W, inv_mul_cancel_left₀ hq0]
  have hS_eq : toVecℤ (S *ᵥ fun k => (A_int *ᵥ z) k / (q : ℤ)) =
      ∑ k : Fin n, ((q : ℝ)⁻¹ * ∑ j : Fin m, (z j : ℝ) *
        (Int.floor (scaledCombineCoord B S q V C j k) : ℝ)) • intCol S k := by
    refine ((congrArg (WithLp.toLp 2) (ofLp_toVecℤ_mulVec S _)).trans
      (matR_mulVec_eq_sum_intCol S _)).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [hdiv k]
  -- Cancel `∑ z_j • c_j` and collect the `floor - u = -fract` terms column by column.
  have hlhs : combineOutput B S q V C z - ∑ j : Fin m, z j • (C j).toVec =
      toVecℤ (S *ᵥ fun k => (A_int *ᵥ z) k / (q : ℤ)) - ∑ j : Fin m, (z j : ℝ) • (W j).toVec := by
    simp only [combineOutput, smul_sub, Finset.sum_sub_distrib, ← Int.cast_smul_eq_zsmul ℝ]
    abel
  rw [hlhs, hS_eq]
  simp_rw [hW_eq, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, ← sub_smul]
  exact congrArg (· • intCol S k) <| by
    simp only [Int.fract, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Combining procedure output membership and distance bound ([MicciancioRegev2007], Lemma 5.8,
items 2–3, p. 21): whenever `InKernelLattice (combineMatrix B S q V C) z`,
`combineOutput B S q V C z ∈ intLattice B` and
`‖combineOutput B S q V C z - ∑ j, z j • (C j).toVec‖ ≤ √m · n · ‖intCol S‖ · ‖z‖₂ / q`. -/
theorem combineOutput_mem_intLattice_and_norm_sub_le
    {m q : ℕ} (hq : 0 < q) (B S : Matrix (Fin n) (Fin n) ℤ) (hS : S.det ≠ 0)
    (hSB : intLattice S ≤ intLattice B)
    (V : Fin m → SublatticeQuot B S) (C : Fin m → GridRep B q) (z : Fin m → ℤ)
    (hker : InKernelLattice (combineMatrix B S q V C) z) :
    combineOutput B S q V C z ∈ intLattice B ∧
      ‖combineOutput B S q V C z - ∑ j : Fin m, z j • (C j).toVec‖ ≤
        Real.sqrt m * n * ‖intCol S‖ * ‖WithLp.toLp 2 (fun j => (z j : ℝ))‖ / q := by
  refine ⟨combineOutput_mem_intLattice B S hS hSB q hq V C z, ?_⟩
  rw [combineOutput_sub_eq_fract hq B S hS V C z hker, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg q)
  have hterm (k : Fin n) :
      ‖(∑ j : Fin m, (z j : ℝ) * Int.fract (scaledCombineCoord B S q V C j k)) • intCol S k‖ ≤
        (Real.sqrt m * ‖toVecℤ z‖) * ‖intCol S‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (Int.fract_nonneg (scaledCombineCoord B S q V C j k))]
        exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le).trans
        (sum_abs_le_sqrt_mul_norm z)) (norm_le_pi_norm (intCol S) k) (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum fun k _ => hterm k).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Cslib.Crypto.SIS.MR07
