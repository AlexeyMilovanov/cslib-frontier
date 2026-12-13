/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.CornacchiaPellPowersHurwitzAndJacobiFourSquares.HurwitzQuaternions
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Mod-`p` Matrix Representation and Norm-`p` Left Ideals of Hurwitz Quaternions

Explicit splitting homomorphism `hurwitzPhi : HurwitzQuat →+* M₂(ZMod p)` for every odd prime `p`
and solution `ca² + cb² = -1` in `ZMod p`, together with the `p + 1` principal norm-`p` left ideals
indexing the projective line `ℙ¹(ZMod p)` (A. Hurwitz 1896):

* Surjective ring homomorphism `hurwitzPhi` whose determinant equals the reduced norm modulo `p`
  (`hurwitzPhi_det`) and whose kernel is the two-sided ideal `(p)` (`hurwitzPhi_eq_zero_iff`).
* Unique projective kernel line `existsUnique_lineVec_kernel` for every nonzero singular `2 × 2`
  matrix over `ZMod p`.
* Principal generator `exists_prime_ideal_gen` of norm `p` for each of the `p + 1` maximal left
  ideals above `(p)`.

## Main definitions

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzPhi`: splitting ring homomorphism
  `HurwitzQuat →+* Matrix (Fin 2) (Fin 2) (ZMod p)`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.lineVec`: canonical representatives of the
  `p + 1` points of `ℙ¹(ZMod p)` indexed by `Option (ZMod p)`.

## Main results

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzPhi_det`: determinant-norm compatibility
  `det (hurwitzPhi q) = hurwitzNorm q (mod p)`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzPhi_eq_zero_iff`: kernel characterization
  `hurwitzPhi q = 0 ↔ ∃ r, q = p * r`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.existsUnique_lineVec_kernel`: unique projective
  kernel line for every nonzero singular `2 × 2` matrix over `ZMod p`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.exists_prime_ideal_gen`: norm-`p` principal
  left-ideal generator for each projective line `ℓ : Option (ZMod p)`.

## Implementation notes

The common odd-prime splitting hypotheses `{p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {ca cb : ZMod p}
(hcab : ca ^ 2 + cb ^ 2 = -1)` are factored via a single `section ModPrimeSplitting` block across
the homomorphism, kernel, surjectivity, and ideal-generator declarations. Entry accessor lemmas
`hurwitzPhiFun_00`..`hurwitzPhiFun_11` keep the matrix ring proofs free of long `Matrix.cons_val`
`simp` chains.

## References

* A. Hurwitz, *Ueber die Zahlentheorie der Quaternionen*, Nachr. Ges. Wiss. Göttingen Math.-Phys.
  Kl. (1896), 313–340.
-/

public section

namespace Cslib.NumberTheory.QuadraticFormsAndFourSquares

/-! ### `2 × 2` matrix and vector helpers -/

private theorem zmod_two_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  exact mod_cast ZMod.prime_ne_zero p 2 hp2

private theorem mat2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem vec2_ext {α : Type*} {u v : Fin 2 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption

/-! ### Projective kernel lines of singular `2 × 2` matrices -/

/-- Canonical representatives of the `p + 1` points of `ℙ¹(ZMod p)`: `none ↦ (1, 0)` and
`some t ↦ (t, 1)`. -/
@[expose] def lineVec {p : ℕ} : Option (ZMod p) → (Fin 2 → ZMod p)
  | none => ![1, 0]
  | some t => ![t, 1]

/-- Every nonzero singular `2 × 2` matrix over `ZMod p` kills a unique projective line `lineVec ℓ`.
-/
theorem existsUnique_lineVec_kernel {p : ℕ} (hp : p.Prime)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hne : M ≠ 0) (hdet : Matrix.det M = 0) :
    ∃! ℓ : Option (ZMod p), Matrix.mulVec M (lineVec ℓ) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Matrix.det_fin_two] at hdet
  have hmv : ∀ (v : Fin 2 → ZMod p),
      Matrix.mulVec M v = 0 ↔
        M 0 0 * v 0 + M 0 1 * v 1 = 0 ∧ M 1 0 * v 0 + M 1 1 * v 1 = 0 := fun v => by
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      apply vec2_ext <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] <;> assumption
  -- Phase 1: Construct a kernel line `ℓ` from a nonzero entry in the first column (or `none`).
  have hex : ∃ ℓ : Option (ZMod p), Matrix.mulVec M (lineVec ℓ) = 0 := by
    by_cases hac : M 0 0 = 0 ∧ M 1 0 = 0
    · refine ⟨none, (hmv _).mpr ?_⟩
      simp only [lineVec, Matrix.cons_val_zero, Matrix.cons_val_one, hac.left, hac.right]
      exact ⟨by ring, by ring⟩
    · have hinv_row : ∀ {u v : ZMod p}, u ≠ 0 → u * (-v * u⁻¹) + v * 1 = 0 :=
        fun {_ v} hu => by linear_combination -v * mul_inv_cancel₀ hu
      by_cases ha : M 0 0 ≠ 0
      · refine ⟨some (-M 0 1 * (M 0 0)⁻¹), (hmv _).mpr ?_⟩
        simp only [lineVec, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨hinv_row ha, ?_⟩
        apply mul_left_cancel₀ ha
        linear_combination hdet - M 0 1 * M 1 0 * mul_inv_cancel₀ ha
      · have ha0 : M 0 0 = 0 := not_not.mp ha
        have hc : M 1 0 ≠ 0 := fun hc0 => hac ⟨ha0, hc0⟩
        refine ⟨some (-M 1 1 * (M 1 0)⁻¹), (hmv _).mpr ?_⟩
        simp only [lineVec, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨?_, hinv_row hc⟩
        rw [ha0, zero_mul, zero_sub, neg_eq_zero] at hdet
        have hb0 : M 0 1 = 0 := (mul_eq_zero.mp hdet).resolve_right hc
        rw [ha0, hb0]
        ring
  -- Phase 2: Two distinct kernel lines would span `(ZMod p)²`, forcing `M = 0`.
  obtain ⟨ℓ, hℓ⟩ := hex
  refine ⟨ℓ, hℓ, fun ℓ' hℓ' => ?_⟩
  by_contra hdiff
  have hnone_some : ∀ t : ZMod p,
      Matrix.mulVec M (lineVec none) = 0 →
      Matrix.mulVec M (lineVec (some t)) = 0 → M = 0 := fun t h0 ht => by
    obtain ⟨h0a, h0b⟩ := (hmv _).mp h0
    obtain ⟨hta, htb⟩ := (hmv _).mp ht
    simp only [lineVec, Matrix.cons_val_zero, Matrix.cons_val_one] at h0a h0b hta htb
    have h00 : M 0 0 = 0 := by linear_combination h0a
    have h10 : M 1 0 = 0 := by linear_combination h0b
    have h01 : M 0 1 = 0 := by linear_combination hta - t * h00
    have h11 : M 1 1 = 0 := by linear_combination htb - t * h10
    exact mat2_ext h00 h01 h10 h11
  apply hne
  cases ℓ <;> cases ℓ'
  · exact absurd rfl hdiff
  · rename_i t
    exact hnone_some t hℓ hℓ'
  · rename_i t
    exact hnone_some t hℓ' hℓ
  · rename_i t₁ t₂
    have ht_ne : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr fun heq => hdiff (congrArg some heq.symm)
    obtain ⟨h1, h2⟩ := (hmv _).mp hℓ
    obtain ⟨h3, h4⟩ := (hmv _).mp hℓ'
    simp only [lineVec, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 h4
    have h00 : M 0 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination h1 - h3 : M 0 0 * (t₁ - t₂) = 0)).resolve_right ht_ne
    have h10 : M 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination h2 - h4 : M 1 0 * (t₁ - t₂) = 0)).resolve_right ht_ne
    have h01 : M 0 1 = 0 := by linear_combination h1 - t₁ * h00
    have h11 : M 1 1 = 0 := by linear_combination h2 - t₁ * h10
    exact mat2_ext h00 h01 h10 h11

/-! ### Splitting homomorphism `HurwitzQuat →+* M₂(ZMod p)` and norm-`p` left ideals -/

private def hurwitzPhiFun {p : ℕ} (ca cb : ZMod p) (q : HurwitzQuat) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  !![inv2 * ((q.s : ZMod p) + (q.x : ZMod p) * ca + (q.z : ZMod p) * cb),
     inv2 * ((q.x : ZMod p) * cb - (q.y : ZMod p) - (q.z : ZMod p) * ca);
     inv2 * ((q.x : ZMod p) * cb + (q.y : ZMod p) - (q.z : ZMod p) * ca),
     inv2 * ((q.s : ZMod p) - (q.x : ZMod p) * ca - (q.z : ZMod p) * cb)]

private theorem hurwitzPhiFun_00 {p : ℕ} (ca cb : ZMod p) (q : HurwitzQuat) :
    hurwitzPhiFun ca cb q 0 0 =
      (2 : ZMod p)⁻¹ * ((q.s : ZMod p) + (q.x : ZMod p) * ca + (q.z : ZMod p) * cb) := rfl

private theorem hurwitzPhiFun_01 {p : ℕ} (ca cb : ZMod p) (q : HurwitzQuat) :
    hurwitzPhiFun ca cb q 0 1 =
      (2 : ZMod p)⁻¹ * ((q.x : ZMod p) * cb - (q.y : ZMod p) - (q.z : ZMod p) * ca) := rfl

private theorem hurwitzPhiFun_10 {p : ℕ} (ca cb : ZMod p) (q : HurwitzQuat) :
    hurwitzPhiFun ca cb q 1 0 =
      (2 : ZMod p)⁻¹ * ((q.x : ZMod p) * cb + (q.y : ZMod p) - (q.z : ZMod p) * ca) := rfl

private theorem hurwitzPhiFun_11 {p : ℕ} (ca cb : ZMod p) (q : HurwitzQuat) :
    hurwitzPhiFun ca cb q 1 1 =
      (2 : ZMod p)⁻¹ * ((q.s : ZMod p) - (q.x : ZMod p) * ca - (q.z : ZMod p) * cb) := rfl

section ModPrimeSplitting

variable {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {ca cb : ZMod p} (hcab : ca ^ 2 + cb ^ 2 = -1)
include hp hp2 hcab

private theorem hurwitzPhiFun_mul (q₁ q₂ : HurwitzQuat) :
    hurwitzPhiFun ca cb (q₁ * q₂) = hurwitzPhiFun ca cb q₁ * hurwitzPhiFun ca cb q₂ := by
  -- Clear the factor `4` and verify each of the four `M₂(ZMod p)` entries using `ca² + cb² = -1`.
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne := zmod_two_ne_zero hp hp2
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2_ne
  obtain ⟨hs, hx, hy, hz⟩ := two_mul_hurwitzMul q₁ q₂
  have hcast_eq : ∀ {lhs rhs : ℤ}, lhs = rhs → (lhs : ZMod p) = (rhs : ZMod p) :=
    fun h => congrArg (Int.cast : ℤ → ZMod p) h
  have hsZ := hcast_eq hs
  push_cast at hsZ
  have hxZ := hcast_eq hx
  push_cast at hxZ
  have hyZ := hcast_eq hy
  push_cast at hyZ
  have hzZ := hcast_eq hz
  push_cast at hzZ
  have h4inv : (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = 1 := by
    calc
      (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by ring
      _ = 1 := by rw [h2inv, one_pow]
  have h4_eq : (4 : ZMod p) = 2 * 2 := by ring
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    rw [h4_eq]
    exact mul_ne_zero h2_ne h2_ne
  apply mat2_ext <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hurwitzPhiFun_00, hurwitzPhiFun_01,
      hurwitzPhiFun_10, hurwitzPhiFun_11] <;>
    apply mul_left_cancel₀ h4_ne
  · linear_combination (hsZ + ca * hxZ + cb * hzZ) +
      (2 * ((q₁ * q₂).s : ZMod p) + 2 * ((q₁ * q₂).x : ZMod p) * ca +
        2 * ((q₁ * q₂).z : ZMod p) * cb) * h2inv -
      (((q₁.s : ZMod p) + (q₁.x : ZMod p) * ca + (q₁.z : ZMod p) * cb) *
        ((q₂.s : ZMod p) + (q₂.x : ZMod p) * ca + (q₂.z : ZMod p) * cb) +
       ((q₁.x : ZMod p) * cb - (q₁.y : ZMod p) - (q₁.z : ZMod p) * ca) *
        ((q₂.x : ZMod p) * cb + (q₂.y : ZMod p) - (q₂.z : ZMod p) * ca)) * h4inv -
      ((q₁.x : ZMod p) * (q₂.x : ZMod p) + (q₁.z : ZMod p) * (q₂.z : ZMod p)) * hcab
  · linear_combination (cb * hxZ - hyZ - ca * hzZ) +
      (2 * ((q₁ * q₂).x : ZMod p) * cb - 2 * ((q₁ * q₂).y : ZMod p) -
        2 * ((q₁ * q₂).z : ZMod p) * ca) * h2inv -
      (((q₁.s : ZMod p) + (q₁.x : ZMod p) * ca + (q₁.z : ZMod p) * cb) *
        ((q₂.x : ZMod p) * cb - (q₂.y : ZMod p) - (q₂.z : ZMod p) * ca) +
       ((q₁.x : ZMod p) * cb - (q₁.y : ZMod p) - (q₁.z : ZMod p) * ca) *
        ((q₂.s : ZMod p) - (q₂.x : ZMod p) * ca - (q₂.z : ZMod p) * cb)) * h4inv +
      ((q₁.x : ZMod p) * (q₂.z : ZMod p) - (q₁.z : ZMod p) * (q₂.x : ZMod p)) * hcab
  · linear_combination (cb * hxZ + hyZ - ca * hzZ) +
      (2 * ((q₁ * q₂).x : ZMod p) * cb + 2 * ((q₁ * q₂).y : ZMod p) -
        2 * ((q₁ * q₂).z : ZMod p) * ca) * h2inv -
      (((q₁.x : ZMod p) * cb + (q₁.y : ZMod p) - (q₁.z : ZMod p) * ca) *
        ((q₂.s : ZMod p) + (q₂.x : ZMod p) * ca + (q₂.z : ZMod p) * cb) +
       ((q₁.s : ZMod p) - (q₁.x : ZMod p) * ca - (q₁.z : ZMod p) * cb) *
        ((q₂.x : ZMod p) * cb + (q₂.y : ZMod p) - (q₂.z : ZMod p) * ca)) * h4inv -
      ((q₁.x : ZMod p) * (q₂.z : ZMod p) - (q₁.z : ZMod p) * (q₂.x : ZMod p)) * hcab
  · linear_combination (hsZ - ca * hxZ - cb * hzZ) +
      (2 * ((q₁ * q₂).s : ZMod p) - 2 * ((q₁ * q₂).x : ZMod p) * ca -
        2 * ((q₁ * q₂).z : ZMod p) * cb) * h2inv -
      (((q₁.x : ZMod p) * cb + (q₁.y : ZMod p) - (q₁.z : ZMod p) * ca) *
        ((q₂.x : ZMod p) * cb - (q₂.y : ZMod p) - (q₂.z : ZMod p) * ca) +
       ((q₁.s : ZMod p) - (q₁.x : ZMod p) * ca - (q₁.z : ZMod p) * cb) *
        ((q₂.s : ZMod p) - (q₂.x : ZMod p) * ca - (q₂.z : ZMod p) * cb)) * h4inv -
      ((q₁.x : ZMod p) * (q₂.x : ZMod p) + (q₁.z : ZMod p) * (q₂.z : ZMod p)) * hcab

/-- Explicit splitting homomorphism `HurwitzQuat →+* M₂(ZMod p)` for an odd prime `p` and
`ca² + cb² = -1` in `ZMod p`. -/
def hurwitzPhi : HurwitzQuat →+* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := hurwitzPhiFun ca cb
  map_one' := by
    have : Fact p.Prime := ⟨hp⟩
    change hurwitzPhiFun ca cb ⟨2, 0, 0, 0, rfl, rfl, rfl⟩ = 1
    apply mat2_ext <;> simp [hurwitzPhiFun, inv_mul_cancel₀ (zmod_two_ne_zero hp hp2)]
  map_zero' := by
    change hurwitzPhiFun ca cb ⟨0, 0, 0, 0, rfl, rfl, rfl⟩ = 0
    apply mat2_ext <;> simp [hurwitzPhiFun]
  map_add' q₁ q₂ := by
    have hs : (q₁ + q₂).s = q₁.s + q₂.s := rfl
    have hx : (q₁ + q₂).x = q₁.x + q₂.x := rfl
    have hy : (q₁ + q₂).y = q₁.y + q₂.y := rfl
    have hz : (q₁ + q₂).z = q₁.z + q₂.z := rfl
    apply mat2_ext <;>
      simp only [Matrix.add_apply, hurwitzPhiFun_00, hurwitzPhiFun_01, hurwitzPhiFun_10,
        hurwitzPhiFun_11, hs, hx, hy, hz]
    all_goals
      push_cast
      ring
  map_mul' := hurwitzPhiFun_mul hp hp2 hcab

/-- The determinant of `hurwitzPhi q` equals the reduced norm `hurwitzNorm q` modulo `p`. -/
theorem hurwitzPhi_det (q : HurwitzQuat) :
    Matrix.det (hurwitzPhi hp hp2 hcab q) = (hurwitzNorm q : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne := zmod_two_ne_zero hp hp2
  have h4inv : (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = 1 := by
    calc
      (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by ring
      _ = 1 := by rw [mul_inv_cancel₀ h2_ne, one_pow]
  have h4 := congrArg (Int.cast : ℤ → ZMod p) (four_mul_hurwitzNorm q)
  push_cast at h4
  change Matrix.det (hurwitzPhiFun ca cb q) = _
  dsimp only [hurwitzPhiFun]
  rw [Matrix.det_fin_two_of]
  linear_combination -((2 : ZMod p)⁻¹) ^ 2 * h4 + (hurwitzNorm q : ZMod p) * h4inv -
    ((2 : ZMod p)⁻¹) ^ 2 * ((q.x : ZMod p) ^ 2 + (q.z : ZMod p) ^ 2) * hcab

/-- The kernel of `hurwitzPhi` is precisely the two-sided ideal `(p) ⊆ HurwitzQuat`. -/
theorem hurwitzPhi_eq_zero_iff (q : HurwitzQuat) :
    hurwitzPhi hp hp2 hcab q = 0 ↔ ∃ r : HurwitzQuat, q = (p : HurwitzQuat) * r := by
  have : Fact p.Prime := ⟨hp⟩
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (zmod_two_ne_zero hp hp2)
  constructor
  · intro h0
    -- Phase 1: Invert the `2 × 2` linear system to show `p` divides all four coordinates of `q`.
    have ha : hurwitzPhiFun ca cb q 0 0 = 0 := congrFun (congrFun h0 0) 0
    have hb : hurwitzPhiFun ca cb q 0 1 = 0 := congrFun (congrFun h0 0) 1
    have hc : hurwitzPhiFun ca cb q 1 0 = 0 := congrFun (congrFun h0 1) 0
    have hd : hurwitzPhiFun ca cb q 1 1 = 0 := congrFun (congrFun h0 1) 1
    rw [hurwitzPhiFun_00] at ha
    rw [hurwitzPhiFun_01] at hb
    rw [hurwitzPhiFun_10] at hc
    rw [hurwitzPhiFun_11] at hd
    have hqs : (q.s : ZMod p) = 0 := by linear_combination ha + hd - (q.s : ZMod p) * h2inv
    have hqy : (q.y : ZMod p) = 0 := by linear_combination hc - hb - (q.y : ZMod p) * h2inv
    have h1 : (q.x : ZMod p) * ca + (q.z : ZMod p) * cb = 0 := by
      linear_combination ha - hd - ((q.x : ZMod p) * ca + (q.z : ZMod p) * cb) * h2inv
    have h2 : (q.x : ZMod p) * cb - (q.z : ZMod p) * ca = 0 := by
      linear_combination hb + hc - ((q.x : ZMod p) * cb - (q.z : ZMod p) * ca) * h2inv
    have hqx : (q.x : ZMod p) = 0 := by
      linear_combination -ca * h1 - cb * h2 + (q.x : ZMod p) * hcab
    have hqz : (q.z : ZMod p) = 0 := by
      linear_combination -cb * h1 + ca * h2 + (q.z : ZMod p) * hcab
    -- Phase 2: Divide coordinates by odd `p`, preserving their common parity.
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd q.s p).mp hqs with ⟨rs, hrs⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd q.x p).mp hqx with ⟨rx, hrx⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd q.y p).mp hqy with ⟨ry, hry⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd q.z p).mp hqz with ⟨rz, hrz⟩
    have hp_odd : (p : ℤ) % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hp2
      · exact_mod_cast h
    have hpar_eq : ∀ t : ℤ, ((p : ℤ) * t) % 2 = t % 2 := fun t => by
      obtain ⟨k, hk⟩ : ∃ k, (p : ℤ) = 2 * k + 1 := ⟨(p : ℤ) / 2, by omega⟩
      have hmul : (p : ℤ) * t = 2 * (k * t) + t := by
        rw [hk]
        ring
      omega
    have hr_hx : rs % 2 = rx % 2 := by
      rw [← hpar_eq rs, ← hpar_eq rx, ← hrs, ← hrx]
      exact q.hx
    have hr_hy : rs % 2 = ry % 2 := by
      rw [← hpar_eq rs, ← hpar_eq ry, ← hrs, ← hry]
      exact q.hy
    have hr_hz : rs % 2 = rz % 2 := by
      rw [← hpar_eq rs, ← hpar_eq rz, ← hrs, ← hrz]
      exact q.hz
    refine ⟨⟨rs, rx, ry, rz, hr_hx, hr_hy, hr_hz⟩, ?_⟩
    obtain ⟨ms, mx, my, mz⟩ := hurwitz_natCast_mul_coords ⟨rs, rx, ry, rz, hr_hx, hr_hy, hr_hz⟩ p
    exact HurwitzQuat.ext (by linarith only [hrs, ms]) (by linarith only [hrx, mx])
      (by linarith only [hry, my]) (by linarith only [hrz, mz])
  · rintro ⟨r, rfl⟩
    rw [map_mul, map_natCast]
    have hp0 : (p : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
      apply mat2_ext <;> simp [Matrix.natCast_apply]
    rw [hp0, zero_mul]

private theorem hurwitzPhi_surj (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∃ q : HurwitzQuat, hurwitzPhi hp hp2 hcab q = M := by
  have : Fact p.Prime := ⟨hp⟩
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (zmod_two_ne_zero hp hp2)
  set s₀ : ZMod p := M 0 0 + M 1 1
  set y₀ : ZMod p := M 1 0 - M 0 1
  set x₀ : ZMod p := -(ca * (M 0 0 - M 1 1) + cb * (M 0 1 + M 1 0))
  set z₀ : ZMod p := -(cb * (M 0 0 - M 1 1) - ca * (M 0 1 + M 1 0))
  set q : HurwitzQuat :=
    ⟨2 * (((2 : ZMod p)⁻¹ * s₀).val : ℤ),
     2 * (((2 : ZMod p)⁻¹ * x₀).val : ℤ),
     2 * (((2 : ZMod p)⁻¹ * y₀).val : ℤ),
     2 * (((2 : ZMod p)⁻¹ * z₀).val : ℤ),
     by omega, by omega, by omega⟩
  refine ⟨q, ?_⟩
  have hcast : ∀ t : ZMod p, ((2 * (((2 : ZMod p)⁻¹ * t).val : ℤ) : ℤ) : ZMod p) = t := fun t => by
    push_cast
    rw [ZMod.natCast_zmod_val, ← mul_assoc, h2inv, one_mul]
  change hurwitzPhiFun ca cb q = M
  apply mat2_ext
  · rw [hurwitzPhiFun_00]
    dsimp only [q]
    rw [hcast, hcast, hcast]
    dsimp only [s₀, x₀, z₀]
    linear_combination M 0 0 * h2inv - (2 : ZMod p)⁻¹ * (M 0 0 - M 1 1) * hcab
  · rw [hurwitzPhiFun_01]
    dsimp only [q]
    rw [hcast, hcast, hcast]
    dsimp only [x₀, y₀, z₀]
    linear_combination M 0 1 * h2inv - (2 : ZMod p)⁻¹ * (M 0 1 + M 1 0) * hcab
  · rw [hurwitzPhiFun_10]
    dsimp only [q]
    rw [hcast, hcast, hcast]
    dsimp only [x₀, y₀, z₀]
    linear_combination M 1 0 * h2inv - (2 : ZMod p)⁻¹ * (M 0 1 + M 1 0) * hcab
  · rw [hurwitzPhiFun_11]
    dsimp only [q]
    rw [hcast, hcast, hcast]
    dsimp only [s₀, x₀, z₀]
    linear_combination M 1 1 * h2inv + (2 : ZMod p)⁻¹ * (M 0 0 - M 1 1) * hcab

/-- Each projective line `ℓ : Option (ZMod p)` determines a principal left ideal of `HurwitzQuat`
generated by an element `π` of reduced norm `p`. -/
theorem exists_prime_ideal_gen (ℓ : Option (ZMod p)) :
    ∃ π : HurwitzQuat, hurwitzNorm π = p ∧
      ∀ q : HurwitzQuat, Matrix.mulVec (hurwitzPhi hp hp2 hcab q) (lineVec ℓ) = 0 ↔
        ∃ r : HurwitzQuat, q = r * π := by
  -- Phase 1: Define the left ideal `I = {q | φ(q) · lineVec ℓ = 0}` and take a min-norm generator.
  have : Fact p.Prime := ⟨hp⟩
  set φ := hurwitzPhi hp hp2 hcab
  set I : HurwitzQuat → Prop := fun q => Matrix.mulVec (φ q) (lineVec ℓ) = 0
  have hI_sub : ∀ a b : HurwitzQuat, I a → I b → I (a - b) := fun a b ha hb => by
    dsimp only [I] at ha hb ⊢
    rw [map_sub, Matrix.sub_mulVec, ha, hb, sub_self]
  have hI_lmul : ∀ r q : HurwitzQuat, I q → I (r * q) := fun r q hq => by
    dsimp only [I] at hq ⊢
    rw [map_mul, ← Matrix.mulVec_mulVec, hq, Matrix.mulVec_zero]
  have hI_p : I (p : HurwitzQuat) := by
    dsimp only [I]
    have h0 : φ (p : HurwitzQuat) = 0 :=
      (hurwitzPhi_eq_zero_iff hp hp2 hcab _).mpr ⟨1, (mul_one _).symm⟩
    rw [h0, Matrix.zero_mulVec]
  have hp_norm := hurwitzNorm_natCast p
  let _ := Classical.decPred (fun n : ℕ => 1 ≤ n ∧ ∃ q : HurwitzQuat, I q ∧ hurwitzNorm q = n)
  have hex : ∃ n : ℕ, 1 ≤ n ∧ ∃ q : HurwitzQuat, I q ∧ hurwitzNorm q = n :=
    ⟨p ^ 2, by nlinarith [hp.two_le], (p : HurwitzQuat), hI_p, hp_norm⟩
  set n₀ : ℕ := Nat.find hex
  obtain ⟨hn₀1, π, hI_π, hπ_norm⟩ := Nat.find_spec hex
  have hπ_ne : π ≠ 0 := fun h0 => by
    rw [h0, (hurwitzNorm_eq_zero_iff 0).mpr rfl] at hπ_norm
    omega
  -- Phase 2: Norm-Euclidean left division shows `I` is the principal left ideal `HurwitzQuat * π`.
  have hgen : ∀ q : HurwitzQuat, I q ↔ ∃ r : HurwitzQuat, q = r * π := by
    intro q
    constructor
    · intro hIq
      obtain ⟨r, rem, hdiv, hlt⟩ := hurwitzQuat_left_div q hπ_ne
      have hI_rem : I rem :=
        (add_sub_cancel_left (r * π) rem ▸ hdiv ▸ hI_sub q (r * π) hIq (hI_lmul r π hI_π))
      have hrem0 : rem = 0 := by
        by_contra hrem_ne
        have hrem_pos : 1 ≤ hurwitzNorm rem :=
          Nat.pos_of_ne_zero fun h0 => hrem_ne ((hurwitzNorm_eq_zero_iff rem).mp h0)
        have hmin := Nat.find_min' hex ⟨hrem_pos, rem, hI_rem, rfl⟩
        omega
      rw [hrem0, add_zero] at hdiv
      exact ⟨r, hdiv⟩
    · rintro ⟨r, rfl⟩
      exact hI_lmul r π hI_π
  -- Phase 3: Since `hurwitzNorm π ∣ p²` and neither `1` nor `p²` is possible, `hurwitzNorm π = p`.
  have hπ_dvd : hurwitzNorm π ∣ p ^ 2 := by
    obtain ⟨r₁, hr₁⟩ := (hgen (p : HurwitzQuat)).mp hI_p
    refine ⟨hurwitzNorm r₁, ?_⟩
    rw [← hp_norm, hr₁, hurwitzNorm_mul, mul_comm]
  have hπ_ne1 : hurwitzNorm π ≠ 1 := by
    intro h1
    have hI_one : I 1 := by
      have h1eq : (1 : HurwitzQuat) = hurwitzConj π * π := by
        rw [hurwitz_conj_mul, h1, Nat.cast_one]
      rw [h1eq]
      exact hI_lmul (hurwitzConj π) π hI_π
    dsimp only [I] at hI_one
    rw [map_one, Matrix.one_mulVec] at hI_one
    rcases ℓ with _ | t
    · exact one_ne_zero (congrFun hI_one 0)
    · exact one_ne_zero (congrFun hI_one 1)
  have hπ_nep2 : hurwitzNorm π ≠ p ^ 2 := by
    intro hp2_eq
    set M₀ : Matrix (Fin 2) (Fin 2) (ZMod p) := match ℓ with
      | none => !![0, 1; 0, 0]
      | some t => !![1, -t; 0, 0]
    obtain ⟨q₀, hq₀⟩ := hurwitzPhi_surj hp hp2 hcab M₀
    have hI_q₀ : I q₀ := by
      dsimp only [I]
      rw [hq₀]
      rcases ℓ with _ | t <;>
        · apply vec2_ext <;> simp [M₀, lineVec, Matrix.mulVec, dotProduct]
    obtain ⟨r₁, hr₁⟩ := (hgen (p : HurwitzQuat)).mp hI_p
    have hr₁_norm : hurwitzNorm r₁ = 1 := by
      have h := congrArg hurwitzNorm hr₁
      rw [hp_norm, hurwitzNorm_mul, hp2_eq] at h
      exact (Nat.mul_left_cancel (pow_pos hp.pos 2)
        (by linarith only [h] : p ^ 2 * 1 = p ^ 2 * hurwitzNorm r₁)).symm
    have hπ_p : π = hurwitzConj r₁ * (p : HurwitzQuat) := by
      calc
        π = (1 : HurwitzQuat) * π := (one_mul π).symm
        _ = (hurwitzConj r₁ * r₁) * π := by rw [hurwitz_conj_mul, hr₁_norm, Nat.cast_one]
        _ = hurwitzConj r₁ * (p : HurwitzQuat) := by rw [mul_assoc, ← hr₁]
    have hphi_π0 : φ π = 0 :=
      (hurwitzPhi_eq_zero_iff hp hp2 hcab π).mpr
        ⟨hurwitzConj r₁, by rw [hπ_p, (Nat.cast_commute p _).eq]⟩
    obtain ⟨r₂, hr₂⟩ := (hgen q₀).mp hI_q₀
    have hphi_q₀0 : φ q₀ = 0 := by rw [hr₂, map_mul, hphi_π0, mul_zero]
    rw [hq₀] at hphi_q₀0
    cases ℓ
    · exact one_ne_zero (congrFun (congrFun hphi_q₀0 0) 1)
    · exact one_ne_zero (congrFun (congrFun hphi_q₀0 0) 0)
  have hπ_eq_p : hurwitzNorm π = p := by
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hπ_dvd
    have hj1 : j = 1 := by
      by_contra hne
      rcases (by omega : j = 0 ∨ j = 2) with rfl | rfl
      · exact hπ_ne1 (hj_eq.trans (pow_zero p))
      · exact hπ_nep2 hj_eq
    exact hj_eq.trans (hj1 ▸ pow_one p)
  exact ⟨π, hπ_eq_p, hgen⟩

end ModPrimeSplitting

end Cslib.NumberTheory.QuadraticFormsAndFourSquares
