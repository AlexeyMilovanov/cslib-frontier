/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Labrador.FoldBase
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relaxed Openings, `ℓ₂` Module-SIS Collisions, and Algebraic Helpers for LaBRADOR

Supporting algebraic layer for 1-round LaBRADOR extraction over any `spec : SplittingRingSpec`,
extending `CslibFrontier.Crypto.Protocols.Labrador.FoldBase` (after [BeullensSeiler2023], locator
not verified):

1. **Challenge and scalar invertibility**: `ℓ₁` bound `≤ 118` for `LabChallenge`, oddness of
   `spec.modulus`, invertibility of `2` in `spec.Ring`, pairwise invertibility of scalar challenges
   in `Fin spec.minPrime` (via `ZMod.prodEquivPi`), and uniqueness of centered `ZMod.valMinAbs`
   representatives modulo the odd modulus `spec.modulus` (via `ZMod.valMinAbs_spec`).
2. **Centered lifting and `ℓ₂` norm bounds**: `centerLiftVec` (via `ZMod.valMinAbs`),
   `liftIntVec_sub`, `polyVecEll2Sq_sub_le`, and the multi-limb recomposition bound
   `multiLimb_polyVec_ell2Sq_le` (proved via `EuclideanSpace ℝ (Fin n × Fin 64)` and `norm_sum_le`).
3. **`ℓ₂` Module-SIS solutions and relaxed openings**: `IsEll2MSISSolution`,
   `shortOpening_collision_msis`, `RelaxedOpening` (with `toVec`, `Valid`, `toVec_eq_iff`,
   `relaxedCollisionVec`, and `relaxedOpening_collision_msis`), plus `FoldedOpening.NormValid`.

## Scope

* **Algebraic predicate only:** `IsEll2MSISSolution` is a pure algebraic kernel/norm predicate (not
  a hardness assumption or game); it is stated directly on `spec.Ring`-valued matrices because
  `CslibFrontier.Crypto.Computational.SIS.Module` uses `ℓ_∞` bounds on coefficient-array matrices
  and `CslibFrontier.Crypto.Computational.SIS.Ell2` covers plain `ZMod q` SIS.
* **Source correspondence:** original supporting lemmas for the 1-round LaBRADOR folding
  extraction of [BeullensSeiler2023]; no internal theorem, lemma, or section locators are
  attributed (locator not verified).

## Main definitions

* `Cslib.Crypto.Protocols.Labrador.centerLiftVec`: centered integer lift of `Fin n → spec.Ring` via
  `ZMod.valMinAbs`.
* `Cslib.Crypto.Protocols.Labrador.IsEll2MSISSolution`: `ℓ₂`-norm Module-SIS solution predicate over
  `spec.Ring`.
* `Cslib.Crypto.Protocols.Labrador.RelaxedOpening`, `RelaxedOpening.toVec`, `RelaxedOpening.Valid`,
  `relaxedCollisionVec`: relaxed Ajtai opening with invertible short denominator and its
  cross-multiplied collision vector.
* `Cslib.Crypto.Protocols.Labrador.FoldedOpening.NormValid`: per-limb `ℓ₂` validity predicate for
  folded openings.

## Main results

* `Cslib.Crypto.Protocols.Labrador.labChallenge_diff_l1_le`, `labChallenge_sub_isUnit`,
  `SplittingRingSpec.two_isUnit`, `SplittingRingSpec.scalarChal_sub_isUnit`,
  `SplittingRingSpec.valMinAbs_eq_of_zmod_eq`.
* `Cslib.Crypto.Protocols.Labrador.multiLimb_polyVec_ell2Sq_le`.
* `Cslib.Crypto.Protocols.Labrador.shortOpening_collision_msis`,
  `Cslib.Crypto.Protocols.Labrador.relaxedOpening_collision_msis`.

## References

* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Labrador

open Cslib
open scoped BigOperators Matrix

/-! ### 1. Challenge and `SplittingRingSpec` Invertibility Helpers -/

/-- The `ℓ₁` norm of any difference `c₁ - c₂` of two `LabChallenge` elements is at most `118`. -/
theorem labChallenge_diff_l1_le (c₁ c₂ : LabChallenge) :
    (∑ k : Fin 64, |(c₁.val - c₂.val) k|) ≤ 118 := by
  have h1 := (challengeC193114_norms c₁.property).1
  have h2 := (challengeC193114_norms c₂.property).1
  calc ∑ k : Fin 64, |(c₁.val - c₂.val) k|
      ≤ ∑ k : Fin 64, (|c₁.val k| + |c₂.val k|) :=
        Finset.sum_le_sum fun k _ => abs_sub (c₁.val k) (c₂.val k)
    _ = (∑ k : Fin 64, |c₁.val k|) + ∑ k : Fin 64, |c₂.val k| := Finset.sum_add_distrib
    _ = 118 := by rw [h1, h2]; norm_num

/-- Distinct `LabChallenge` elements have an invertible difference in `spec.Ring`. -/
theorem labChallenge_sub_isUnit (spec : SplittingRingSpec) {c₁ c₂ : LabChallenge}
    (hne : c₁ ≠ c₂) : IsUnit (c₁.toRing spec - c₂.toRing spec) :=
  splittingRing_challengeC193114_diff_isUnit spec c₁.property c₂.property
    (fun h => hne (Subtype.ext h))

namespace SplittingRingSpec

/-- Every `SplittingRingSpec` has an odd composite modulus (product of primes `≡ 9 mod 16`). -/
theorem modulus_odd (spec : SplittingRingSpec) : Odd spec.modulus := by
  unfold modulus
  refine Finset.prod_induction spec.primes Odd (fun _ _ ha hb => ha.mul hb) odd_one fun i _ => ?_
  have hs := spec.hSplit i
  exact Nat.odd_iff.mpr (by omega)

/-- `2` is invertible in `spec.Ring` since `spec.modulus` is odd. -/
theorem two_isUnit (spec : SplittingRingSpec) : IsUnit (2 : spec.Ring) := by
  have hcop : Nat.Coprime 2 spec.modulus := Nat.coprime_two_left.mpr spec.modulus_odd
  have hu : IsUnit ((2 : ℕ) : ZMod spec.modulus) := (ZMod.unitOfCoprime 2 hcop).isUnit
  have hm := hu.map (algebraMap (ZMod spec.modulus) spec.Ring)
  rwa [map_natCast] at hm

/-- Distinct scalar challenges in `Fin spec.minPrime` have invertible difference in
`ZMod spec.modulus`. -/
theorem scalarChal_sub_isUnit (spec : SplittingRingSpec) {a b : Fin spec.minPrime}
    (hne : a ≠ b) : IsUnit ((a.val : ZMod spec.modulus) - (b.val : ZMod spec.modulus)) := by
  let e := ZMod.prodEquivPi spec.primes spec.hCoprime
  change IsUnit ((a.val : ZMod (∏ i, spec.primes i)) - (b.val : ZMod (∏ i, spec.primes i)))
  rw [← MulEquiv.isUnit_map e.toMulEquiv, Pi.isUnit_iff]
  intro i
  have : Fact (spec.primes i).Prime := ⟨spec.hPrime i⟩
  have hle : spec.minPrime ≤ spec.primes i := Finset.inf'_le spec.primes (Finset.mem_univ i)
  have hval : e ((a.val : ZMod (∏ j, spec.primes j)) - (b.val : ZMod (∏ j, spec.primes j))) i =
      (a.val : ZMod (spec.primes i)) - (b.val : ZMod (spec.primes i)) := by
    simp only [map_sub, map_natCast, Pi.sub_apply, Pi.natCast_apply]
  change IsUnit (e _ i)
  rw [hval, isUnit_iff_ne_zero, sub_ne_zero]
  intro heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le a.isLt hle),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le b.isLt hle)] at hv
  exact hne (Fin.ext hv)

/-- Uniqueness of centered `ZMod.valMinAbs` representatives modulo the odd modulus
`spec.modulus`. -/
theorem valMinAbs_eq_of_zmod_eq (spec : SplittingRingSpec) {a : ZMod spec.modulus} {b : ℤ}
    (heq : a = (b : ZMod spec.modulus)) (hb : 2 * |b| ≤ (spec.modulus : ℤ)) :
    a.valMinAbs = b := by
  have : NeZero spec.modulus := ⟨by have := spec.modulus_gt_4096; omega⟩
  obtain ⟨k, hk⟩ := spec.modulus_odd
  have hlt : 2 * |b| < (spec.modulus : ℤ) := by
    rw [hk] at hb ⊢
    push_cast at hb ⊢
    omega
  refine (ZMod.valMinAbs_spec a b).mpr ⟨heq, ?_, ?_⟩
  · rcases abs_cases b with ⟨h, _⟩ | ⟨h, _⟩
    · omega
    · omega
  · rcases abs_cases b with ⟨h, _⟩ | ⟨h, _⟩
    · omega
    · omega

end SplittingRingSpec

/-! ### 2. Centered Lifting and `ℓ₂` Norm Bounds -/

/-- `liftIntVec` preserves subtraction. -/
theorem liftIntVec_sub (spec : SplittingRingSpec) {n : ℕ} (u v : Fin n × Fin 64 → ℤ) :
    liftIntVec spec (u - v) = liftIntVec spec u - liftIntVec spec v :=
  funext fun _ => spec.ofIntPoly_sub _ _

/-- Centered integer lift of a ring vector `Fin n → spec.Ring` via `ZMod.valMinAbs`. -/
@[expose] def centerLiftVec (spec : SplittingRingSpec) {n : ℕ} (v : Fin n → spec.Ring) :
    Fin n × Fin 64 → ℤ :=
  fun p => ((v p.1).coeffs p.2).valMinAbs

/-- `liftIntVec` is a left inverse to `centerLiftVec`. -/
@[simp] theorem liftIntVec_centerLiftVec (spec : SplittingRingSpec) {n : ℕ}
    (v : Fin n → spec.Ring) : liftIntVec spec (centerLiftVec spec v) = v := by
  funext col
  ext k
  simp only [liftIntVec, centerLiftVec, SplittingRingSpec.ofIntPoly, Negacyclic.coeffs_mapPoly,
    Int.coe_castRingHom, ZMod.coe_valMinAbs]

/-- Every coordinate of `centerLiftVec` is centered: `2 * |x| ≤ spec.modulus`. -/
theorem centerLiftVec_centered (spec : SplittingRingSpec) {n : ℕ} (v : Fin n → spec.Ring)
    (p : Fin n × Fin 64) : 2 * |centerLiftVec spec v p| ≤ (spec.modulus : ℤ) :=
  two_mul_abs_valMinAbs_le _

/-- Triangle inequality in squared form for differences: `‖u - v‖₂² ≤ (2 * B)²`. -/
theorem polyVecEll2Sq_sub_le {n B : ℕ} {u v : Fin n × Fin 64 → ℤ}
    (hu : polyVecEll2Sq u ≤ (B : ℤ) ^ 2) (hv : polyVecEll2Sq v ≤ (B : ℤ) ^ 2) :
    polyVecEll2Sq (u - v) ≤ ((2 * B : ℕ) : ℤ) ^ 2 := by
  calc polyVecEll2Sq (u - v)
      ≤ ∑ p : Fin n × Fin 64, (2 * u p ^ 2 + 2 * v p ^ 2) :=
        Finset.sum_le_sum fun p _ => by
          simp only [Pi.sub_apply]
          nlinarith [sq_nonneg (u p + v p)]
    _ = 2 * polyVecEll2Sq u + 2 * polyVecEll2Sq v := by
        simp only [polyVecEll2Sq, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * (B : ℤ) ^ 2 + 2 * (B : ℤ) ^ 2 := by linarith
    _ = ((2 * B : ℕ) : ℤ) ^ 2 := by push_cast; ring

private theorem ringMulVec_ell2Sq_le_of_bounds {n D V : ℕ} {c : Fin 64 → ℤ}
    {v : Fin n × Fin 64 → ℤ}
    (hc : (∑ k : Fin 64, |c k|) ≤ (D : ℤ)) (hv : polyVecEll2Sq v ≤ (V : ℤ) ^ 2) :
    polyVecEll2Sq (ringMulVec c v) ≤ ((D * V : ℕ) : ℤ) ^ 2 := by
  have hc0 : 0 ≤ ∑ k : Fin 64, |c k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcsq : (∑ k : Fin 64, |c k|) ^ 2 ≤ (D : ℤ) ^ 2 := pow_le_pow_left₀ hc0 hc 2
  calc polyVecEll2Sq (ringMulVec c v)
      ≤ (∑ k : Fin 64, |c k|) ^ 2 * polyVecEll2Sq v := ringMulVec_ell2Sq_le c v
    _ ≤ (D : ℤ) ^ 2 * (V : ℤ) ^ 2 :=
        mul_le_mul hcsq hv (polyVecEll2Sq_nonneg v) (sq_nonneg _)
    _ = ((D * V : ℕ) : ℤ) ^ 2 := by push_cast; ring

/-- Multi-limb integer squared `ℓ₂` recomposition bound: if `‖z^{(ℓ)}‖₂² ≤ B_ℓ²` for every limb,
then `‖∑ ℓ, b^ℓ z^{(ℓ)}‖₂² ≤ (∑ ℓ, b^ℓ B_ℓ)²`. -/
theorem multiLimb_polyVec_ell2Sq_le {n : ℕ} (b d : ℕ)
    (zLimb : Fin d → Fin n × Fin 64 → ℤ) (B : Fin d → ℕ)
    (hz : ∀ ℓ, polyVecEll2Sq (zLimb ℓ) ≤ (B ℓ : ℤ) ^ 2) :
    polyVecEll2Sq (recompZInt b zLimb) ≤ ((∑ ℓ : Fin d, b ^ ℓ.val * B ℓ : ℕ) : ℤ) ^ 2 := by
  let v (ℓ : Fin d) : EuclideanSpace ℝ (Fin n × Fin 64) :=
    WithLp.toLp 2 fun p => (zLimb ℓ p : ℝ)
  have hv (ℓ : Fin d) : ‖v ℓ‖ ≤ (B ℓ : ℝ) := by
    refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [v, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, polyVecEll2Sq,
      Int.cast_sum, Int.cast_pow, Int.cast_natCast] using
      (show ((polyVecEll2Sq (zLimb ℓ) : ℤ) : ℝ) ≤ ((B ℓ : ℤ) ^ 2 : ℝ) by exact_mod_cast hz ℓ)
  have htri : ‖∑ ℓ : Fin d, (b : ℝ) ^ ℓ.val • v ℓ‖ ≤ ∑ ℓ : Fin d, (b : ℝ) ^ ℓ.val * B ℓ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hv ℓ) (by positivity))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, v, Real.norm_eq_abs, sq_abs] at hsq
  have hR : ((polyVecEll2Sq (recompZInt b zLimb) : ℤ) : ℝ) ≤
      (((∑ ℓ : Fin d, b ^ ℓ.val * B ℓ : ℕ) : ℤ) ^ 2 : ℝ) := by
    simpa only [polyVecEll2Sq, recompZInt, Int.cast_sum, Int.cast_pow, Int.cast_mul,
      Int.cast_natCast, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using hsq
  exact_mod_cast hR

/-! ### 3. `ℓ₂` Module-SIS Solutions, Relaxed Openings, and Opening Helpers -/

/-- `ℓ₂`-norm Module-SIS solution predicate over `spec.Ring`: `u` is a nonzero kernel vector of `A`
admitting an integer lift `v` with `polyVecEll2Sq v ≤ B ^ 2`. -/
@[expose] def IsEll2MSISSolution (spec : SplittingRingSpec) {rows cols : ℕ} (B : ℕ)
    (A : Matrix (Fin rows) (Fin cols) spec.Ring) (u : Fin cols → spec.Ring) : Prop :=
  u ≠ 0 ∧ A *ᵥ u = 0 ∧ ∃ v : Fin cols × Fin 64 → ℤ,
    liftIntVec spec v = u ∧ polyVecEll2Sq v ≤ (B : ℤ) ^ 2

/-- Monotonicity of `IsEll2MSISSolution` in the `ℓ₂` bound `B`. -/
theorem IsEll2MSISSolution.mono {spec : SplittingRingSpec} {rows cols B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    {A : Matrix (Fin rows) (Fin cols) spec.Ring} {u : Fin cols → spec.Ring}
    (hs : IsEll2MSISSolution spec B₁ A u) : IsEll2MSISSolution spec B₂ A u := by
  rcases hs with ⟨hne, hker, v, hv, hbd⟩
  exact ⟨hne, hker, v, hv,
    hbd.trans (pow_le_pow_left₀ (Int.natCast_nonneg _) (by exact_mod_cast hB) 2)⟩

/-- Two distinct short openings of the same Ajtai commitment yield an `IsEll2MSISSolution` of `ℓ₂`
bound `2 * B`. -/
theorem shortOpening_collision_msis (spec : SplittingRingSpec) {rows cols B : ℕ}
    (M : Matrix (Fin rows) (Fin cols) spec.Ring) {v₁ v₂ : Fin cols × Fin 64 → ℤ}
    (hb₁ : polyVecEll2Sq v₁ ≤ (B : ℤ) ^ 2) (hb₂ : polyVecEll2Sq v₂ ≤ (B : ℤ) ^ 2)
    (heq : M *ᵥ liftIntVec spec v₁ = M *ᵥ liftIntVec spec v₂)
    (hne : liftIntVec spec v₁ ≠ liftIntVec spec v₂) :
    IsEll2MSISSolution spec (2 * B) M (liftIntVec spec (v₁ - v₂)) :=
  ⟨by rw [liftIntVec_sub]; exact sub_ne_zero.mpr hne,
   by rw [liftIntVec_sub, Matrix.mulVec_sub, heq, sub_self],
   v₁ - v₂, rfl, polyVecEll2Sq_sub_le hb₁ hb₂⟩

/-- A relaxed opening `(denom, num)` of a commitment `t = A *ᵥ (denom⁻¹ • num)` with a short
invertible denominator `denom : Fin 64 → ℤ` and short numerator `num : Fin n × Fin 64 → ℤ`. -/
structure RelaxedOpening (spec : SplittingRingSpec) (n : ℕ) where
  /-- Integer denominator polynomial (whose reduction in `spec.Ring` is a unit). -/
  denom : Fin 64 → ℤ
  /-- Integer numerator vector. -/
  num : Fin n × Fin 64 → ℤ
  /-- Proof that `denom` reduces to a unit in `spec.Ring`. -/
  isUnit_denom : IsUnit (spec.ofIntPoly denom)

/-- Normalized ring vector `denom⁻¹ • num` of a `RelaxedOpening`. -/
@[expose] noncomputable def RelaxedOpening.toVec {spec : SplittingRingSpec} {n : ℕ}
    (op : RelaxedOpening spec n) : Fin n → spec.Ring :=
  op.isUnit_denom.unit.inv • liftIntVec spec op.num

/-- Clearing the denominator: `denom • op.toVec = liftIntVec spec op.num`. -/
theorem RelaxedOpening.denom_smul_toVec {spec : SplittingRingSpec} {n : ℕ}
    (op : RelaxedOpening spec n) :
    spec.ofIntPoly op.denom • op.toVec = liftIntVec spec op.num := by
  have h1 : spec.ofIntPoly op.denom * op.isUnit_denom.unit.inv = 1 :=
    (congrArg (· * op.isUnit_denom.unit.inv) op.isUnit_denom.unit_spec.symm).trans
      op.isUnit_denom.unit.val_inv
  rw [RelaxedOpening.toVec, smul_smul, h1, one_smul]

/-- Validity of a `RelaxedOpening` for commitment `t` under matrix `A` with bounds `(D, V)`. -/
@[expose] def RelaxedOpening.Valid {spec : SplittingRingSpec} {κ n : ℕ}
    (A : Matrix (Fin κ) (Fin n) spec.Ring) (t : Fin κ → spec.Ring) (D V : ℕ)
    (op : RelaxedOpening spec n) : Prop :=
  (∑ k : Fin 64, |op.denom k|) ≤ (D : ℤ) ∧
  polyVecEll2Sq op.num ≤ (V : ℤ) ^ 2 ∧
  A *ᵥ liftIntVec spec op.num = spec.ofIntPoly op.denom • t

/-- Two `RelaxedOpening`s have the same normalized vector iff their cross-products agree. -/
theorem RelaxedOpening.toVec_eq_iff {spec : SplittingRingSpec} {n : ℕ}
    (op₁ op₂ : RelaxedOpening spec n) :
    op₁.toVec = op₂.toVec ↔
      spec.ofIntPoly op₂.denom • liftIntVec spec op₁.num =
        spec.ofIntPoly op₁.denom • liftIntVec spec op₂.num := by
  constructor
  · intro h
    rw [← op₁.denom_smul_toVec, ← op₂.denom_smul_toVec, h, smul_comm]
  · intro h
    have hi1 : op₁.isUnit_denom.unit.inv * spec.ofIntPoly op₁.denom = 1 :=
      (congrArg (op₁.isUnit_denom.unit.inv * ·) op₁.isUnit_denom.unit_spec.symm).trans
        op₁.isUnit_denom.unit.inv_val
    have hi2 : op₂.isUnit_denom.unit.inv * spec.ofIntPoly op₂.denom = 1 :=
      (congrArg (op₂.isUnit_denom.unit.inv * ·) op₂.isUnit_denom.unit_spec.symm).trans
        op₂.isUnit_denom.unit.inv_val
    have h1 := congrArg ((op₁.isUnit_denom.unit.inv * op₂.isUnit_denom.unit.inv) • ·) h
    rw [smul_smul, smul_smul, mul_assoc, hi2, mul_one, mul_right_comm, hi1, one_mul] at h1
    exact h1

/-- Explicit cross-multiplied Module-SIS vector from two disagreeing `RelaxedOpening`s. -/
@[expose] def relaxedCollisionVec {spec : SplittingRingSpec} {n : ℕ}
    (op₁ op₂ : RelaxedOpening spec n) : Fin n × Fin 64 → ℤ :=
  ringMulVec op₂.denom op₁.num - ringMulVec op₁.denom op₂.num

/-- Two valid `RelaxedOpening`s of the same `t` with distinct normalized vectors yield an explicit
`IsEll2MSISSolution` of `ℓ₂` bound `2 * (D * V)`. -/
theorem relaxedOpening_collision_msis {spec : SplittingRingSpec} {κ n D V : ℕ}
    (A : Matrix (Fin κ) (Fin n) spec.Ring) (t : Fin κ → spec.Ring)
    {op₁ op₂ : RelaxedOpening spec n}
    (h₁ : op₁.Valid A t D V) (h₂ : op₂.Valid A t D V)
    (hne : op₁.toVec ≠ op₂.toVec) :
    IsEll2MSISSolution spec (2 * (D * V)) A (liftIntVec spec (relaxedCollisionVec op₁ op₂)) := by
  rcases h₁ with ⟨hd₁, hv₁, heq₁⟩
  rcases h₂ with ⟨hd₂, hv₂, heq₂⟩
  exact shortOpening_collision_msis spec A
    (ringMulVec_ell2Sq_le_of_bounds hd₂ hv₁) (ringMulVec_ell2Sq_le_of_bounds hd₁ hv₂)
    (by rw [liftIntVec_ringMulVec, liftIntVec_ringMulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
        heq₁, heq₂, smul_comm])
    (by rw [liftIntVec_ringMulVec, liftIntVec_ringMulVec]
        exact fun hc => hne ((RelaxedOpening.toVec_eq_iff op₁ op₂).mpr hc))

/-- Per-limb `ℓ₂` norm-validity predicate for a `FoldedOpening`. -/
@[expose] def FoldedOpening.NormValid {spec : SplittingRingSpec} {r n : ℕ}
    {fp : LabradorFoldParams spec r} (bZ : Fin fp.dz → ℕ) (bT bGH : ℕ)
    (op : FoldedOpening n fp) : Prop :=
  (∀ ℓ : Fin fp.dz, polyVecEll2Sq (op.zLimbs ℓ) ≤ (bZ ℓ : ℤ) ^ 2) ∧
  polyVecEll2Sq op.tLimbs ≤ (bT : ℤ) ^ 2 ∧
  polyVecEll2Sq op.ghLimbs ≤ (bGH : ℤ) ^ 2

end Cslib.Crypto.Protocols.Labrador
