/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TwoCases.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.Fan
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Foundations.Analysis.InnerProductSpace.Basic
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.MatrixMultiplication
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Random
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Cube geometry, network endpoints, and unit-exponent convexity in the flat case

Geometric placements in `ℝ ^ k` for the flat-case lower bounds: cube points `u / 2`
(`Flat.cubePoint`), wire endpoints and balanced-set hubs (`Flat.endPoint`,
`Flat.exists_norm_eq_sum_dist_endPoint_le`), and Proposition E.9 (`Flat.exists_spectralPoint_cube`),
which yields a spectral point on facet centres of `[-1/2, 1/2] ^ k` whose scaled wire exponents
match distances and whose scaled unit exponent is at most `√k + δ`.

## Main definitions

* `Flat.boolSign`, `Flat.cubePoint`: sign-vector points `u / 2` of the cube `[-1/2, 1/2] ^ k`.
* `Flat.endPoint`: endpoint placement in `ℝ ^ k` for Proposition E.5.

## Main results

* `Flat.dist_cubePoint_neg`: opposite vertices of the cube are at distance `√k`.
* `Flat.dist_endPoint`, `Flat.exists_norm_eq_sum_dist_endPoint_le`: unit-length wires and balanced
  hub directions.
* `Flat.exists_spectralPoint_cube`: Proposition E.9.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Proposition E.5 (pp. 33–34), Proposition E.9 (p. 36); modules `Nc.CaseI.Cube`, `Nc.CaseI.Lower`,
  `Paper.Flat`, and `Paper.Convex`
-/

/-! ## Cube points `u / 2` -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

variable {k : ℕ}

/-- The sign `1` of `true` and `-1` of `false`. -/
@[expose] def boolSign (b : Bool) : SignType := if b then 1 else -1

/-- The point `u / 2` of `ℝ ^ k` for a sign vector `u`. -/
noncomputable def cubePoint (u : Fin k → SignType) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun x => ((u x : SignType) : ℝ) / 2

/-- The coordinates of `u / 2`. -/
@[simp] theorem cubePoint_apply (u : Fin k → SignType) (x : Fin k) :
    cubePoint u x = ((u x : SignType) : ℝ) / 2 := by
  rfl

/-- Opposite vertices of the cube are at distance `√k`. -/
theorem dist_cubePoint_neg (π : Fin k → Bool) :
    dist (cubePoint fun x => boolSign (π x)) (cubePoint fun x => -boolSign (π x)) = √k := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  have h (x : Fin k) :
      dist (cubePoint (fun x => boolSign (π x)) x) (cubePoint (fun x => -boolSign (π x)) x) ^ 2 =
        1 := by
    rw [cubePoint_apply, cubePoint_apply, Real.dist_eq]
    cases π x <;> norm_num [boolSign]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end Cslib.Circuits.Arithmetic.Separation.Flat

end

/-! ## Wire endpoints and balanced hubs -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

open Finset

variable {k : ℕ}

/-- The unit vector `(e_a - e_b) / √2`. -/
private noncomputable def unitDiff (a b : Fin k) : EuclideanSpace ℝ (Fin k) :=
  (√2)⁻¹ • (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)

private theorem unitDiff_swap (a b : Fin k) : unitDiff b a = -unitDiff a b := by
  rw [unitDiff, unitDiff, ← smul_neg, neg_sub]

private theorem norm_unitDiff {a b : Fin k} (h : a ≠ b) : ‖unitDiff a b‖ = 1 := by
  have h1 : ‖(EuclideanSpace.single a (1 : ℝ) - EuclideanSpace.single b 1 :
      EuclideanSpace ℝ (Fin k))‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, PiLp.norm_single, PiLp.norm_single, EuclideanSpace.inner_single_left]
    simp [h]
    norm_num
  rw [unitDiff, norm_smul, ← Real.sqrt_sq (norm_nonneg (_ - _)), h1, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact inv_mul_cancel₀ (by positivity)

private theorem inner_unitDiff (a b : Fin k) (v : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (unitDiff a b) v = (√2)⁻¹ * (v a - v b) := by
  rw [unitDiff, real_inner_smul_left, inner_sub_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left]
  simp

/-- The place of the end at `a` of the wire between the nodes `a` and `b`:
`(e_a - e_b) / (2 √2)`. -/
@[expose] noncomputable def endPoint (a b : Fin k) : EuclideanSpace ℝ (Fin k) :=
  (1 / 2 : ℝ) • (√2)⁻¹ • (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)

private theorem endPoint_eq (a b : Fin k) : endPoint a b = (1 / 2 : ℝ) • unitDiff a b := rfl

/-- The two ends of a wire are at distance one. -/
theorem dist_endPoint {a b : Fin k} (h : a ≠ b) : dist (endPoint a b) (endPoint b a) = 1 := by
  rw [endPoint_eq, endPoint_eq, unitDiff_swap a b, dist_eq_norm, smul_neg, sub_neg_eq_add,
    ← add_smul]
  norm_num
  exact norm_unitDiff h

/-- The direction of the hubs for the set `A`: `k - |A|` at the nodes of `A` and `-|A|` at the
others. -/
private noncomputable def hubDir (A : Finset (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun a => if a ∈ A then (k : ℝ) - A.card else -(A.card : ℝ)

private theorem hubDir_apply (A : Finset (Fin k)) (a : Fin k) :
    hubDir A a = if a ∈ A then (k : ℝ) - A.card else -(A.card : ℝ) := rfl

private theorem norm_hubDir_sq (A : Finset (Fin k)) :
    ‖hubDir A‖ ^ 2 = A.card * ((k : ℝ) - A.card) * k := by
  have h (a : Fin k) : ‖hubDir A a‖ ^ 2 =
      if a ∈ A then ((k : ℝ) - A.card) ^ 2 else (A.card : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, hubDir_apply]
    split_ifs <;> ring
  rw [EuclideanSpace.norm_sq_eq]
  simp only [h, Fintype.sum_ite_mem_const, Fintype.card_fin]
  ring

/-- The gain of the two hubs: the signed sum of the differences of `hubDir A`. -/
private theorem sum_sign_mul_hubDir_sub (A : Finset (Fin k)) :
    ∑ a, ∑ b, (if a ∈ A then (1 : ℝ) else -1) * (hubDir A a - hubDir A b) =
      2 * (A.card * ((k : ℝ) - A.card) * k) := by
  have h0 : ∑ b, hubDir A b = 0 := by
    simp only [hubDir_apply, Fintype.sum_ite_mem_const, Fintype.card_fin]
    ring
  have h (a : Fin k) : ∑ b, (if a ∈ A then (1 : ℝ) else -1) * (hubDir A a - hubDir A b) =
      if a ∈ A then k * ((k : ℝ) - A.card) else k * A.card := by
    rw [← mul_sum, sum_sub_distrib, h0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      hubDir_apply]
    split_ifs <;> ring
  simp only [h, Fintype.sum_ite_mem_const, Fintype.card_fin]
  ring

/-- **Two hubs for a balanced set** ([AnthropicVPVNP2026], proof of Proposition E.5). For a set
`A` of nodes with `k / 3 ≤ |A| ≤ 2 k / 3` there is a point `x` of norm `1 / (6 √k)` such that the
distances from the ends at the nodes of `A` to `x` and from the other ends to `-x` add up to at
most `k (k - 1) / 2 - k / 12`. -/
theorem exists_norm_eq_sum_dist_endPoint_le (hk : 1 ≤ k) (A : Finset (Fin k))
    (h1 : k ≤ 3 * A.card) (h2 : 3 * A.card ≤ 2 * k) :
    ∃ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 / (6 * √k) ∧
      ∑ a, ∑ b, (if a = b then 0 else dist (endPoint a b) (if a ∈ A then x else -x)) ≤
        (k : ℝ) * (k - 1) / 2 - k / 12 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs1 : (k : ℝ) ≤ 3 * A.card := by exact_mod_cast h1
  have hs2 : 3 * (A.card : ℝ) ≤ 2 * k := by exact_mod_cast h2
  set Q : ℝ := A.card * ((k : ℝ) - A.card) * k
  have hQk : 2 / 9 * (k : ℝ) ^ 3 ≤ Q := by
    have hpos := mul_nonneg hk0.le (mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2))
    linarith [show (k : ℝ) * ((3 * (A.card : ℝ) - k) * (2 * k - 3 * A.card)) =
      9 * Q - 2 * (k : ℝ) ^ 3 by dsimp only [Q]; ring]
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQk
  set η : ℝ := 1 / (6 * √k)
  have hη0 : 0 < η := by positivity
  have hηsq : η ^ 2 = 1 / (36 * k) := by
    dsimp only [η]; rw [div_pow, mul_pow, Real.sq_sqrt hk0.le]; norm_num
  have hnormv : ‖hubDir A‖ = √Q := by
    dsimp only [Q]; rw [← norm_hubDir_sq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm : ‖(η / √Q) • hubDir A‖ = η := by
    rw [norm_smul, hnormv, Real.norm_of_nonneg (by positivity)]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.2 hQ0).ne'
  refine ⟨(η / √Q) • hubDir A, hnorm, ?_⟩
  -- every end pays at most its wire, plus `η ^ 2`, minus its gain in the direction of the hubs
  have hterm (a b : Fin k) : (if a = b then 0 else dist (endPoint a b)
      (if a ∈ A then (η / √Q) • hubDir A else -((η / √Q) • hubDir A))) ≤
      (1 / 2 + η ^ 2 - if a = b then 1 / 2 + η ^ 2 else 0) - η / √Q * (√2)⁻¹ *
        ((if a ∈ A then (1 : ℝ) else -1) * (hubDir A a - hubDir A b)) := by
    by_cases hab : a = b
    · simp [hab]
    · rw [ite_eq_right hab, ite_eq_right hab, sub_zero, endPoint_eq]
      refine (dist_half_smul_le (norm_unitDiff hab) _).trans (le_of_eq ?_)
      split_ifs <;>
        simp only [inner_neg_right, real_inner_smul_right, inner_unitDiff, norm_neg, hnorm] <;> ring
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => hterm a b).trans ?_
  have hsum : ∑ a, ∑ b, η / √Q * (√2)⁻¹ *
      ((if a ∈ A then (1 : ℝ) else -1) * (hubDir A a - hubDir A b)) =
      η / √Q * (√2)⁻¹ * (2 * Q) := by
    rw [show 2 * Q = _ from (sum_sign_mul_hubDir_sub A).symm, mul_sum]
    exact sum_congr rfl fun a _ => by rw [mul_sum]
  simp only [sum_sub_distrib, hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ite_true]
  -- the gain is at least `k / 9`
  have hgain : k / 9 ≤ η / √Q * (√2)⁻¹ * (2 * Q) := by
    have e1 : η / √Q * (√2)⁻¹ * (2 * Q) = η * √(2 * Q) := by
      rw [Real.sqrt_mul (by norm_num) Q]
      calc η / √Q * (√2)⁻¹ * (2 * Q)
          = η * (√2 * √2 * (√2)⁻¹) * (√Q * √Q / √Q) := by
            rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt hQ0.le]; ring
        _ = η * (√2 * √Q) := by
            rw [mul_inv_cancel_right₀ (Real.sqrt_ne_zero'.mpr (by norm_num)),
              mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hQ0).ne', mul_assoc]
    have e2 : 2 / 3 * k * √k ≤ √(2 * Q) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hk0.le]
      linarith [show (2 / 3 * (k : ℝ)) ^ 2 * k = 4 / 9 * (k : ℝ) ^ 3 by ring]
    rw [e1]
    calc (k : ℝ) / 9 = η * (2 / 3 * k * √k) := by
          have : √(k : ℝ) ≠ 0 := by positivity
          dsimp only [η]; field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left e2 hη0.le
  have hloss : (k : ℝ) * (k - 1) * η ^ 2 ≤ k / 36 := by
    rw [hηsq, show (k : ℝ) * (k - 1) * (1 / (36 * k)) = (k - 1) / 36 by field_simp]
    linarith
  linarith

end Cslib.Circuits.Arithmetic.Separation.Flat

end

/-! ## Unit-exponent convexity on facet centres -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

open Finset Cslib.PartyTensor Cslib.Circuits.Arithmetic.Separation.TwoCases

variable {K : Type} [Field K]

section Mix

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- A power of two below the geometric mean of two powers of two. -/
private theorem le_mean_of_two_rpow_le {r s t : ℝ}
    (h : (2 : ℝ) ^ r ≤ ∏ l : Fin 2, ((2 : ℝ) ^ (![s, t] l)) ^ (1 / 2 : ℝ)) : r ≤ (s + t) / 2 := by
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two] at h
  linarith [(Real.rpow_le_rpow_left_iff one_lt_two).1 h]

/-- A spectral point `F` over `V` extends to `F'` with a new party for every element of `A`,
placed half at `a` and half at `b`. The wire exponents and the unit exponent at `m` stay; the wire
exponents of the new parties and their unit exponent are at most the means for `F`. -/
private theorem exists_mix (F : SpectralPoint K V) (a b m : A → V) :
    ∃ F' : SpectralPoint K (V ⊕ A),
      (∀ p p', F'.wireExponent (Sum.inl p) (Sum.inl p') = F.wireExponent p p') ∧
      F'.unitExponent (Sum.inl ∘ m) = F.unitExponent m ∧
      (∀ x y, F'.wireExponent x y ≤ (F.wireExponent (Sum.elim id a x) (Sum.elim id a y) +
        F.wireExponent (Sum.elim id b x) (Sum.elim id b y)) / 2) ∧
      F'.unitExponent Sum.inr ≤ (F.unitExponent a + F.unitExponent b) / 2 := by
  obtain ⟨F', hle, hd, he, hC⟩ := F.exists_extend_keep (fun _ : Fin 2 => (1 / 2 : ℝ))
    (fun _ => by norm_num) (by norm_num) ![a, b] (push m (unit K A 2))
    (lt_of_lt_of_le one_pos (F.toUpperFunctional.one_le_unit m (by norm_num)))
  refine ⟨F', he, ?_, fun x y => (hd x y).trans_eq ?_, ?_⟩
  · simp only [SpectralPoint.unitExponent, ← F'.congr (antisymmRel_push_push Sum.inl m _), hC]
  · simp [Fin.sum_univ_two]; ring
  · have h := hle (push Sum.inr (unit K A 2))
    rw [F'.apply_push_unit_two] at h
    refine le_mean_of_two_rpow_le (h.trans_eq (Finset.prod_congr rfl fun l _ => ?_))
    rw [F.congr (antisymmRel_push_push _ _ _), F.apply_push_unit_two]
    fin_cases l <;> rfl

end Mix

section Midpoints

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- If `v` is a midpoint of `x` and `y` for a price `w` and `z` is at most `w x y / 2 + δ` from
`x` and from `y`, then `w z v ^ 2 ≤ w x y δ + δ ^ 2`, by the curvature bound (Theorem C.1). -/
private theorem sq_dist_midpoint_le {Y : Type} {w : Y → Y → ℝ} (hw : IsPrice K w) {x y v z : Y}
    {δ : ℝ} (hx : w x v ≤ w x y / 2) (hy : w y v ≤ w x y / 2) (hzx : w z x ≤ w x y / 2 + δ)
    (hzy : w z y ≤ w x y / 2 + δ) : w z v ^ 2 ≤ w x y * δ + δ ^ 2 := by
  nlinarith [Curvature.isPrice_sq_le_of_mid hw x y v z hx hy (by ring),
    pow_le_pow_left₀ (hw.nonneg z x) hzx 2, pow_le_pow_left₀ (hw.nonneg z y) hzy 2]

/-- If, for the scaled wire exponents `c d_F`, every `m v` is a midpoint of `a v` and `b v` up to
`δ`, then the scaled unit exponent at `m` is at most the mean of those at `a` and `b`, up to the
sum of the numbers `√(c d_F(a v, b v) δ + δ ^ 2)`. -/
private theorem unitExponent_le_mean_add (F : SpectralPoint K V) {c : ℝ} (hc : 0 ≤ c)
    (a b m : A → V) {δ : ℝ}
    (ha : ∀ v, c * F.wireExponent (m v) (a v) ≤ c * F.wireExponent (a v) (b v) / 2 + δ)
    (hb : ∀ v, c * F.wireExponent (m v) (b v) ≤ c * F.wireExponent (a v) (b v) / 2 + δ) :
    c * F.unitExponent m ≤ (c * F.unitExponent a + c * F.unitExponent b) / 2 +
      ∑ v, √(c * F.wireExponent (a v) (b v) * δ + δ ^ 2) := by
  obtain ⟨F', he, hm, hd, hg⟩ := exists_mix F a b m
  have hw : IsPrice K fun x y => c * F'.wireExponent x y := (isPrice_wireExponent F').smul hc
  -- the new party `v` is close to `m v`
  have hclose (v : A) : c * F'.wireExponent (Sum.inl (m v)) (Sum.inr v) ≤
      √(c * F.wireExponent (a v) (b v) * δ + δ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h := sq_dist_midpoint_le hw (x := Sum.inl (a v)) (y := Sum.inl (b v)) (v := Sum.inr v)
      (z := Sum.inl (m v)) (δ := δ) ?_ ?_
      (by simpa only [he] using ha v) (by simpa only [he] using hb v)
    · simpa only [he] using h
    · have := mul_le_mul_of_nonneg_left (hd (Sum.inl (a v)) (Sum.inr v)) hc
      simp only [Sum.elim_inl, Sum.elim_inr, id, F.wireExponent_self, he] at this ⊢; linarith
    · have := mul_le_mul_of_nonneg_left (hd (Sum.inl (b v)) (Sum.inr v)) hc
      simp only [Sum.elim_inl, Sum.elim_inr, id, F.wireExponent_self,
        F.wireExponent_comm (b v) (a v), he] at this ⊢
      linarith
  calc c * F.unitExponent m
      ≤ c * (F'.unitExponent Sum.inr + ∑ v, F'.wireExponent ((Sum.inl ∘ m) v) (Sum.inr v)) :=
        mul_le_mul_of_nonneg_left (hm ▸ F'.unitExponent_le_move (Sum.inl ∘ m) Sum.inr) hc
    _ = c * F'.unitExponent Sum.inr + ∑ v, c * F'.wireExponent (Sum.inl (m v)) (Sum.inr v) := by
        rw [mul_add, Finset.mul_sum]; rfl
    _ ≤ c * ((F.unitExponent a + F.unitExponent b) / 2) +
          ∑ v, √(c * F.wireExponent (a v) (b v) * δ + δ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hg hc) (Finset.sum_le_sum fun v _ => hclose v)
    _ = _ := by ring

variable (K) (A) in
/-- Let `w` be a function on the pairs of a finite set `V`. For every `ε > 0` there is `δ > 0`
such that for a spectral point `F` and a scale `c ≥ 0` with `c d_F` within `δ` of `w`, and maps
`a`, `b`, `m` with every `m v` a midpoint of `a v` and `b v` for `w`, the scaled unit exponent at
`m` is at most the mean of those at `a` and `b`, plus `ε`. -/
private theorem unitExponent_convex (w : V → V → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (F : SpectralPoint K V) (c : ℝ), 0 ≤ c →
      (∀ u v, |w u v - c * F.wireExponent u v| < δ) → ∀ a b m : A → V,
        (∀ v, w (m v) (a v) ≤ w (a v) (b v) / 2) → (∀ v, w (m v) (b v) ≤ w (a v) (b v) / 2) →
          c * F.unitExponent m ≤ (c * F.unitExponent a + c * F.unitExponent b) / 2 + ε := by
  set R : ℝ := ∑ u, ∑ v, |w u v|
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => abs_nonneg _
  have hwR (u v : V) : w u v ≤ R :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun v => |w u v|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ v)).trans (Finset.single_le_sum (f := fun u => ∑ v, |w u v|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)))
  set n : ℝ := (Fintype.card A : ℝ) with hn
  have hden : 0 < (n ^ 2 + 1) * (2 * R + 4) := by positivity
  set δ : ℝ := min 1 (ε ^ 2 / ((n ^ 2 + 1) * (2 * R + 4)))
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨δ, hδ0, fun F c hc hF a b m ha hb => ?_⟩
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * ((n ^ 2 + 1) * (2 * R + 4)) ≤ ε ^ 2 := (le_div_iff₀ hden).1 (min_le_right _ _)
  have key := unitExponent_le_mean_add F hc a b m (δ := 3 / 2 * δ)
    (fun v => by
      linarith [(abs_lt.1 (hF (m v) (a v))).1, (abs_lt.1 (hF (a v) (b v))).2, ha v])
    (fun v => by
      linarith [(abs_lt.1 (hF (m v) (b v))).1, (abs_lt.1 (hF (a v) (b v))).2, hb v])
  refine key.trans (add_le_add le_rfl ?_)
  have hterm (v : A) : √(c * F.wireExponent (a v) (b v) * (3 / 2 * δ) + (3 / 2 * δ) ^ 2) ≤
      √(δ * (2 * R + 4)) :=
    Real.sqrt_le_sqrt (by nlinarith [(abs_lt.1 (hF (a v) (b v))).1, hwR (a v) (b v)])
  refine (Finset.sum_le_sum fun v _ => hterm v).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
  refine (Real.le_sqrt_of_sq_le ?_).trans (Real.sqrt_sq hε.le).le
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [mul_nonneg hδ0.le (by positivity : 0 ≤ 2 * R + 4)]

variable (K) in
/-- **Lemma E.8.** For a finite `V ⊆ ℝⁿ`, maps `a`, `b`, `m` from `I` to `V` with every
`m i` the midpoint of `a i` and `b i`, and `ε > 0`, there is `δ > 0` such that for every spectral
point `F` on `V` and `c ≥ 0` with `|c d_F(x, y) - ‖x - y‖| < δ` on `V`, the scaled unit exponent
at `m` is at most the mean of those at `a` and at `b`, plus `ε`. -/
private theorem unitExponent_midpoint_le {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (I : Type) [Fintype I] [DecidableEq I] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (F : SpectralPoint K V) (c : ℝ), 0 ≤ c →
      (∀ x y : V, |c * F.wireExponent x y - dist x y| < δ) → ∀ a b m : I → V,
        (∀ i, (m i : EuclideanSpace ℝ (Fin n)) = midpoint ℝ (a i).val (b i).val) →
          c * F.unitExponent m ≤ 1 / 2 * (c * F.unitExponent a) + 1 / 2 * (c * F.unitExponent b) +
            ε := by
  classical
  obtain ⟨δ, hδ, h⟩ := unitExponent_convex K I (fun x y : V => dist x y) hε
  refine ⟨δ, hδ, fun F c hc hd a b m hm => ?_⟩
  linarith [h F c hc (fun x y => (abs_sub_comm (dist x y) _).trans_lt (hd x y)) a b m
    (fun i => le_of_eq (by simp only [Subtype.dist_eq, hm, dist_midpoint_left, Real.norm_ofNat,
      div_eq_inv_mul]))
    (fun i => le_of_eq (by simp only [Subtype.dist_eq, hm, dist_midpoint_right, Real.norm_ofNat,
      div_eq_inv_mul]))]

end Midpoints

section Cube

/-- The sign vectors `α_χ` of the proof of Proposition E.9 at level `j`: the centre `±½ e_d`
(the sign `s`) stays where it is if `d < j`, and otherwise goes to `±½ χ_d (0, …, 0, χ)` with `j`
zeros. -/
private def cubeSign {k : ℕ} (j : ℕ) (χ : Fin k → Bool) (d : Fin k) (s : Bool) : Fin k → SignType :=
  fun x => if d.val < j then (if x = d then boolSign s else 0) else
    (if x.val < j then 0 else boolSign s * boolSign (χ d) * boolSign (χ x))

/-- At level `0` the image lies on a main diagonal of the cube. -/
private theorem cubeSign_zero {k : ℕ} (χ : Fin k → Bool) (d : Fin k) (s : Bool) :
    cubeSign 0 χ d s = (fun x => boolSign (χ x)) ∨ cubeSign 0 χ d s = fun x => -boolSign (χ x) := by
  have h : boolSign s * boolSign (χ d) = 1 ∨ boolSign s * boolSign (χ d) = -1 := by
    cases s <;> cases χ d <;> decide
  exact h.imp (fun h => funext fun x => by simp [cubeSign, h]) fun h =>
    funext fun x => by simp [cubeSign, h]

/-- At level `k` every centre stays where it is. -/
private theorem cubePoint_cubeSign_top {k : ℕ} (χ : Fin k → Bool) (d : Fin k) (s : Bool) :
    cubePoint (cubeSign k χ d s) =
      (if s then (1 / 2 : ℝ) else -(1 / 2)) • EuclideanSpace.single d (1 : ℝ) := by
  ext x
  rw [cubePoint_apply]
  by_cases hx : x = d <;> cases s <;> simp [cubeSign, boolSign, hx, neg_div]

/-- At level `j + 1` the point is the midpoint of the two points of level `j` for the two values
of `χ` at `j`. -/
private theorem cubePoint_cubeSign_succ {k j : ℕ} (hj : j < k) (χ : Fin k → Bool) (d : Fin k)
    (s : Bool) :
    cubePoint (cubeSign (j + 1) χ d s) =
      midpoint ℝ (cubePoint (cubeSign j (Function.update χ ⟨j, hj⟩ true) d s))
        (cubePoint (cubeSign j (Function.update χ ⟨j, hj⟩ false) d s)) := by
  have key (x : Fin k) : ((cubeSign (j + 1) χ d s x : SignType) : ℝ) =
      (((cubeSign j (Function.update χ ⟨j, hj⟩ true) d s x : SignType) : ℝ) +
        ((cubeSign j (Function.update χ ⟨j, hj⟩ false) d s x : SignType) : ℝ)) / 2 := by
    unfold cubeSign
    by_cases h1 : d.val < j
    · simp [h1, h1.trans (Nat.lt_succ_self j)]
    · rcases eq_or_ne d ⟨j, hj⟩ with rfl | h2
      · rcases eq_or_ne x ⟨j, hj⟩ with rfl | h4
        · cases s <;> simp [boolSign]
        · by_cases h3 : x.val < j <;> cases s <;> cases hχ : χ x <;> simp [h3, h4, hχ, boolSign]
      · have h2' : ¬ d.val < j + 1 := fun h => h2 (Fin.ext (show d.val = j by omega))
        rcases eq_or_ne x ⟨j, hj⟩ with rfl | h4
        · cases s <;> cases χ d <;> simp [h1, h2, h2', boolSign]
        · have h4' : x.val < j + 1 ↔ x.val < j :=
            ⟨fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) fun e => h4 (Fin.ext e),
              Nat.lt_succ_of_lt⟩
          by_cases h3 : x.val < j <;> simp [h1, h2, h2', h3, h4, h4']
  ext x
  rw [midpoint_eq_smul_add]
  simp only [PiLp.smul_apply, PiLp.add_apply, cubePoint_apply, smul_eq_mul, key, invOf_eq_inv]
  ring

/-- **Proposition E.9.** In the flat case, let `V ⊆ ℝᵏ` be finite and `P ⊆ V` a nonempty set
of centres `±½ e_d` of facets of the cube. For every `ε > 0` there are a spectral point `F` on `V`
and `c ≥ 0` with `|c d_F(x, y) - ‖x - y‖| < ε` on `V` and `c · g(P) ≤ √k + ε`, where `g(P)` is the
unit exponent at `P`. -/
theorem exists_spectralPoint_cube (hK : FlatCase K) {k : ℕ} (V : Finset (EuclideanSpace ℝ (Fin k)))
    (P : Finset (EuclideanSpace ℝ (Fin k))) (hPV : P ⊆ V) (hP : P.Nonempty)
    (hc : ∀ x ∈ P, ∃ (j : Fin k) (b : Bool),
      x = (if b then (1 / 2 : ℝ) else -(1 / 2)) • EuclideanSpace.single j 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : SpectralPoint K V) (c : ℝ), 0 ≤ c ∧
      (∀ x y : V, |c * F.wireExponent x y - dist x y| < ε) ∧
      c * F.unitExponent (fun x : P => (⟨x.val, hPV x.property⟩ : V)) ≤ √k + ε := by
  classical
  have : Nonempty P := hP.coe_sort
  have hk : 0 < k := (hc hP.choose hP.choose_spec).choose.pos
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  choose j b hjb using fun x : P => hc x.val x.property
  -- add the points `½ u` of the cube
  let V' : Finset (EuclideanSpace ℝ (Fin k)) := V ∪ univ.image cubePoint
  let incl : V → V' := fun x => ⟨x.val, mem_union_left _ x.property⟩
  let pt : (Fin k → SignType) → V' :=
    fun u => ⟨cubePoint u, mem_union_right _ (mem_image_of_mem _ (mem_univ u))⟩
  obtain ⟨δ, hδ, hconv⟩ := unitExponent_midpoint_le K V' P (show 0 < ε / (2 * k) by positivity)
  obtain ⟨F, c, hc0, hF⟩ := (hK k V' fun x => x.val).exists_spectralPoint id
    (show 0 < min δ (ε / 2) by positivity)
  have hF' (x y : V') : |c * F.wireExponent x y - dist x y| < min δ (ε / 2) := by
    simpa only [abs_sub_comm, Subtype.dist_eq, id_eq] using hF x y
  let α : ℕ → (Fin k → Bool) → P → V' := fun i χ x => pt (cubeSign i χ (j x) (b x))
  have hlevel : ∀ i ≤ k, ∀ χ, c * F.unitExponent (α i χ) ≤ √k + ε / 2 + i * (ε / (2 * k)) := by
    intro i hi χ
    induction i generalizing χ with
    | zero =>
      have h1 := F.unitExponent_le_of_two (α 0 χ) (pt fun x => boolSign (χ x))
        (pt fun x => -boolSign (χ x)) fun x =>
          (cubeSign_zero χ (j x) (b x)).imp (congrArg pt) (congrArg pt)
      have h2 := (abs_lt.1 (hF' (pt fun x => boolSign (χ x)) (pt fun x => -boolSign (χ x)))).2
      rw [Subtype.dist_eq, dist_cubePoint_neg] at h2
      simp only [Nat.cast_zero, zero_mul, add_zero]
      linarith [mul_le_mul_of_nonneg_left h1 hc0, min_le_right δ (ε / 2)]
    | succ i ih =>
      have h1 := hconv F c hc0 (fun x y => (hF' x y).trans_le (min_le_left _ _))
        (α i (Function.update χ ⟨i, hi⟩ true)) (α i (Function.update χ ⟨i, hi⟩ false))
        (α (i + 1) χ) fun x => cubePoint_cubeSign_succ hi χ (j x) (b x)
      push_cast
      linarith [ih (Nat.le_of_succ_le hi) (Function.update χ ⟨i, hi⟩ true),
        ih (Nat.le_of_succ_le hi) (Function.update χ ⟨i, hi⟩ false)]
  refine ⟨F.pull incl, c, hc0, fun x y => ?_, ?_⟩
  · rw [F.pull_wireExponent, Subtype.dist_eq]
    exact (hF' (incl x) (incl y)).trans_le ((min_le_right _ _).trans (by linarith))
  · have e : incl ∘ (fun x : P => (⟨x.val, hPV x.property⟩ : V)) = α k fun _ => true :=
      funext fun x => Subtype.ext ((hjb x).trans (cubePoint_cubeSign_top _ _ _).symm)
    rw [F.pull_unitExponent, e]
    exact (hlevel k le_rfl _).trans_eq (by field_simp; ring)

end Cube

end Cslib.Circuits.Arithmetic.Separation.Flat

end
