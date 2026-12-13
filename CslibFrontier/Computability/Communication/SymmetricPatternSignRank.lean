/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.PatternMatrix
public import CslibFrontier.Computability.Communication.SignRank
public import CslibFrontier.Computability.Communication.SymmetricPatternSignRank.BinomialDual
public import CslibFrontier.Computability.Communication.SymmetricPatternSignRank.Bounds
public import CslibFrontier.Computability.Communication.SymmetricPatternSignRank.ModCount
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

import CslibFrontier.Computability.Communication.Forster
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric pattern-matrix sign-rank, `MOD_m`, Gordan PTF duality, and two-sided corrupted Forster

This module develops closed-form smooth duals and
sign-rank bounds for symmetric pattern matrices after [Sherstov][Sherstov2011PatternMatrix] and
[Forster][Forster2002], together with Gordan–Hahn–Banach polynomial threshold duality and
rectangular two-sided sparse-corruption Forster rigidity:

1. **Closed-form smooth binomial dual (`symBinomialDual`):** For any symmetric Boolean profile
   `D : Fin (n + 1) → Bool` with `S = profileSignChanges D` sign transitions, `symBinomialDual D`
   agrees strictly in sign with `z ↦ D (weight z)` everywhere on `{0, 1}^n`, vanishes on all
   Fourier characters of degree `< S` (`symBinomialDual_sign_and_orth`), and has worst-case
   pointwise dynamic range at most `4 ^ (n - S) * n.choose S` (`symBinomialDual_dynamic_range_le`).
2. **Symmetric pattern sign-rank bounds and span localization:** Combining `symBinomialDual` with
   smooth-dual pattern-matrix lifting (`signRank_patternFun_ge_of_smooth_dual`) proves
   `√(k ^ S) / (4 ^ (n - S) * n.choose S) ≤ signRank (patternFun n k f)`
   (`signRank_patternFun_symmetric_ge`), refines the denominator to `4 ^ (L - S) * L.choose S`
   whenever all sign changes lie in `[a, a + L)` (`signRank_patternFun_symmetric_span_ge`), and
   proves the degree-`S` multilinear sign-representation upper bound
   `signRank (patternFun n k f) ≤ ∑ j ∈ range (S + 1), (n * k).choose j`
   (`signRank_patternFun_symmetric_le`). Specializing span localization to `L = S = 2` gives the
   constant-`1` lower bound `k ≤ signRank` for `Exactly-t` (`signRank_patternFun_exactlyT_ge`), and
   specializing to modular Hamming-weight predicates `modCountBool m n` gives exponential sign-rank
   lower bounds for `MOD_3` at block length `k = 64`
   (`two_pow_le_signRank_patternFun_modCountThree`) and for all moduli `m ≥ 3` (including composite
   moduli such as `m = 6`) at `k = 256 ^ m` (`two_pow_le_signRank_patternFun_modCount`).
3. **Gordan–Hahn–Banach PTF duality (`not_isPTFOn_iff_exists_nonneg_orthogonal_dual`):** Exact
   equivalence between `¬ IsPTFOn T f` [O'Donnell, Definition 5.4][ODonnell2014] and existence of
   an `ℓ¹`-normalized dual `ψ` agreeing weakly in sign with `f` (`0 ≤ signVal (f z) * ψ z`) and
   orthogonal to every `S ∈ T`.
4. **Rectangular two-sided `(tr, tc)`-sparse corrupted Forster rigidity:** Built on
   `Cslib.Communication.mul_sqrt_card_mul_card_le_mul_signRank` (`Forster.lean`), handles
   arbitrary rectangular real witness matrices `W : Matrix α β ℝ` with off-`Bad` margin `≥ 1`,
   on-`Bad` magnitude `≤ ρ`, and two-sided `(tr, tc)` degree bounds
   (`signRank_ge_of_twoSided_corrupted_witness`), and instantiates it on smooth-dual pattern
   matrices (`signRank_patternFun_twoSided_corrupted_ge`).

## Main definitions

* `Cslib.Communication.profileSignChanges`: computable count of sign transitions of
  `D : Fin (n + 1) → Bool`.
* `Cslib.Communication.modCountBool`: computable modular Hamming-weight predicate `MOD_m`.
* `Cslib.Communication.symBinomialDual`: closed-form smooth orthogonalizing dual for symmetric
  Boolean functions on `Fin n → Bool`.

## Main results

* `Cslib.Communication.symBinomialDual_sign_and_orth`,
  `Cslib.Communication.symBinomialDual_dynamic_range_le`: strict sign agreement, degree-`< S`
  Fourier orthogonality, and `4 ^ (n - S) * n.choose S` dynamic-range bound for `symBinomialDual`.
* `Cslib.Communication.signRank_patternFun_symmetric_ge`,
  `Cslib.Communication.signRank_patternFun_symmetric_span_ge`,
  `Cslib.Communication.signRank_patternFun_symmetric_le`: symmetric pattern-matrix sign-rank lower,
  span-localized lower, and polynomial-threshold upper bounds.
* `Cslib.Communication.signRank_patternFun_exactlyT_ge`,
  `Cslib.Communication.two_pow_le_signRank_patternFun_modCountThree`,
  `Cslib.Communication.two_pow_le_signRank_patternFun_modCount`: zero-loss `Exactly-t` and
  exponential `MOD_3` / all-modulus `MOD_m` (`m ≥ 3`) pattern sign-rank lower bounds.
* `Cslib.Communication.not_isPTFOn_iff_exists_nonneg_orthogonal_dual`: Gordan–Hahn–Banach PTF
  duality over an arbitrary spectrum `T`.
* `Cslib.Communication.signRank_ge_of_twoSided_corrupted_witness`,
  `Cslib.Communication.signRank_patternFun_twoSided_corrupted_ge`: rectangular two-sided
  `(tr, tc)`-sparse corrupted Forster theorem and pattern-matrix instantiation.

## References

* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [A. A. Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix]
-/

public section

namespace Cslib.Communication

open Finset Matrix Cslib Cslib.BitString
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### Gordan–Hahn–Banach PTF duality -/

/-- Gordan–Hahn–Banach PTF duality: `f` is not a polynomial threshold function over `T` iff there
exists an `ℓ¹`-normalized dual `ψ` agreeing weakly in sign with `f` and orthogonal to `T`. -/
theorem not_isPTFOn_iff_exists_nonneg_orthogonal_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset (Finset ι)) (f : (ι → Bool) → Bool) :
    ¬ IsPTFOn T f ↔ ∃ ψ : (ι → Bool) → ℝ,
      ∑ z, |ψ z| = 1 ∧ (∀ z, 0 ≤ signVal (f z) * ψ z) ∧
      ∀ S ∈ T, fourierCoeff ψ S = 0 := by
  classical
  constructor
  · intro hnot
    let E := (ι → Bool) → ℝ
    let FT := ↥T → ℝ
    let Hsum : Set E := {w : E | ∑ z, w z = 1}
    let Bbox : Set E := Set.pi Set.univ fun _ : ι → Bool => Set.Icc (0 : ℝ) 1
    let S₀ : Set E := Hsum ∩ Bbox
    have hH_closed : IsClosed Hsum := isClosed_eq (by fun_prop) continuous_const
    have hB_compact : IsCompact Bbox := isCompact_univ_pi fun _ => isCompact_Icc
    have hS₀_compact : IsCompact S₀ := hB_compact.inter_left hH_closed
    have hH_conv : Convex ℝ Hsum := by
      intro w₁ hw₁ w₂ hw₂ a b _ _ hab
      change ∑ z, w₁ z = 1 at hw₁
      change ∑ z, w₂ z = 1 at hw₂
      change ∑ z, (a * w₁ z + b * w₂ z) = 1
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw₁, hw₂, mul_one, mul_one, hab]
    have hS₀_conv : Convex ℝ S₀ := hH_conv.inter (convex_pi fun _ _ => convex_Icc 0 1)
    let Φ : E →ₗ[ℝ] FT :=
      { toFun := fun w S => fourierCoeff (fun z => signVal (f z) * w z) S.val
        map_add' := fun w₁ w₂ => funext fun S => by
          have h : (fun z => signVal (f z) * (w₁ + w₂) z) =
              fun z => signVal (f z) * w₁ z + signVal (f z) * w₂ z := funext fun _ =>
            mul_add _ _ _
          rw [h, fourierCoeff_add, Pi.add_apply]
        map_smul' := fun c w => funext fun S => by
          have h : (fun z => signVal (f z) * (c • w) z) =
              fun z => c * (signVal (f z) * w z) := funext fun z => by
            change signVal (f z) * (c * w z) = c * (signVal (f z) * w z)
            ring
          rw [h, fourierCoeff_const_mul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul] }
    have hΦ_cont : Continuous Φ := by
      refine continuous_pi fun S => ?_
      change Continuous fun w : E => fourierCoeff (fun z => signVal (f z) * w z) S.val
      simp only [fourierCoeff_eq_sum]
      fun_prop
    let K : Set FT := Φ '' S₀
    have hK_conv : Convex ℝ K := hS₀_conv.linear_image Φ
    have hK_closed : IsClosed K := (hS₀_compact.image hΦ_cont).isClosed
    by_cases h0 : (0 : FT) ∈ K
    · obtain ⟨w, ⟨hw_sum, hw_box⟩, hw0⟩ := h0
      change ∑ z, w z = 1 at hw_sum
      let ψ : E := fun z => signVal (f z) * w z
      have hw_nn : ∀ z, 0 ≤ w z := fun z => (hw_box z (Set.mem_univ z)).1
      refine ⟨ψ, ?_, ?_, ?_⟩
      · have habs : ∀ z, |ψ z| = w z := fun z => by
          dsimp only [ψ]
          rw [abs_mul, abs_signVal, one_mul, abs_of_nonneg (hw_nn z)]
        simpa only [habs] using hw_sum
      · intro z
        dsimp only [ψ]
        rw [← mul_assoc, signVal_mul_self, one_mul]
        exact hw_nn z
      · intro S hS
        exact congrFun hw0 ⟨S, hS⟩
    · exfalso
      obtain ⟨L, u, hu0, huK⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed h0
      rw [map_zero] at hu0
      let c : ↥T → ℝ := fun S => L (Pi.single S 1)
      have hL_eq : ∀ y : FT, L y = ∑ S : ↥T, c S * y S := by
        intro y
        have hy : y = ∑ S : ↥T, y S • Pi.single S (1 : ℝ) := by
          funext S
          rw [Finset.sum_apply]
          simp [Pi.single_apply]
        conv_lhs => rw [hy]
        rw [map_sum]
        refine sum_congr rfl fun S _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      let p : E := fun x => ∑ S : ↥T, c S * chi ℝ S.val x
      apply hnot
      refine ⟨p, ?_, ?_⟩
      · intro U hU
        dsimp only [p]
        rw [fourierCoeff_sum_mul]
        refine sum_eq_zero fun S _ => ?_
        have hne : S.val ≠ U := fun heq => hU (heq ▸ S.property)
        rw [fourierCoeff_chi, ite_eq_right hne, mul_zero]
      · intro z
        let wz : E := Pi.single z 1
        have hwz_mem : wz ∈ S₀ := by
          refine ⟨?_, fun y _ => ?_⟩
          · change ∑ y, Pi.single z (1 : ℝ) y = 1
            simp
          · by_cases hy : y = z
            · subst hy
              simp [wz]
            · simp [wz, Pi.single_eq_of_ne hy]
        have hpos : 0 < L (Φ wz) := hu0.trans (huK (Φ wz) ⟨wz, hwz_mem, rfl⟩)
        rw [hL_eq] at hpos
        have hfc : ∀ S : ↥T,
            (Φ wz) S = (signVal (f z) * chi ℝ S.val z) / (2 : ℝ) ^ Fintype.card ι := by
          intro S
          change fourierCoeff (fun y => signVal (f y) * wz y) S.val = _
          rw [fourierCoeff_eq_sum]
          congr 1
          rw [sum_eq_single z]
          · simp [wz]
          · intro y _ hy
            simp [wz, Pi.single_eq_of_ne hy]
          · intro hz
            exact (hz (mem_univ z)).elim
        have hrew : ∑ S : ↥T, c S * (Φ wz) S =
            (signVal (f z) * p z) / (2 : ℝ) ^ Fintype.card ι := by
          sum_ring [hfc, p]
        rw [hrew, div_pos_iff_of_pos_right (by positivity)] at hpos
        exact hpos
  · rintro ⟨ψ, hl1, hsign, horth⟩ ⟨p, hpT, hp_pos⟩
    have hexp0 : 𝔼 z : ι → Bool, p z * ψ z = 0 := by
      rw [expect_mul_eq_sum_fourierCoeff_mul]
      refine sum_eq_zero fun S _ => ?_
      by_cases hS : S ∈ T
      · rw [horth S hS, mul_zero]
      · rw [hpT S hS, zero_mul]
    rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hexp0
    have hcard_pos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsum0 : ∑ z : ι → Bool, p z * ψ z = 0 := hexp0.resolve_right hcard_pos.ne'
    have hpt_nn : ∀ z : ι → Bool, 0 ≤ p z * ψ z := fun z => by
      have h1 : 0 ≤ (signVal (f z) * p z) * (signVal (f z) * ψ z) :=
        mul_nonneg (hp_pos z).le (hsign z)
      have hsq : signVal (f z) * signVal (f z) = 1 := signVal_mul_self _
      nlinarith
    have hex_nz : ∃ z₀ : ι → Bool, ψ z₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hl1
    obtain ⟨z₀, hz₀⟩ := hex_nz
    have hψ_pos : 0 < signVal (f z₀) * ψ z₀ := by
      rw [signVal_mul_eq_abs hsign z₀]
      exact abs_pos.mpr hz₀
    have hpψ_pos : 0 < p z₀ * ψ z₀ := by
      have h1 : 0 < (signVal (f z₀) * p z₀) * (signVal (f z₀) * ψ z₀) :=
        mul_pos (hp_pos z₀) hψ_pos
      have hsq : signVal (f z₀) * signVal (f z₀) = 1 := signVal_mul_self _
      nlinarith
    have hsum_pos : 0 < ∑ z : ι → Bool, p z * ψ z :=
      sum_pos' (fun z _ => hpt_nn z) ⟨z₀, mem_univ z₀, hpψ_pos⟩
    linarith

/-! ### Rectangular two-sided `(tr, tc)`-sparse corrupted Forster bounds -/

private theorem sum_bad_fst_sq_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (Bad : Finset (α × β)) {t : ℕ}
    (hdeg : ∀ x : α, #(univ.filter fun y : β => (x, y) ∈ Bad) ≤ t) (p : α → ℝ) :
    ∑ uv ∈ Bad, |p uv.fst| ^ 2 ≤ (t : ℝ) * ∑ x : α, p x ^ 2 := by
  simp only [sq_abs]
  have h1 : ∑ uv ∈ Bad, p uv.fst ^ 2 =
      ∑ x : α, p x ^ 2 * (#(univ.filter fun y : β => (x, y) ∈ Bad) : ℝ) := by
    rw [← univ_inter Bad, ← sum_ite_mem, Fintype.sum_prod_type]
    simp only [univ_inter]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hx : (#(univ.filter fun y : β => (x, y) ∈ Bad) : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast hdeg x
  calc p x ^ 2 * (#(univ.filter fun y : β => (x, y) ∈ Bad) : ℝ)
      ≤ p x ^ 2 * (t : ℝ) := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    _ = (t : ℝ) * p x ^ 2 := mul_comm _ _

/-- Rectangular two-sided `(tr, tc)`-sparse corrupted Forster sign-rank lower bound (via
`Cslib.Communication.mul_sqrt_card_mul_card_le_mul_signRank`): for any real witness matrix
`W : Matrix α β ℝ` under `open scoped Matrix.Norms.L2Operator` with off-`Bad` margin `≥ 1` and
on-`Bad` magnitude `≤ ρ`, `√(|α| * |β|) ≤ (‖W‖ + (ρ + 1) * √(tr * tc)) * signRank g`. -/
theorem signRank_ge_of_twoSided_corrupted_witness {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (f g : α → β → Bool) (Bad : Finset (α × β)) (W : Matrix α β ℝ)
    {ρ : ℝ} {tr tc : ℕ} (hρ : 0 ≤ ρ)
    (hagree : ∀ x y, (x, y) ∉ Bad → g x y = f x y)
    (hW1 : ∀ x y, (x, y) ∉ Bad → 1 ≤ signVal (f x y) * W x y)
    (hWbad : ∀ x y, (x, y) ∈ Bad → |W x y| ≤ ρ)
    (hrow : ∀ x, #(univ.filter fun y => (x, y) ∈ Bad) ≤ tr)
    (hcol : ∀ y, #(univ.filter fun x => (x, y) ∈ Bad) ≤ tc) :
    √((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) ≤
      (‖W‖ + (ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * (signRank g : ℝ) := by
  let E : Matrix α β ℝ := Matrix.of fun x y =>
    if (x, y) ∈ Bad then signVal (g x y) - W x y else 0
  let W' : Matrix α β ℝ := W + E
  have hmargin : ∀ x y, (1 : ℝ) ≤ signMatrix ℝ g x y * W' x y := by
    intro x y
    rw [signMatrix_apply_eq_signVal]
    dsimp only [W', E, Matrix.add_apply, Matrix.of_apply]
    by_cases hxy : (x, y) ∈ Bad
    · simp only [hxy, ↓reduceIte, add_sub_cancel, signVal_mul_self, le_refl]
    · simp only [hxy, ↓reduceIte, add_zero]
      rw [hagree x y hxy]
      exact hW1 x y hxy
  have hE_bil : ∀ (p : α → ℝ) (q : β → ℝ),
      |∑ x : α, ∑ y : β, p x * E x y * q y| ≤
        ((ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) := by
    intro p q
    have hE_abs : ∀ x y, |p x * E x y * q y| ≤
        if (x, y) ∈ Bad then (ρ + 1) * (|p x| * |q y|) else 0 := by
      intro x y
      dsimp only [E, Matrix.of_apply]
      by_cases hxy : (x, y) ∈ Bad
      · simp only [hxy, ↓reduceIte, abs_mul]
        have hdiff : |signVal (g x y) - W x y| ≤ ρ + 1 := by
          calc |signVal (g x y) - W x y|
              ≤ |signVal (g x y)| + |W x y| := abs_sub _ _
            _ = 1 + |W x y| := by rw [abs_signVal]
            _ ≤ 1 + ρ := add_le_add_right (hWbad x y hxy) 1
            _ = ρ + 1 := add_comm 1 ρ
        calc |p x| * |signVal (g x y) - W x y| * |q y|
            = |signVal (g x y) - W x y| * (|p x| * |q y|) := by ring
          _ ≤ (ρ + 1) * (|p x| * |q y|) :=
              mul_le_mul_of_nonneg_right hdiff (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      · simp [hxy]
    have hsum_bad :
        ∑ x : α, ∑ y : β, (if (x, y) ∈ Bad then (ρ + 1) * (|p x| * |q y|) else 0) =
          (ρ + 1) * ∑ uv ∈ Bad, |p uv.fst| * |q uv.snd| := by
      have hprod := (Fintype.sum_prod_type
        (fun uv : α × β => if uv ∈ Bad then (ρ + 1) * (|p uv.fst| * |q uv.snd|) else 0)).symm
      rw [hprod, sum_ite_mem, univ_inter, mul_sum]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Bad (fun uv => |p uv.fst|) (fun uv => |q uv.snd|)
    have hrow_sq : ∑ uv ∈ Bad, |p uv.fst| ^ 2 ≤ (tr : ℝ) * ∑ x : α, p x ^ 2 :=
      sum_bad_fst_sq_le Bad hrow p
    have hcol_sq : ∑ uv ∈ Bad, |q uv.snd| ^ 2 ≤ (tc : ℝ) * ∑ y : β, q y ^ 2 := by
      let swapEmb : α × β ↪ β × α := ⟨Prod.swap, Prod.swap_injective⟩
      have hcol' : ∀ y : β, #(univ.filter fun x : α => (y, x) ∈ Bad.map swapEmb) ≤ tc := fun y => by
        have heq : (univ.filter fun x : α => (y, x) ∈ Bad.map swapEmb) =
            univ.filter fun x : α => (x, y) ∈ Bad := by
          ext x
          simp [swapEmb]
        rw [heq]
        exact hcol y
      simpa only [sum_map, swapEmb, Function.Embedding.coeFn_mk, Prod.fst_swap] using
        sum_bad_fst_sq_le (Bad.map swapEmb) hcol' q
    have hsqrt_prod :
        √(∑ uv ∈ Bad, |p uv.fst| ^ 2) * √(∑ uv ∈ Bad, |q uv.snd| ^ 2) ≤
          √((tr : ℝ) * (tc : ℝ)) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) := by
      calc √(∑ uv ∈ Bad, |p uv.fst| ^ 2) * √(∑ uv ∈ Bad, |q uv.snd| ^ 2)
          ≤ √((tr : ℝ) * ∑ x : α, p x ^ 2) * √((tc : ℝ) * ∑ y : β, q y ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt hrow_sq) (Real.sqrt_le_sqrt hcol_sq)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = (√(tr : ℝ) * √(∑ x : α, p x ^ 2)) * (√(tc : ℝ) * √(∑ y : β, q y ^ 2)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg tr), Real.sqrt_mul (Nat.cast_nonneg tc)]
        _ = (√(tr : ℝ) * √(tc : ℝ)) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) := by ring
        _ = √((tr : ℝ) * (tc : ℝ)) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg tr)]
    calc |∑ x : α, ∑ y : β, p x * E x y * q y|
        ≤ ∑ x : α, ∑ y : β, |p x * E x y * q y| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ x : α, ∑ y : β, (if (x, y) ∈ Bad then (ρ + 1) * (|p x| * |q y|) else 0) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => hE_abs x y
      _ = (ρ + 1) * ∑ uv ∈ Bad, |p uv.fst| * |q uv.snd| := hsum_bad
      _ ≤ (ρ + 1) * (√(∑ uv ∈ Bad, |p uv.fst| ^ 2) * √(∑ uv ∈ Bad, |q uv.snd| ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by linarith)
      _ ≤ (ρ + 1) * (√((tr : ℝ) * (tc : ℝ)) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_prod (by linarith)
      _ = ((ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) := by
          ring
  have hW'_bil : ∀ (p : α → ℝ) (q : β → ℝ),
      |∑ x : α, ∑ y : β, p x * W' x y * q y| ≤
        (‖W‖ + (ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) := by
    intro p q
    have hsplit : ∑ x : α, ∑ y : β, p x * W' x y * q y =
        (∑ x : α, ∑ y : β, p x * W x y * q y) + (∑ x : α, ∑ y : β, p x * E x y * q y) := by
      sum_ring [W', Matrix.add_apply]
    rw [hsplit]
    calc |(∑ x : α, ∑ y : β, p x * W x y * q y) + (∑ x : α, ∑ y : β, p x * E x y * q y)|
        ≤ |∑ x : α, ∑ y : β, p x * W x y * q y| + |∑ x : α, ∑ y : β, p x * E x y * q y| :=
          abs_add_le _ _
      _ ≤ ‖W‖ * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) +
            ((ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) :=
          add_le_add (Matrix.abs_sum_mul_le_l2_opNorm W p q) (hE_bil p q)
      _ = (‖W‖ + (ρ + 1) * √((tr : ℝ) * (tc : ℝ))) *
            √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) := by
          ring
  simpa only [one_mul] using mul_sqrt_card_mul_card_le_mul_signRank g W' hmargin hW'_bil

/-- Smooth-dual pattern-matrix sign-rank rigidity against arbitrary two-sided `(tr, tc)`-sparse
corruptions `Bad`. -/
theorem signRank_patternFun_twoSided_corrupted_ge {n k d tr tc : ℕ} (hk : 1 ≤ k)
    (f : (Fin n → Bool) → Bool) (φ : (Fin n → Bool) → ℝ) {m₀ M₀ : ℝ}
    (hm₀ : 0 < m₀) (hmin : ∀ z, m₀ ≤ signVal (f z) * φ z) (hmax : ∀ z, |φ z| ≤ M₀)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff φ S = 0)
    (g : (Fin n → Fin k → Bool) → ((Fin n → Fin k) × (Fin n → Bool)) → Bool)
    (Bad : Finset ((Fin n → Fin k → Bool) × ((Fin n → Fin k) × (Fin n → Bool))))
    (hagree : ∀ x y, (x, y) ∉ Bad → g x y = patternFun n k f x y)
    (hrow : ∀ x, #(univ.filter fun y => (x, y) ∈ Bad) ≤ tr)
    (hcol : ∀ y, #(univ.filter fun x => (x, y) ∈ Bad) ≤ tc) :
    let N := √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n)
    let ρ := M₀ / m₀
    N ≤ (ρ / √((k : ℝ) ^ d) * N + (ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * (signRank g : ℝ) := by
  intro N ρ
  let φ' : (Fin n → Bool) → ℝ := fun z => φ z / m₀
  let W := patternMatrix n k φ'
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (φ 0)).trans (hmax 0)
  have hρ_nn : 0 ≤ ρ := div_nonneg hM₀_nn hm₀.le
  have hW1 : ∀ x y, (x, y) ∉ Bad → 1 ≤ signVal (patternFun n k f x y) * W x y := by
    intro x y _
    dsimp only [W, patternMatrix, Matrix.of_apply, patternFun, φ']
    rw [mul_div_assoc', one_le_div hm₀]
    exact hmin (patternProj x y)
  have hWbad : ∀ x y, (x, y) ∈ Bad → |W x y| ≤ ρ := by
    intro x y _
    dsimp only [W, patternMatrix, Matrix.of_apply, φ', ρ]
    rw [abs_div, abs_of_pos hm₀]
    exact div_le_div_of_nonneg_right (hmax (patternProj x y)) hm₀.le
  have hbase := signRank_ge_of_twoSided_corrupted_witness (patternFun n k f) g Bad W hρ_nn
    hagree hW1 hWbad hrow hcol
  have hcard :
      √((Fintype.card (Fin n → Fin k → Bool) : ℝ) *
          (Fintype.card ((Fin n → Fin k) × (Fin n → Bool)) : ℝ)) = N := by
    obtain ⟨hX, hY⟩ := card_patternSides_real n k
    rw [hX, hY]
  rw [hcard] at hbase
  have horth' : ∀ S : Finset (Fin n), #S < d → fourierCoeff φ' S = 0 := by
    intro S hS
    have hfn : φ' = fun z => m₀⁻¹ * φ z := funext fun z => div_eq_inv_mul (φ z) m₀
    rw [hfn, fourierCoeff_const_mul, horth S hS, mul_zero]
  have hexp_le : 𝔼 z : Fin n → Bool, |φ' z| ≤ ρ := by
    refine expect_le univ_nonempty fun z _ => ?_
    dsimp only [φ', ρ]
    rw [abs_div, abs_of_pos hm₀]
    exact div_le_div_of_nonneg_right (hmax z) hm₀.le
  have hspec_le : patternSpectralMax n k φ' ≤ ρ / √((k : ℝ) ^ d) :=
    (patternSpectralMax_le_of_pure_high_degree hk φ' horth').trans
      (div_le_div_of_nonneg_right hexp_le (Real.sqrt_nonneg _))
  have hW_norm : ‖W‖ ≤ ρ / √((k : ℝ) ^ d) * N := by
    rw [l2_opNorm_patternMatrix_eq hk φ']
    calc N * patternSpectralMax n k φ'
        ≤ N * (ρ / √((k : ℝ) ^ d)) := mul_le_mul_of_nonneg_left hspec_le (Real.sqrt_nonneg _)
      _ = ρ / √((k : ℝ) ^ d) * N := mul_comm _ _
  calc N ≤ (‖W‖ + (ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * (signRank g : ℝ) := hbase
    _ ≤ (ρ / √((k : ℝ) ^ d) * N + (ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * (signRank g : ℝ) :=
        mul_le_mul_of_nonneg_right (add_le_add hW_norm le_rfl) (Nat.cast_nonneg _)

end Cslib.Communication

end
