/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.Basic
public import CslibFrontier.Init
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.Tactic.Ring

/-!
# Analytic-rank subadditivity over every finite field

This module proves pure-integer analytic-rank subadditivity over every finite field `F`
([Lovett2019], Theorem 1.5): for any `d`-linear forms `S, T : (∀ k : Fin d, V k) →ₘₗ[F] F` over
finite `F`-vector spaces and any mode `j : Fin d`,
`(sliceZeroFinset j S).card * (sliceZeroFinset j T).card ≤
  (∏ k ≠ j, Fintype.card (V k.val)) * (sliceZeroFinset j (S + T)).card`.

The proof uses a primitive complex-valued additive character `ψ : AddChar F ℂ` on `F`, showing
that `∑ x, ψ (R x) = |V j| * |(sliceZeroFinset j R)|` and decoupling `S x + T (x + y)` via the
mode-by-mode triangle inequality on `Finset.piecewise` partial evaluations.

## Main results

* `Cslib.Tensor.card_sliceZeroFinset_mul_le`: Lovett's analytic-rank subadditivity over every
  finite field `F` ([Lovett2019], Theorem 1.5).

## References

* [Lovett2019], Theorem 1.5 (subadditivity of analytic rank).
-/

public section

namespace Cslib.Tensor

open scoped BigOperators

section LovettSubadditivity

/-- Character sum `∑ v, ψ (ℓ v)` equals `|U|` when `ℓ` vanishes identically and `0` otherwise
(`ψ ≠ 1`). -/
private lemma sum_addChar_linearMap_eq_ite {F U : Type*} [Field F]
    [AddCommGroup U] [Module F U] [Fintype U] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (ℓ : U →ₗ[F] F)
    [Decidable (∀ v, ℓ v = 0)] :
    ∑ v : U, ψ (ℓ v) = if ∀ v, ℓ v = 0 then (Fintype.card U : ℂ) else 0 := by
  by_cases h0 : ∀ v, ℓ v = 0
  · rw [ite_eq_left h0]
    simp only [h0, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  · rw [ite_eq_right h0]
    obtain ⟨w, hw⟩ : ∃ w, ℓ w ≠ 0 := not_forall.mp h0
    obtain ⟨c, hc⟩ : ∃ c : F, ψ c ≠ 1 := AddChar.ne_one_iff.mp hψ
    let χ : AddChar U ℂ := ψ.compAddMonoidHom ℓ.toAddMonoidHom
    have hχ : χ ≠ 1 := AddChar.ne_one_iff.mpr ⟨(c * (ℓ w)⁻¹) • w, by
      change ψ (ℓ ((c * (ℓ w)⁻¹) • w)) ≠ 1
      simp only [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw, mul_one, hc,
        ne_eq, not_false_eq_true]⟩
    exact AddChar.sum_eq_zero_of_ne_one hχ

/-- Updating the `j`-th coordinate of `(Equiv.piSplitAt j V).symm (v, y)` replaces `v` with `w`. -/
private theorem piSplitAt_symm_update {ι : Type*} [DecidableEq ι] {V : ι → Type*} (j : ι)
    (y : ∀ k : {k : ι // k ≠ j}, V k.val) (v w : V j) :
    Function.update ((Equiv.piSplitAt j V).symm (v, y)) j w =
      (Equiv.piSplitAt j V).symm (w, y) := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp only [Function.update_self, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
  · simp only [Function.update_of_ne hk, Equiv.piSplitAt_symm_apply, hk, ↓reduceDIte]

/-- Character-sum identity: `∑ x, ψ (R x) = |V j| * |(sliceZeroFinset j R)|` for `ψ ≠ 1`. -/
private lemma sum_addChar_eq_card_sliceZeroFinset {F : Type*} [Field F] {d : ℕ}
    {V : Fin d → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (j : Fin d) (R : (∀ k : Fin d, V k) →ₘₗ[F] F) :
    ∑ x : ∀ k : Fin d, V k, ψ (R x) =
      (Fintype.card (V j) : ℂ) * ((sliceZeroFinset j R).card : ℂ) := by
  classical
  let e := Equiv.piSplitAt j V
  rw [Fintype.sum_equiv e (fun x => ψ (R x)) (fun p => ψ (R (e.symm p)))
      (fun x => congrArg (fun a => ψ (R a)) (e.left_inv x).symm),
    Fintype.sum_prod_type_right]
  have hinner : ∀ y : ∀ k : {k : Fin d // k ≠ j}, V k.val,
      ∑ v : V j, ψ (R (e.symm (v, y))) =
        if y ∈ sliceZeroFinset j R then (Fintype.card (V j) : ℂ) else 0 := fun y => by
    let ℓ : V j →ₗ[F] F := R.toLinearMap ((Equiv.piSplitAt j V).symm (0, y)) j
    have hℓ : ∀ v, R (e.symm (v, y)) = ℓ v := fun v => by
      dsimp only [ℓ, e]
      rw [MultilinearMap.toLinearMap_apply, piSplitAt_symm_update]
    simp_rw [hℓ]
    rw [sum_addChar_linearMap_eq_ite hψ ℓ]
    by_cases hy : y ∈ sliceZeroFinset j R
    · rw [ite_eq_left hy,
        ite_eq_left (fun v => (hℓ v).symm.trans (mem_sliceZeroFinset_iff.mp hy v))]
    · rw [ite_eq_right hy,
        ite_eq_right (fun (h : ∀ v, ℓ v = 0) =>
          hy (mem_sliceZeroFinset_iff.mpr fun v => (hℓ v).trans (h v)))]
  simp_rw [hinner]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Linear functional in coordinate `k` obtained by fixing `y` off mode `k` in
`R + ∑ I ∈ F1, L I`. -/
private def sliceLinearAtMode {F : Type*} [Field F] {d : ℕ} {V : Fin d → Type*}
    [∀ m, AddCommGroup (V m)] [∀ m, Module F (V m)] (k : Fin d)
    (R : (∀ m : Fin d, V m) →ₘₗ[F] F) (L : Finset (Fin d) → (∀ m : Fin d, V m) → F)
    (hL_add : ∀ I, k ∈ I → ∀ x (u v : V k),
      L I (Function.update x k (u + v)) =
        L I (Function.update x k u) + L I (Function.update x k v))
    (hL_smul : ∀ I, k ∈ I → ∀ x (c : F) (u : V k),
      L I (Function.update x k (c • u)) = c * L I (Function.update x k u))
    (F1 : Finset (Finset (Fin d))) (hF1 : ∀ I ∈ F1, k ∈ I)
    (y : ∀ m : {m : Fin d // m ≠ k}, V m.val) : V k →ₗ[F] F :=
  let ℓ : V k →ₗ[F] F := R.toLinearMap ((Equiv.piSplitAt k V).symm (0, y)) k
  let Lsum : V k →ₗ[F] F :=
    { toFun := fun v => ∑ I ∈ F1, L I ((Equiv.piSplitAt k V).symm (v, y))
      map_add' := fun u v => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [← piSplitAt_symm_update k y 0 (u + v), hL_add I (hF1 I hI),
          piSplitAt_symm_update, piSplitAt_symm_update]
      map_smul' := fun c u => by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [← piSplitAt_symm_update k y 0 (c • u), hL_smul I (hF1 I hI), piSplitAt_symm_update] }
  ℓ + Lsum

/-- Triangle-inequality elimination of summands `I ∈ Fset` independent of mode `k`. -/
private lemma norm_sum_addChar_elim_mode {F : Type*} [Field F] [Finite F] {d : ℕ}
    {V : Fin d → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (k : Fin d) (R : (∀ m : Fin d, V m) →ₘₗ[F] F)
    (L : Finset (Fin d) → (∀ m : Fin d, V m) → F)
    (hL_indep : ∀ I x y, (∀ m ∈ I, x m = y m) → L I x = L I y)
    (hL_add : ∀ I, k ∈ I → ∀ x (u v : V k),
      L I (Function.update x k (u + v)) =
        L I (Function.update x k u) + L I (Function.update x k v))
    (hL_smul : ∀ I, k ∈ I → ∀ x (c : F) (u : V k),
      L I (Function.update x k (c • u)) = c * L I (Function.update x k u))
    (Fset : Finset (Finset (Fin d))) :
    ‖∑ x : ∀ m : Fin d, V m, ψ (R x + ∑ I ∈ Fset, L I x)‖ ≤
      ‖∑ x : ∀ m : Fin d, V m, ψ (R x + ∑ I ∈ Fset.filter (fun I => k ∈ I), L I x)‖ := by
  classical
  let e := Equiv.piSplitAt k V
  let F1 := Fset.filter fun I => k ∈ I
  let F0 := Fset.filter fun I => k ∉ I
  have hsplit : ∀ x, R x + ∑ I ∈ Fset, L I x = (∑ I ∈ F0, L I x) + (R x + ∑ I ∈ F1, L I x) :=
    fun x => by
      rw [← Finset.sum_filter_add_sum_filter_not Fset (fun I => k ∈ I) (fun I => L I x)]
      ring
  rw [Fintype.sum_equiv e _ (fun p => ψ (R (e.symm p) + ∑ I ∈ Fset, L I (e.symm p)))
      (fun x => by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type_right,
    Fintype.sum_equiv e _ (fun p => ψ (R (e.symm p) + ∑ I ∈ F1, L I (e.symm p)))
      (fun x => by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type_right]
  let n : (∀ m : {m : Fin d // m ≠ k}, V m.val) → ℕ := fun y =>
    if ∀ v, sliceLinearAtMode k R L hL_add hL_smul F1
        (fun _ hI => (Finset.mem_filter.mp hI).2) y v = 0 then
      Fintype.card (V k)
    else 0
  have hinner : ∀ y, ∑ v : V k, ψ (R (e.symm (v, y)) + ∑ I ∈ F1, L I (e.symm (v, y))) =
      (n y : ℂ) := fun y => by
    let ℓ := sliceLinearAtMode k R L hL_add hL_smul F1 (fun _ hI => (Finset.mem_filter.mp hI).2) y
    have hℓ : ∀ v, R (e.symm (v, y)) + ∑ I ∈ F1, L I (e.symm (v, y)) = ℓ v := fun v => by
      simp only [ℓ, sliceLinearAtMode, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
        MultilinearMap.toLinearMap_apply, e, piSplitAt_symm_update]
    simp_rw [hℓ]
    rw [sum_addChar_linearMap_eq_ite hψ ℓ]
    dsimp only [n]
    by_cases h0 : ∀ v, ℓ v = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0, Nat.cast_zero]
  rw [show ‖∑ y, ∑ v : V k, ψ (R (e.symm (v, y)) + ∑ I ∈ F1, L I (e.symm (v, y)))‖ =
      ∑ y, (n y : ℝ) by simp_rw [hinner]; rw [← Nat.cast_sum, Complex.norm_natCast, Nat.cast_sum]]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have hA_indep : ∀ v : V k, ∑ I ∈ F0, L I (e.symm (v, y)) = ∑ I ∈ F0, L I (e.symm (0, y)) :=
    fun v => Finset.sum_congr rfl fun I hI => hL_indep I _ _ fun m hm => by
      have hmk : m ≠ k := fun h => (Finset.mem_filter.mp hI).2 (h ▸ hm)
      simp only [e, Equiv.piSplitAt_symm_apply, hmk, ↓reduceDIte]
  rw [show ∑ v : V k, ψ (R (e.symm (v, y)) + ∑ I ∈ Fset, L I (e.symm (v, y))) =
      ψ (∑ I ∈ F0, L I (e.symm (0, y))) * (n y : ℂ) by
    rw [← hinner y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [hsplit, AddChar.map_add_eq_mul, hA_indep v],
    norm_mul, AddChar.norm_apply, one_mul, Complex.norm_natCast]

/-- Mode-by-mode induction eliminating all proper subsets of `Fin d` from an additive-character
bias sum. -/
private lemma norm_sum_addChar_add_lower_le {F : Type*} [Field F] [Finite F] {d : ℕ}
    {V : Fin d → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)]
    [∀ k, Fintype (V k)] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (R : (∀ k : Fin d, V k) →ₘₗ[F] F)
    (L : Finset (Fin d) → (∀ k : Fin d, V k) → F)
    (hL_indep : ∀ I x y, (∀ m ∈ I, x m = y m) → L I x = L I y)
    (hL_add : ∀ I (k : Fin d), k ∈ I → ∀ x (u v : V k),
      L I (Function.update x k (u + v)) =
        L I (Function.update x k u) + L I (Function.update x k v))
    (hL_smul : ∀ I (k : Fin d), k ∈ I → ∀ x (c : F) (u : V k),
      L I (Function.update x k (c • u)) = c * L I (Function.update x k u)) :
    ‖∑ x : ∀ k : Fin d, V k,
        ψ (R x + ∑ I ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)), L I x)‖ ≤
      ‖∑ x : ∀ k : Fin d, V k, ψ (R x)‖ := by
  classical
  let Psub : Finset (Finset (Fin d)) := Finset.univ.erase Finset.univ
  let Fset (r : ℕ) : Finset (Finset (Fin d)) :=
    Psub.filter fun I => ∀ j : Fin d, j.val < r → j ∈ I
  have hFsucc : ∀ (r : ℕ) (hr : r < d),
      (Fset r).filter (fun I => (⟨r, hr⟩ : Fin d) ∈ I) = Fset (r + 1) := fun r hr => by
    ext I
    simp only [Fset, Finset.mem_filter]
    refine ⟨fun ⟨⟨hI, hlt⟩, hkI⟩ => ⟨hI, fun j hj => ?_⟩,
      fun ⟨hI, hlt⟩ => ⟨⟨hI, fun j hj => hlt j (by omega)⟩, hlt ⟨r, hr⟩ (Nat.lt_succ_self r)⟩⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | h
    · exact hlt j h
    · exact (show j = ⟨r, hr⟩ from Fin.ext h) ▸ hkI
  have hchain : ∀ r ≤ d,
      ‖∑ x : ∀ k : Fin d, V k, ψ (R x + ∑ I ∈ Fset 0, L I x)‖ ≤
        ‖∑ x : ∀ k : Fin d, V k, ψ (R x + ∑ I ∈ Fset r, L I x)‖ := by
    intro r hrd
    induction r with
    | zero => exact le_rfl
    | succ r ih =>
      have hstep := norm_sum_addChar_elim_mode hψ ⟨r, by omega⟩ R L hL_indep
        (fun I hk => hL_add I ⟨r, by omega⟩ hk) (fun I hk => hL_smul I ⟨r, by omega⟩ hk) (Fset r)
      rw [hFsucc r (by omega)] at hstep
      exact (ih (by omega)).trans hstep
  have hF0 : Fset 0 = Psub :=
    Finset.filter_true_of_mem fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)
  have hFd : Fset d = ∅ := Finset.filter_eq_empty_iff.mpr fun I hI h =>
    (Finset.mem_erase.mp hI).1 (Finset.eq_univ_iff_forall.mpr fun j => h j j.isLt)
  simpa only [hF0, hFd, Finset.sum_empty, add_zero] using hchain d le_rfl

/-- Decoupling bound: `‖∑ x, ψ (S x + T (x + y))‖ ≤ ‖∑ x, ψ ((S + T) x)‖` ([Lovett2019]). -/
private lemma norm_sum_addChar_add_translate_le {F : Type*} [Field F] [Finite F] {d : ℕ}
    {V : Fin d → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)]
    [∀ k, Fintype (V k)] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (S T : (∀ k : Fin d, V k) →ₘₗ[F] F)
    (y : ∀ k : Fin d, V k) :
    ‖∑ x : ∀ k : Fin d, V k, ψ (S x + T (x + y))‖ ≤
      ‖∑ x : ∀ k : Fin d, V k, ψ ((S + T) x)‖ := by
  classical
  let L (I : Finset (Fin d)) (x : ∀ k : Fin d, V k) : F := T (I.piecewise x y)
  have hL_indep : ∀ I x₁ x₂, (∀ m ∈ I, x₁ m = x₂ m) → L I x₁ = L I x₂ := fun I _ _ h12 =>
    congrArg T (Finset.piecewise_congr I h12 fun _ _ => rfl)
  have hL_add : ∀ I (k : Fin d), k ∈ I → ∀ x (u v : V k),
      L I (Function.update x k (u + v)) =
        L I (Function.update x k u) + L I (Function.update x k v) := fun I k hk x u v => by
    dsimp only [L]
    simp only [← Finset.update_piecewise_of_mem I x y hk, T.map_update_add]
  have hL_smul : ∀ I (k : Fin d), k ∈ I → ∀ x (c : F) (u : V k),
      L I (Function.update x k (c • u)) = c * L I (Function.update x k u) :=
    fun I k hk x c u => by
      dsimp only [L]
      simp only [← Finset.update_piecewise_of_mem I x y hk, T.map_update_smul, RingHom.id_apply,
        smul_eq_mul]
  have heq : ∀ x, S x + T (x + y) =
      (S + T) x + ∑ I ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)), L I x := fun x => by
    rw [T.map_add_univ x y, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Finset.univ)]
    simp only [add_apply, Finset.piecewise_univ, L]
    ring
  simp_rw [heq]
  exact norm_sum_addChar_add_lower_le hψ (S + T) L hL_indep hL_add hL_smul

/-- Norm of `∑ x, ψ (R x)` expressed as the integer `|V j| * |(sliceZeroFinset j R)|`. -/
private lemma norm_sum_addChar_eq_card_mul {F : Type*} [Field F] {d : ℕ}
    {V : Fin d → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (j : Fin d) (R : (∀ k : Fin d, V k) →ₘₗ[F] F) :
    ‖∑ x : ∀ k : Fin d, V k, ψ (R x)‖ =
      ((Fintype.card (V j) * (sliceZeroFinset j R).card : ℕ) : ℝ) := by
  rw [sum_addChar_eq_card_sliceZeroFinset hψ j R, ← Nat.cast_mul, Complex.norm_natCast]

/-- Pure-counting analytic-rank subadditivity over every finite field `F` ([Lovett2019],
Theorem 1.5): for any `d`-linear forms `S, T : (∀ k : Fin d, V k) →ₘₗ[F] F` over finite
`F`-vector spaces and any mode `j : Fin d`,
`(sliceZeroFinset j S).card * (sliceZeroFinset j T).card ≤ (∏ k ≠ j, |V k|) * |Z_j(S + T)|`. -/
theorem card_sliceZeroFinset_mul_le {F : Type*} [Field F] [Finite F] {d : ℕ}
    {V : Fin d → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    (j : Fin d) (S T : (∀ k : Fin d, V k) →ₘₗ[F] F) :
    (sliceZeroFinset j S).card * (sliceZeroFinset j T).card ≤
      (∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val)) *
        (sliceZeroFinset j (S + T)).card := by
  classical
  let ψ : AddChar F ℂ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ : ψ ≠ 1 := by
    simpa only [AddChar.mulShift_one] using
      AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F (one_ne_zero : (1 : F) ≠ 0)
  have hprod_eq : (∑ x : ∀ k : Fin d, V k, ψ (S x)) * (∑ z : ∀ k : Fin d, V k, ψ (T z)) =
      ∑ y : ∀ k : Fin d, V k, ∑ x : ∀ k : Fin d, V k, ψ (S x + T (x + y)) := by
    rw [Finset.sum_mul]
    calc ∑ x, ψ (S x) * ∑ z, ψ (T z)
        = ∑ x, ∑ y, ψ (S x + T (x + y)) := Finset.sum_congr rfl fun x _ => by
            rw [Finset.mul_sum, ← Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl]
            exact Finset.sum_congr rfl fun z _ => (AddChar.map_add_eq_mul ψ _ _).symm
      _ = ∑ y, ∑ x, ψ (S x + T (x + y)) := Finset.sum_comm
  have hLHS : ‖(∑ x : ∀ k : Fin d, V k, ψ (S x)) * (∑ z : ∀ k : Fin d, V k, ψ (T z))‖ =
      ((Fintype.card (V j) * (sliceZeroFinset j S).card *
        (Fintype.card (V j) * (sliceZeroFinset j T).card) : ℕ) : ℝ) := by
    rw [norm_mul, norm_sum_addChar_eq_card_mul hψ j S, norm_sum_addChar_eq_card_mul hψ j T,
      ← Nat.cast_mul]
  have hRHS : ‖∑ y : ∀ k : Fin d, V k, ∑ x : ∀ k : Fin d, V k, ψ (S x + T (x + y))‖ ≤
      ((Fintype.card (∀ k : Fin d, V k) *
        (Fintype.card (V j) * (sliceZeroFinset j (S + T)).card) : ℕ) : ℝ) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ =>
      norm_sum_addChar_add_translate_le hψ S T y).trans_eq (by
        rw [norm_sum_addChar_eq_card_mul hψ j (S + T), Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Nat.cast_mul]))
  have hnat : Fintype.card (V j) * (sliceZeroFinset j S).card *
        (Fintype.card (V j) * (sliceZeroFinset j T).card) ≤
      Fintype.card (∀ k : Fin d, V k) *
        (Fintype.card (V j) * (sliceZeroFinset j (S + T)).card) := by
    rw [← hprod_eq, hLHS] at hRHS
    exact Nat.cast_le.mp hRHS
  rw [Fintype.card_pi, Fintype.prod_eq_mul_prod_subtype_ne (fun k => Fintype.card (V k)) j]
    at hnat
  refine Nat.le_of_mul_le_mul_left ?_
    (Nat.mul_pos (Fintype.card_pos (α := V j)) (Fintype.card_pos (α := V j)))
  calc (Fintype.card (V j) * Fintype.card (V j)) *
        ((sliceZeroFinset j S).card * (sliceZeroFinset j T).card)
      = Fintype.card (V j) * (sliceZeroFinset j S).card *
          (Fintype.card (V j) * (sliceZeroFinset j T).card) := by ring
    _ ≤ Fintype.card (V j) * (∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val)) *
          (Fintype.card (V j) * (sliceZeroFinset j (S + T)).card) := hnat
    _ = (Fintype.card (V j) * Fintype.card (V j)) *
          ((∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val)) *
            (sliceZeroFinset j (S + T)).card) := by ring

end LovettSubadditivity

end Cslib.Tensor

end
