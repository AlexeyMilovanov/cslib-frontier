/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Unit
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Normalizing spectral points on occupied parties

A sum of restrictions of the same tensor can use a diagonal tensor to select the
summand. Grouping words by letter counts lets one diagonal select each term of a given multiplicity.
This adapts the normalization argument of [OpenAI2026EuclideanSpectrum] to arbitrary covers.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Normalization
  on subsets][OpenAI2026EuclideanSpectrum]
-/

public section

namespace Cslib.PartyTensor

open Finset

variable {K : Type*} [CommSemiring K] {I : Type} [Fintype I] [DecidableEq I]

/-- A diagonal label shared by the parties chooses one of the summands of a cover
by copies of a fixed tensor. -/
private theorem CoveredBy.le_mul_unit_of_const [Nonempty I] {J : Type} [Fintype J]
    {s t : PartyTensor K I} (h : s.CoveredBy fun _ : J => t) :
    s ≤ unit K I (Fintype.card J) * t := by
  classical
  obtain ⟨L, hL⟩ := h
  let e := Fintype.equivFin J
  refine ⟨fun i a z => L (e.symm z.1) i a z.2, fun x => ?_⟩
  rw [hL, localApply]
  let p₀ : I := Classical.arbitrary I
  let g (z : J × (∀ i, t.Index i)) (i : I) : Fin (Fintype.card J) × t.Index i :=
    (e z.1, z.2 i)
  rw [show (∑ j, localApply (L j) t.entry x) = ∑ z : J × (∀ i, t.Index i),
    (∏ i, L z.1 i (x i) (z.2 i)) * t.entry z.2 by rw [Fintype.sum_prod_type]; rfl]
  refine sum_of_injOn g (fun a _ b _ hab => ?_) (fun _ _ => mem_univ _) (fun v _ hv => ?_)
    (fun a _ => ?_)
  · have h₁ := congrArg Prod.fst (congrFun hab p₀)
    exact Prod.ext (e.injective h₁) (funext fun i => congrArg Prod.snd (congrFun hab i))
  · have hz : ¬ ∀ i j, (v i).1 = (v j).1 := fun he =>
      hv ⟨(e.symm (v p₀).1, fun i => (v i).2), mem_univ _, funext fun i =>
        Prod.ext ((e.apply_symm_apply _).trans (he p₀ i)) rfl⟩
    have hzero := unit_entry_of_not (K := K) (x := fun p => (v p).1) hz
    simp only [mul_entry, hzero, zero_mul, mul_zero]
  · change _ = (∏ i, L (e.symm (e a.1)) i (x i) (a.2 i)) *
      ((if ∀ _ _ : I, e a.1 = e a.1 then 1 else 0) * t.entry a.2)
    simp only [ite_true, implies_true, one_mul]
    exact congrArg (fun j : J => (∏ i, L j i (x i) (a.2 i)) * t.entry a.2)
      (e.symm_apply_apply a.1).symm

/-- Expanding a covered tensor power gives one product for each word of cover indices. -/
private theorem CoveredBy.pow_words {J : Type} [Fintype J] {s : PartyTensor K I}
    {b : J → PartyTensor K I} (h : s.CoveredBy b) (n : ℕ) :
    (s ^ n).CoveredBy fun w : Fin n → J => prod (fun i => b (w i)) := by
  induction n with
  | zero =>
    have h0 := CoveredBy.single (le_refl (1 : PartyTensor K I))
    have h1 := h0.reindex (Equiv.ofUnique (Fin 0 → J) Unit)
    exact (h1.of_le (antisymmRel_pow_zero s).le).mono fun w => (antisymmRel_prod_of_isEmpty _).ge
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n + 1) => J)).symm
    have hc := (h.mul ih).reindex e
    apply (hc.of_le (antisymmRel_pow_succ s n).le).mono
    intro w
    exact (antisymmRel_prod_fin_succ (fun i => b (w i))).ge

/-- Grouping the terms of a cover by a map allows all members in one fiber to share
one diagonal label. -/
private theorem CoveredBy.group_by [Nonempty I] {J B : Type} [Fintype J] [Fintype B] [DecidableEq B]
    {s : PartyTensor K I} {t : J → PartyTensor K I} (h : s.CoveredBy t) (f : J → B)
    (u : B → PartyTensor K I) (hu : ∀ j, t j ≤ u (f j)) :
    s.CoveredBy fun b => unit K I (Fintype.card {j // f j = b}) * u b := by
  classical
  obtain ⟨v, hv, hle⟩ := coveredBy_iff.mp h
  let W (b : B) (x : ∀ i, s.Index i) := ∑ j : {j // f j = b}, v j.val x
  apply (CoveredBy.withEntry s W (fun x => ?_)).mono
  · intro b
    apply CoveredBy.le_mul_unit_of_const (J := {j // f j = b})
    apply coveredBy_iff.mpr
    exact ⟨fun j => v j.val, fun _ => rfl,
      fun j => (hle j.val).trans ((hu j.val).trans_eq (congrArg u j.property))⟩
  · rw [hv]
    exact (Fintype.sum_fiberwise f (fun j => v j x)).symm

private def histogram {J : Type} [DecidableEq J] {n : ℕ} (w : Fin n → J)
    (j : J) : Fin (n + 1) :=
  ⟨Fintype.card {i // w i = j}, Nat.lt_succ_of_le (by
    simpa using Fintype.card_subtype_le (fun i => w i = j))⟩

/-- Words with the same letter counts give equivalent tensor products. -/
private theorem prod_word_equiv {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    (b : J → PartyTensor K I) (w : Fin n → J) :
    AntisymmRel (· ≤ ·) (prod fun i => b (w i))
      (prod fun j => b j ^ (histogram w j).val) := by
  apply (toAntisymmetrization_eq _ _ _).mp
  rw [toAntisymmetrization_prod, toAntisymmetrization_prod_pow]
  simpa [histogram] using (Fintype.prod_fiberwise' w (fun j => toAntisymmetrization (· ≤ ·)
    (b j))).symm

private theorem rpow_le_of_covered_pow {a b : ℝ} (hb : 0 ≤ b) (k : ℕ)
    (h : ∀ n : ℕ, a ^ n ≤ ((n : ℝ) + 1) ^ k * b ^ n) : a ≤ b := by
  by_contra! hh
  rcases eq_or_lt_of_le hb with rfl | hb'
  · exact hh.not_ge (by simpa using h 1)
  let r := a / b
  have hr : 1 < r := (one_lt_div hb').mpr hh
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k hr).comp
    (Filter.tendsto_add_atTop_nat 1)
  have hl : ∀ n : ℕ, (1 / r : ℝ) ≤ (↑(n + 1) : ℝ) ^ k / r ^ (n + 1) := by
    intro n
    apply (le_div_iff₀ (pow_pos (zero_lt_one.trans hr) _)).mpr
    rw [pow_succ]
    have he : 1 / r * (r ^ n * r) = r ^ n := by field_simp [(zero_lt_one.trans hr).ne']
    rw [he]
    simpa [r, div_pow, div_le_iff₀ (pow_pos hb' n)] using h n
  have hz := ge_of_tendsto' ht hl
  exact (not_le_of_gt (one_div_pos.mpr (zero_lt_one.trans hr))) hz

/-- The value of a covered tensor after unit normalization is subadditive. Grouping
words by multiplicity makes the loss polynomial in the tensor power. -/
private theorem le_sum_normalized [Nonempty I] (F : SpectralPoint K I) {e : ℝ} (he : 0 < e)
    (hu : ∀ q : ℕ, F (unit K I q) = (q : ℝ) ^ e)
    {J : Type} [Fintype J] (s : PartyTensor K I) (b : J → PartyTensor K I) (hs : s.CoveredBy b) :
    (F s) ^ e⁻¹ ≤ ∑ j, (F (b j)) ^ e⁻¹ := by
  classical
  let c (j : J) := (F (b j)) ^ e⁻¹
  have hc (j : J) : 0 ≤ c j := Real.rpow_nonneg (F.nonneg _) _
  have hc' (j : J) : c j ^ e = F (b j) := by simp [c, ← Real.rpow_mul (F.nonneg _), he.ne']
  let B := ∑ j, c j
  have hB : 0 ≤ B := sum_nonneg fun j _ => hc j
  suffices hh : F s ≤ B ^ e by
    simpa only [← Real.rpow_mul hB, mul_inv_cancel₀ he.ne', Real.rpow_one] using
      Real.rpow_le_rpow (F.nonneg s) hh (inv_nonneg.mpr he.le)
  apply rpow_le_of_covered_pow (Real.rpow_nonneg hB _) (Fintype.card J)
  intro n
  let tag := @histogram J _ n
  let U (v : J → Fin (n + 1)) := prod fun j => b j ^ (v j).val
  let N (v : J → Fin (n + 1)) := Fintype.card {w : Fin n → J // tag w = v}
  have hcover := (hs.pow_words n).group_by tag U (fun w => (prod_word_equiv b w).le)
  have hle := F.le_sum (s ^ n) _ hcover
  rw [F.map_pow] at hle
  let V (v : J → Fin (n + 1)) := ∏ j, c j ^ (v j).val
  have heq (w : Fin n → J) : V (tag w) = ∏ i, c (w i) := by
    simpa [V, tag, histogram] using Fintype.prod_fiberwise' w c
  have hsum : ∑ v, (N v : ℝ) * V v = B ^ n := by
    rw [show B ^ n = _ from Fintype.sum_pow c n, ← Fintype.sum_fiberwise tag]
    apply sum_congr rfl
    intro v _
    have hf (w : {w : Fin n → J // tag w = v}) : (∏ i, c (w.val i)) = V v :=
      (heq w.val).symm.trans (congrArg V w.property)
    simp only [hf, sum_const, card_univ, nsmul_eq_mul, N]
  have hv (v : J → Fin (n + 1)) : F (U v) = V v ^ e := by
    simp only [U, F.map_prod, F.map_pow, V]
    rw [← Real.finsetProd_rpow _ _ (fun j _ => pow_nonneg (hc j) _) e]
    apply prod_congr rfl
    intro j _
    rw [← hc' j, ← Real.rpow_natCast, ← Real.rpow_mul (hc j), ← Real.rpow_natCast,
      ← Real.rpow_mul (hc j), mul_comm]
  have ht (v : J → Fin (n + 1)) : F (unit K I (N v) * U v) ≤ (B ^ e) ^ n := by
    have hv0 : ∀ w, 0 ≤ (N w : ℝ) * V w := fun w => mul_nonneg (Nat.cast_nonneg _)
      (prod_nonneg fun j _ => pow_nonneg (hc j) _)
    have hterm := (single_le_sum (f := fun w => (N w : ℝ) * V w) (fun w _ => hv0 w)
      (mem_univ v)).trans_eq hsum
    rw [F.map_mul, hu, hv, ← Real.mul_rpow (Nat.cast_nonneg _) (prod_nonneg fun j _ =>
      pow_nonneg (hc j) _), ← Real.rpow_natCast, ← Real.rpow_mul hB, mul_comm e,
      Real.rpow_mul hB, Real.rpow_natCast]
    exact Real.rpow_le_rpow (hv0 v) hterm he.le
  exact hle.trans ((sum_le_sum fun v _ => ht v).trans_eq (by simp))

/-- Removing a positive unit exponent by taking the reciprocal power preserves the full
cover inequality, as well as multiplicativity. -/
noncomputable def SpectralPoint.normalize [Nonempty I] (F : SpectralPoint K I) (e : ℝ)
    (he : 0 < e) (hu : ∀ q : ℕ, F (unit K I q) = (q : ℝ) ^ e) : SpectralPoint K I where
  toFun t := (F t) ^ e⁻¹
  nonneg t := Real.rpow_nonneg (F.nonneg t) _
  map_one := by rw [F.map_one, Real.one_rpow]
  map_mul s t := by rw [F.map_mul, Real.mul_rpow (F.nonneg _) (F.nonneg _)]
  le_sum s b h := le_sum_normalized F he hu s b h

theorem SpectralPoint.normalize_apply [Nonempty I] (F : SpectralPoint K I) (e : ℝ)
    (he : 0 < e) (hu : ∀ q : ℕ, F (unit K I q) = (q : ℝ) ^ e) (t : PartyTensor K I) :
    F.normalize e he hu t = (F t) ^ e⁻¹ := by rw [normalize]

/-- The normalized point is exactly normalized on all units. -/
theorem SpectralPoint.normalize_unit [Nonempty I] (F : SpectralPoint K I) (e : ℝ)
    (he : 0 < e) (hu : ∀ q : ℕ, F (unit K I q) = (q : ℝ) ^ e) (q : ℕ) :
    F.normalize e he hu (unit K I q) = q := by
  rw [F.normalize_apply, hu, ← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ he.ne',
    Real.rpow_one]

end Cslib.PartyTensor
