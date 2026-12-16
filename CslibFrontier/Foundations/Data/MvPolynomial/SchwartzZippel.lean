/-
Copyright (c) 2026 Samuel Schlesinger, lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, lean-canny contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Tactic.Ring

/-!
# Schwartz–Zippel and polynomial determinants

Mathlib's `MvPolynomial.schwartz_zippel_totalDegree` bounds the proportion of the points of
`S ^ n` at which a nonzero polynomial in the variables `Fin n` vanishes by `totalDegree / |S|`.
`MvPolynomial.schwartz_zippel_totalDegree_fintype` transports it to the variables of any finite
type `σ`, by renaming along `Fintype.equivFin σ`. For `n` variables over a finite domain with `q`
elements it reads `#zeros * q ≤ d * q ^ n` (`MvPolynomial.card_filter_eval_eq_zero_mul_card_le`).
A nonzero polynomial of total degree below `|S|` does not vanish on all of `S ^ σ`
(`Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card`), a consequence of
Mathlib's `MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`.

This module also bounds determinants of matrices of multivariate polynomials: a determinant with
entries of total degree at most `d` has total degree at most the matrix size times `d`
(`Cslib.ForMathlib.MvPolynomial.totalDegree_det_le`), and perturbing each entry only below degree
`d` preserves all coefficients at or above that maximal determinant degree
(`MvPolynomial.coeff_det_eq_of_totalDegree_sub_lt`), adapted from
[lean-canny](https://github.com/edemaine/lean-canny/blob/970f28a5ecefc1327402ade16c068aa4b1b2c183/LeanCanny/CountingHierarchy/DeterminantTopDegree.lean).

## Main results

* `MvPolynomial.schwartz_zippel_totalDegree_fintype`: the Schwartz–Zippel lemma for variables
  indexed by a finite type.
* `MvPolynomial.card_filter_eval_eq_zero_piFinset_mul_card_le`,
  `MvPolynomial.card_filter_eval_eq_zero_mul_card_le`: its division-free counting form over an
  arbitrary finite grid `S ^ n` and over a finite domain.
* `MvPolynomial.card_le_two_mul_card_filter_eval_ne_zero`: when `2 * P.totalDegree ≤ Fintype.card ι`
  for a finite sample domain `ι` injected into an integral domain, at least half of `Fin n → ι`
  avoids the zero locus of a nonzero polynomial `P`.
* `Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card`: a nonzero polynomial
  of total degree below `|S|` has a nonzero value at a point of `S ^ σ`.
* `Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero`: a nonzero polynomial over an infinite
  integral domain does not vanish identically.
* `Cslib.ForMathlib.MvPolynomial.totalDegree_det_le`,
  `MvPolynomial.coeff_det_eq_of_totalDegree_sub_lt`: total-degree bound and top-degree coefficient
  stability for determinants of polynomial matrices.
-/

public section

namespace MvPolynomial

open Finset Fintype

/-- The **Schwartz–Zippel lemma** for variables indexed by a finite type `σ`: a nonzero polynomial
over an integral domain vanishes on at most a `totalDegree / |S|` proportion of the points of
`S ^ σ`. -/
theorem schwartz_zippel_totalDegree_fintype {R σ : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] [Fintype σ] [DecidableEq σ] {p : MvPolynomial σ R} (hp : p ≠ 0)
    (S : Finset R) :
    #{f ∈ piFinset fun _ : σ => S | eval f p = 0} / (#S ^ card σ : ℚ≥0) ≤
      p.totalDegree / #S := by
  set e := equivFin σ
  have hp' : rename e p ≠ 0 := fun h => hp (rename_injective _ e.injective (by rw [h, map_zero]))
  have hdeg : (rename e p).totalDegree = p.totalDegree := totalDegree_renameEquiv e p
  have hsz := schwartz_zippel_totalDegree hp' S
  rw [hdeg] at hsz
  convert hsz using 3
  refine card_equiv (Equiv.arrowCongr e (Equiv.refl R)) fun f => ?_
  change f ∈ (_ : Finset _) ↔ f ∘ e.symm ∈ (_ : Finset _)
  simp only [mem_filter, mem_piFinset, eval_rename, Function.comp_assoc, e.symm_comp_self,
    Function.comp_id, Function.comp_apply]
  exact and_congr ⟨fun h i => h _, fun h i => by simpa only [e.symm_apply_apply] using h (e i)⟩
    Iff.rfl

/-- The **Schwartz–Zippel lemma** over an arbitrary finite subset `S` of an integral domain, in
division-free counting form: a nonzero polynomial in `n` variables of total degree at most `d`
vanishes on at most `d * |S| ^ n / |S|` points of `S ^ n`, stated as
`#zeros * |S| ≤ d * |S| ^ n`. -/
theorem card_filter_eval_eq_zero_piFinset_mul_card_le {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {n d : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (hd : p.totalDegree ≤ d)
    (S : Finset R) :
    #{x ∈ piFinset fun _ : Fin n => S | eval x p = 0} * #S ≤ d * #S ^ n := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hS : (0 : ℚ≥0) < #S := by exact_mod_cast hne.card_pos
    have hsz := schwartz_zippel_totalDegree hp S
    rw [div_le_div_iff₀ (pow_pos hS n) hS] at hsz
    exact_mod_cast hsz.trans (by gcongr : (p.totalDegree : ℚ≥0) * #S ^ n ≤ d * #S ^ n)

theorem card_filter_eval_eq_zero_mul_card_le {R : Type*} [CommRing R] [IsDomain R] [Fintype R]
    [DecidableEq R] {n d : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (hd : p.totalDegree ≤ d) :
    #{x | eval x p = 0} * card R ≤ d * card R ^ n := by
  simpa only [piFinset_univ, card_univ] using
    card_filter_eval_eq_zero_piFinset_mul_card_le hp hd univ

/-- Two distinct polynomials of individual degree at most `d` in `n` variables
can agree on at most a fraction `n * d / |R|` of the evaluation points. -/
theorem card_filter_eval_eq_mul_card_le {R : Type*} [CommRing R] [IsDomain R] [Fintype R]
    [DecidableEq R] {n d : ℕ} {p q : MvPolynomial (Fin n) R} (hne : p ≠ q)
    (hp : ∀ i, p.degreeOf i ≤ d) (hq : ∀ i, q.degreeOf i ≤ d) :
    #{x | eval x p = eval x q} * card R ≤ (n * d) * card R ^ n := by
  have hdeg : (p - q).totalDegree ≤ n * d :=
    (totalDegree_le_card_mul_of_degreeOf_le fun i =>
      (degreeOf_sub_le i _ _).trans (max_le (hp i) (hq i))).trans_eq (by rw [Fintype.card_fin])
  simpa only [map_sub, sub_eq_zero] using
    card_filter_eval_eq_zero_mul_card_le (sub_ne_zero.mpr hne) hdeg

/-- Division-free Schwartz–Zippel nonzero lower bound over a finite product grid `S ^ n`: when
`2 * P.totalDegree ≤ S.card`, at least half the points of `S ^ n` satisfy `eval x P ≠ 0`. -/
private theorem card_piFinset_le_two_mul_card_filter_eval_ne_zero
    {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {P : MvPolynomial (Fin n) R} (hP : P ≠ 0) {S : Finset R}
    (hdeg : 2 * P.totalDegree ≤ S.card) :
    S.card ^ n ≤ 2 * #{x ∈ piFinset fun _ : Fin n => S | eval x P ≠ 0} := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · cases n with
    | zero =>
      have hC : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by simpa using hdeg)
      have hne : eval (0 : Fin 0 → R) P ≠ 0 := by
        rw [hC, eval_C]
        exact fun h0 => hP (by rw [hC, h0, map_zero])
      have hpos : 0 < #{x ∈ piFinset fun _ : Fin 0 => (∅ : Finset R) | eval x P ≠ 0} :=
        Finset.card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_piFinset.mpr fun i => i.elim0, hne⟩⟩
      simp only [Finset.card_empty, pow_zero]
      omega
    | succ n => simp
  · set z := #{x ∈ piFinset fun _ : Fin n => S | eval x P = 0}
    have hzero : z * #S ≤ P.totalDegree * #S ^ n :=
      card_filter_eval_eq_zero_piFinset_mul_card_le hP le_rfl S
    have hsplit : z + #{x ∈ piFinset fun _ : Fin n => S | eval x P ≠ 0} = #S ^ n := by
      rw [Finset.card_filter_add_card_filter_not, card_piFinset, prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hmul : 2 * z * #S ≤ #S ^ n * #S := calc
      2 * z * #S = 2 * (z * #S) := by ring
      _ ≤ 2 * (P.totalDegree * #S ^ n) := Nat.mul_le_mul_left 2 hzero
      _ = (2 * P.totalDegree) * #S ^ n := by ring
      _ ≤ #S * #S ^ n := Nat.mul_le_mul_right _ hdeg
      _ = #S ^ n * #S := Nat.mul_comm _ _
    have h2z : 2 * z ≤ #S ^ n := Nat.le_of_mul_le_mul_right hmul hS.card_pos
    omega

/-- Division-free Schwartz–Zippel nonzero lower bound over a finite sample domain `ι` injected into
an integral domain `R`: if `2 * P.totalDegree ≤ Fintype.card ι`, at least half of `Fin n → ι`
avoids the zero locus of `P`. -/
theorem card_le_two_mul_card_filter_eval_ne_zero
    {n : ℕ} {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R] [DecidableEq R]
    {P : MvPolynomial (Fin n) R} (hP : P ≠ 0) {g : ι → R} (hg : Function.Injective g)
    (hdeg : 2 * P.totalDegree ≤ Fintype.card ι) :
    (Fintype.card ι) ^ n ≤
      2 * #{v : Fin n → ι | MvPolynomial.eval (fun i => g (v i)) P ≠ 0} := by
  classical
  let S : Finset R := univ.image g
  have hS_card : #S = card ι := (card_image_of_injective _ hg).trans Finset.card_univ
  have hbase := card_piFinset_le_two_mul_card_filter_eval_ne_zero hP (hS_card ▸ hdeg)
  let emb : (Fin n → ι) → (Fin n → R) := fun v i => g (v i)
  have hemb : Function.Injective emb := fun _ _ h => _root_.funext fun i => hg (congrFun h i)
  have himage : (univ.filter fun v : Fin n → ι => eval (emb v) P ≠ 0).image emb =
      (piFinset fun _ : Fin n => S).filter fun x => eval x P ≠ 0 := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_piFinset, S]
    refine ⟨fun ⟨v, hv, h⟩ => h ▸ ⟨fun i => ⟨v i, rfl⟩, hv⟩, fun ⟨hx, hne⟩ => ?_⟩
    choose v hv using hx
    have hev : emb v = x := _root_.funext hv
    exact ⟨v, hev.symm ▸ hne, hev⟩
  rw [← himage, card_image_of_injective _ hemb] at hbase
  exact hS_card ▸ hbase

end MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Finset Fintype

/-- A nonzero polynomial over an integral domain whose total degree is below `|S|` has a nonzero
value at some point of `S ^ σ`. -/
theorem exists_eval_ne_zero_of_totalDegree_lt_card {R σ : Type*} [CommRing R] [IsDomain R]
    [Finite σ] {p : MvPolynomial σ R} (hp : p ≠ 0) {S : Finset R} (hS : p.totalDegree < #S) :
    ∃ x : σ → R, (∀ i, x i ∈ S) ∧ eval x p ≠ 0 := by
  by_contra! h
  exact hp (eq_zero_of_eval_zero_at_prod_finset p (fun _ => S)
    (fun i => (degreeOf_le_totalDegree p i).trans_lt hS) h)

/-- A nonzero multivariate polynomial over an infinite integral domain does not vanish
identically. -/
theorem exists_eval_ne_zero {R σ : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {p : MvPolynomial σ R} (hp : p ≠ 0) : ∃ x : σ → R, eval x p ≠ 0 := by
  by_contra! h
  exact hp (funext fun x => (h x).trans (map_zero _).symm)

/-- A determinant of polynomials of total degree at most `d` has total degree at most
`|ι| * d`. -/
theorem totalDegree_det_le {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ R)) (d : ℕ) (hA : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ card ι * d := by
  rw [Matrix.det_apply]
  total_degree

end Cslib.ForMathlib.MvPolynomial

namespace MvPolynomial

open Finset Fintype

section Determinant

open scoped BigOperators

variable {A σ κ : Type*} [CommRing A]

/-- Perturbing each factor below degree `d` changes a nonempty product
 only below its maximal possible degree. -/
private theorem product_difference_degree_lt (s : Finset κ) (hs : s.Nonempty)
    (f g : κ → MvPolynomial σ A) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d)
    (hg : ∀ i ∈ s, (g i).totalDegree ≤ d)
    (hd : ∀ i ∈ s, (f i - g i).totalDegree < d) :
    ((∏ i ∈ s, f i) - ∏ i ∈ s, g i).totalDegree < s.card * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    have hda := hd a (Finset.mem_insert_self _ _)
    by_cases hs0 : s = ∅
    · subst s
      simpa using hda
    · have hf' : ∀ i ∈ s, (f i).totalDegree ≤ d := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsub := ih (Finset.ne_empty_iff_nonempty.mp hs0) hf'
        (fun i hi => hg i (Finset.mem_insert_of_mem hi))
        fun i hi => hd i (Finset.mem_insert_of_mem hi)
      have heq : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
          (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by ring
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
        Nat.add_mul, one_mul, heq]
      have hp := totalDegree_finsetProd_le_card_mul hf'
      have hga := hg a (Finset.mem_insert_self _ _)
      grw [totalDegree_add, totalDegree_mul, totalDegree_mul, hp]
      omega

/-- Lower-degree changes to matrix entries preserve all coefficients at
 the maximal determinant degree. -/
theorem coeff_det_eq_of_totalDegree_sub_lt {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) (MvPolynomial σ A))
    (d : ℕ) (hM : ∀ i j, (M i j).totalDegree ≤ d)
    (hN : ∀ i j, (N i j).totalDegree ≤ d)
    (hd : ∀ i j, (M i j - N i j).totalDegree < d)
    (e : σ →₀ ℕ) (he : n * d ≤ e.degree) : M.det.coeff e = N.det.coeff e := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : 0 < n * d := Nat.mul_pos (by omega)
      (lt_of_le_of_lt (Nat.zero_le _) (hd ⟨0, by omega⟩ ⟨0, by omega⟩))
    have hdeg : (M.det - N.det).totalDegree < n * d := by
      rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
      refine (totalDegree_finsetSum_le (d := n * d - 1) fun π _ => ?_).trans_lt (by omega)
      rw [← smul_sub]
      refine (totalDegree_smul_le _ _).trans ?_
      have hb := product_difference_degree_lt Finset.univ
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j => M (π j) j) (fun j => N (π j) j) d
        (fun j _ => hM (π j) j) (fun j _ => hN (π j) j) (fun j _ => hd (π j) j)
      simp only [Finset.card_univ, Fintype.card_fin] at hb; omega
    simpa only [AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero] using
      coeff_eq_zero_of_totalDegree_lt (hdeg.trans_le he)

end Determinant

end MvPolynomial
