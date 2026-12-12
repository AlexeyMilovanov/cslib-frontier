/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import CslibFrontier.Computability.PCP.ReedSolomonRowDomains
public import Mathlib.Algebra.Polynomial.Bivariate
import CslibFrontier.Foundations.Algebra.Polynomial.BivariateSwap
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Data.Code.SudanInterpolant
import CslibFrontier.Foundations.RingTheory.Polynomial.BivariateDegreeSplitting
import CslibFrontier.Foundations.RingTheory.Polynomial.BivariateResultant
import Mathlib.FieldTheory.Finiteness

/-!
# Reed–Solomon rows and columns extending a word

A polynomial of degree below `q.natDegree * k` admits a bivariate evaluation table
that agrees with its evaluations on the graph of `q`. Its rows have degree below
`q.natDegree` and its columns have degree below `k`. The rows and columns can be
restricted to different evaluation sets. For the basis split in the additive
recursion, the table gives codewords at the cutoffs derived from the domain sizes.

This is the construction of the honest evaluation table in the proof of
[BenSassonSudan2008], Proposition 6.10, using the degree bounds in (6.7).
When every row and column on a product domain is a codeword, interpolation recovers
a single polynomial with both degree bounds. For approximate agreement, the row
distance bound transfers a bivariate fit on the common columns to an enlarged row.
With few disagreements on a product domain, a vanishing polynomial makes the
products with the row and column fits agree and admit one bivariate interpolant.
Dividing by the vanishing polynomial then recovers a bivariate fit that matches
whole row and column polynomials outside the exceptional slices. When the strict degree
cutoffs are at most a quarter of their respective side lengths, the univariate distance
bound controls the pointwise error by the number of disagreements between the supplied fits.
Consequently, fitting an arbitrary table separately by rows and by columns bounds
its distance to one bivariate polynomial with both cutoffs.
-/

public section

namespace Cslib.PCP

open Polynomial Code Module
open scoped Polynomial.Bivariate

variable {F : Type*} [Field F]

private theorem degree_eval_C_lt_of_coeff_degree_lt (Q : F[X][Y]) (y : F) {d : ℕ}
    (hcoeff : ∀ i, (Q.coeff i).degree < d) : (Q.eval (C y)).degree < d := by
  rw [eval_eq_sum, Polynomial.sum]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun i _ => ?_)
  have := hcoeff i
  compute_degree!

/-- Transfer a bivariate fit on the common columns `A` to the enlarged row `B`, using a
low-degree fit `p` on `B`. Two distinct row polynomials disagree on at least three quarters of
`A`, and `B` has at most twice as many points. This is a row estimate for the extension step
in [BenSassonSudan2008], §6.4, Step 2. -/
theorem hammingDist_evalEval_row_le_of_row_fit [DecidableEq F] (A B : Finset F) {d : ℕ}
    (hcore : 4 * d ≤ A.card) (hrow : B.card ≤ 2 * A.card)
    (f : F → F) (p : F[X]) (Q : F[X][Y]) (y : F)
    (hp : p.degree < d) (hQ : ∀ i, (Q.coeff i).degree < d) :
    hammingDist (fun x : B => f x) (fun x : B => Q.evalEval x y) ≤
      hammingDist (fun x : B => f x) (fun x : B => p.eval x) +
        3 * (hammingDist (fun x : A => f x) (fun x : A => p.eval x) +
          hammingDist (fun x : A => f x) (fun x : A => Q.evalEval x y)) := by
  let q := Q.eval (C y)
  have hq : q.degree < d := degree_eval_C_lt_of_coeff_degree_lt Q y hQ
  change hammingDist _ (fun x : B => q.eval (x : F)) ≤
    _ + 3 * (_ + hammingDist _ (fun x : A => q.eval (x : F)))
  by_cases heq : p = q
  · rw [heq]
    exact Nat.le_add_right _ _
  have hne : (fun x : A => p.eval (x : F)) ≠ (fun x : A => q.eval (x : F)) := by
    intro hagree
    have hd : (d : WithBot ℕ) ≤ A.card := Nat.cast_le.mpr (by omega)
    exact heq (eq_of_degrees_lt_of_eval_finset_eq A (hp.trans_le hd) (hq.trans_le hd)
      (fun x hx => congrFun hagree ⟨x, hx⟩))
  have hsep : A.card - d + 1 ≤
      hammingDist (fun x : A => p.eval (x : F)) (fun x : A => q.eval (x : F)) := by
    rw [← Fintype.card_coe A, ← Nat.cast_le (α := ℕ∞)]
    exact (le_minDist_reedSolomon Subtype.val_injective d).trans
      (minDist_le_hammingDist (eval_mem_reedSolomon Subtype.val hp)
        (eval_mem_reedSolomon Subtype.val hq) hne)
  have htriangle := hammingDist_triangle (fun x : A => p.eval (x : F)) (fun x : A => f x)
    (fun x : A => q.eval (x : F))
  rw [hammingDist_comm (fun x : A => p.eval (x : F)) (fun x : A => f x)] at htriangle
  have hmax : hammingDist (fun x : B => p.eval (x : F)) (fun x : B => q.eval (x : F)) ≤ B.card :=
    Fintype.card_coe B ▸ hammingDist_le_card_fintype
  exact (hammingDist_triangle _ (fun x : B => p.eval (x : F)) _).trans
    (Nat.add_le_add_left (by omega) _)

private theorem evalEval_on_graph (Q : F[X][Y]) (q : F[X]) (z : F) :
    Q.evalEval z (q.eval z) = (Q.eval q).eval z := by
  rw [← eval₂_evalRingHom]
  change Q.eval₂ (evalRingHom z) (q.eval z) =
    evalRingHom z (Q.eval₂ (RingHom.id _) q)
  rw [hom_eval₂, RingHom.comp_id]
  rfl

/-- A polynomial of degree below `q.natDegree * k` extends along the graph of a positive-degree
`q` to a table with Reed–Solomon rows of degree cutoff `q.natDegree` and columns of degree
cutoff `k`. The same table works on every choice of row and column evaluation sets. -/
theorem exists_reedSolomon_rows_columns (p q : F[X]) (hq : 0 < q.natDegree) {k : ℕ}
    (hp : p.natDegree < q.natDegree * k) :
    ∃ table : F → F → F,
      (∀ z, table z (q.eval z) = p.eval z) ∧
      (∀ y (S : Set F), (fun x : S => table x y) ∈ reedSolomon Subtype.val q.natDegree) ∧
      (∀ x (S : Set F), (fun y : S => table x y) ∈ reedSolomon Subtype.val k) := by
  obtain ⟨Q, ⟨heval, _, hcoeff⟩, _⟩ := existsUnique_eval_eq_of_natDegree_pos hq p
  have hqne : q ≠ 0 := ne_zero_of_degree_gt (natDegree_pos_iff_degree_pos.mp hq)
  have hrow (i : ℕ) : (Q.coeff i).degree < q.natDegree := by
    rw [← degree_eq_natDegree hqne]
    exact hcoeff i
  have hcolumn : Q.degree < ↑k := (degree_eval_lt_mul_iff hq Q hcoeff k).1 <|
    heval ▸ degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp)
  refine ⟨fun x y => Q.evalEval x y, ?_, ?_, ?_⟩
  · exact fun z => (evalEval_on_graph Q q z).trans (congrArg (eval z) heval)
  · intro y S
    exact eval_mem_reedSolomon Subtype.val (degree_eval_C_lt_of_coeff_degree_lt Q y hrow)
  · intro x S
    refine mem_reedSolomon.2 ⟨Q.map (evalRingHom x), ?_, ?_⟩
    · exact degree_map_le.trans_lt hcolumn
    · funext y
      exact map_evalRingHom_eval x y Q

private theorem two_pow_div_eight_eq {k : ℕ} (hk : 5 ≤ k) :
    2 ^ k / 8 = 2 ^ (k / 2) * (2 ^ (k - k / 2) / 8) := by
  have hsplit : k / 2 + (k - k / 2) = k := by omega
  have hdvd : 8 ∣ 2 ^ (k - k / 2) := Nat.pow_dvd_pow 2 (by omega : 3 ≤ k - k / 2)
  rw [← Nat.mul_div_assoc _ hdvd, ← pow_add, hsplit]

/-- The one-eighth cutoffs for the additive split, expressed in terms of the input dimension. -/
theorem additive_rowColumn_cutoffs [Algebra (ZMod 2) F]
    [FiniteDimensional (ZMod 2) F] {k : ℕ} (v : Fin k → F)
    (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k) :
    let split := reedSolomonSplitOfBasis v hk
    (∀ label, Nat.card (split.rowSpace label) / 8 = 2 ^ (k / 2)) ∧
      Nat.card split.columnSpace / 8 = 2 ^ (k - k / 2) / 8 := by
  intro split
  obtain ⟨_, _, _, _, hrows, hcolumns⟩ := reedSolomon_row_column_domains_of_basis v hv hk
  constructor
  · intro label
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hrows label, Nat.card_zmod,
      pow_add, show (2 : ℕ) ^ 3 = 8 by decide, Nat.mul_div_cancel _ (by decide : 0 < 8)]
  · rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hcolumns, Nat.card_zmod]

/-- The honest table for the additive Reed–Solomon recursion. On the original graph
it agrees with the input polynomial, and each recursive row or column is a codeword
at the cutoff given by one eighth of the corresponding domain size. This is the
table construction in the proof of [BenSassonSudan2008], Proposition 6.10. -/
theorem exists_additive_reedSolomon_recursive_table [Algebra (ZMod 2) F]
    [FiniteDimensional (ZMod 2) F] {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k)
    (p : F[X]) (hp : p.natDegree < 2 ^ k / 8) :
    let split := reedSolomonSplitOfBasis v hk
    let q := split.vertical
    let rows := split.rowSpace
    let columns := split.columnSpace
    ∃ table : F → F → F,
      (∀ z ∈ Submodule.span (ZMod 2) (Set.range v), table z (q.eval z) = p.eval z) ∧
      (∀ label ∈ split.rowLabels, (fun x : rows label => table x (q.eval label)) ∈
        reedSolomon Subtype.val (Nat.card (rows label) / 8)) ∧
      (∀ x ∈ split.columnLabels, (fun y : columns => table x y) ∈
        reedSolomon Subtype.val (Nat.card columns / 8)) := by
  intro split q rows columns
  let b : Fin (k / 2) → F := fun j => v (Fin.castLE (by omega) j)
  obtain ⟨hrows, hcolumns⟩ := additive_rowColumn_cutoffs v hv hk
  have hq : q.natDegree = 2 ^ (k / 2) := natDegree_subspacePoly b
  have hdiv : 2 ^ k / 8 = q.natDegree * (2 ^ (k - k / 2) / 8) :=
    hq.symm ▸ two_pow_div_eight_eq hk
  have hpos : 0 < q.natDegree := hq ▸ Nat.two_pow_pos _
  obtain ⟨table, hagree, hrow, hcol⟩ :=
    exists_reedSolomon_rows_columns p q hpos (hdiv ▸ hp)
  refine ⟨table, fun z _ => hagree z, ?_, ?_⟩
  · intro label _
    rw [hrows label, ← hq]
    exact hrow (q.eval label) (rows label)
  · intro x _
    rw [hcolumns]
    exact hcol x columns

/-- Restrict a low-bidegree polynomial to the additive split's input graph to obtain a
Reed–Solomon codeword. This is the degree step in [BenSassonSudan2008], §6.4, Step 3. -/
theorem evalEval_additiveGraph_mem_reedSolomon [Algebra (ZMod 2) F] {k : ℕ}
    (v : Fin k → F) (hk : 5 ≤ k) (Q : F[X][Y])
    (hcoeff : ∀ i, (Q.coeff i).degree < ↑(2 ^ (k / 2) : ℕ))
    (hdegree : Q.degree < ↑(2 ^ (k - k / 2) / 8 : ℕ)) :
    let q := (reedSolomonSplitOfBasis v hk).vertical
    ∀ S : Set F, (fun z : S => Q.evalEval (z : F) (q.eval (z : F))) ∈
      reedSolomon Subtype.val (2 ^ k / 8) := by
  intro q S
  let b : Fin (k / 2) → F := fun j => v (Fin.castLE (by omega) j)
  have hq : q.natDegree = 2 ^ (k / 2) := natDegree_subspacePoly b
  have hpos : 0 < q.natDegree := hq ▸ Nat.two_pow_pos _
  have hqne : q ≠ 0 := ne_zero_of_degree_gt (natDegree_pos_iff_degree_pos.mp hpos)
  refine mem_reedSolomon.2 ⟨Q.eval q, ?_, funext fun z => (evalEval_on_graph Q q z).symm⟩
  rw [two_pow_div_eight_eq hk, ← hq]
  apply (degree_eval_lt_mul_iff hpos Q ?_ _).2 hdegree
  simpa only [degree_eq_natDegree hqne, hq] using hcoeff

/-- A table on a product set whose rows and columns are Reed–Solomon codewords is the
evaluation of one polynomial with both degree cutoffs. Interpolate from a set of `a`
columns, each represented by a polynomial of degree below `b`. -/
theorem exists_bivariate_of_reedSolomon_rows_columns (A B : Finset F) (a b : ℕ)
    (ha : a ≤ A.card) (table : F → F → F)
    (hrow : ∀ y : B, (fun x : A => table x y) ∈ reedSolomon Subtype.val a)
    (hcol : ∀ x : A, (fun y : B => table x y) ∈ reedSolomon Subtype.val b) :
    ∃ Q : F[X][Y], (∀ i, (Q.coeff i).degree < ↑a) ∧ Q.degree < ↑b ∧
      ∀ x ∈ A, ∀ y ∈ B, Q.evalEval x y = table x y := by
  classical
  obtain ⟨S, hSA, hcard⟩ := Finset.exists_subset_card_eq ha
  have hid : Set.InjOn (id : F → F) S := fun _ _ _ _ h => h
  choose col hcolDegree hcolEval using fun x => mem_reedSolomon.mp (hcol x)
  let P (x : F) : F[X] := if hx : x ∈ A then col ⟨x, hx⟩ else 0
  let Q : F[X][Y] := ∑ x ∈ S, C (Lagrange.basis S id x) * (P x).map C
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro i
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_map, Nat.cast_withBot]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe a)).2 ?_)
    intro x hx
    rw [← hcard]
    compute_degree
    rw [Lagrange.degree_basis hid hx]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt (Finset.card_pos.mpr ⟨x, hx⟩) Nat.zero_lt_one)
  · unfold Q
    rw [Nat.cast_withBot]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe b)).2 ?_)
    intro x hx
    compute_degree
    simpa only [P, dite_eq_left (hSA hx), Nat.cast_withBot] using hcolDegree ⟨x, hSA hx⟩
  · intro x hx y hy
    obtain ⟨row, hdegree, heval⟩ := mem_reedSolomon.mp (hrow ⟨y, hy⟩)
    have hrowEq : row = Lagrange.interpolate S id (fun i => (P i).eval y) := by
      apply Lagrange.eq_interpolate_of_eval_eq _ hid (hcard.symm ▸ hdegree)
      intro i hi
      rw [show P i = col ⟨i, hSA hi⟩ from dite_eq_left (hSA hi)]
      exact (congrFun heval ⟨i, hSA hi⟩).trans (congrFun (hcolEval ⟨i, hSA hi⟩) ⟨y, hy⟩).symm
    have hQrow : Q.eval (C y) = row := by
      rw [hrowEq, Lagrange.interpolate_apply]
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_map_apply, mul_comm]
    rw [evalEval, hQrow]
    exact congrFun heval ⟨x, hx⟩

/-- When the grid disagreements are fewer than `eX * eY`, a nonzero locator `E` with
those degree cutoffs makes the multiplied row and column polynomials agree. If the
grid has enough points for the resulting degree bounds, all those products are
the restrictions of one bivariate polynomial `N`. This is the interpolation step
toward the common-grid proximity bound of [BenSassonSudan2008], §6.6. -/
theorem exists_bivariate_locator_mul_slices [DecidableEq F] (A B : Finset F) (rows cols : F → F[X])
    {a b eX eY : ℕ} (hrow : ∀ y ∈ B, (rows y).degree < a)
    (hcol : ∀ x ∈ A, (cols x).degree < b)
    (ha : eX + a ≤ A.card) (hb : eY + b ≤ B.card)
    (hbad : ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ (cols z.1).eval z.2).card < eX * eY) :
    ∃ E N : F[X][Y], E ≠ 0 ∧ (∀ j, (E.coeff j).degree < eX) ∧ E.degree < eY ∧
      (∀ j, (N.coeff j).degree < ↑(eX + a)) ∧ N.degree < ↑(eY + b) ∧
      (∀ y ∈ B, N.eval (C y) = E.eval (C y) * rows y) ∧
      (∀ x ∈ A, N.map (evalRingHom x) = E.map (evalRingHom x) * cols x) := by
  obtain ⟨E, hE, hEX, hEY, hzero⟩ :=
    Polynomial.Bivariate.exists_ne_zero_evalEval_eq_zero_of_card_lt _ hbad
  let row (y : F) := E.eval (C y) * rows y
  let col (x : F) := E.map (evalRingHom x) * cols x
  have hrowDeg (y : F) (hy : y ∈ B) : (row y).degree < ↑(eX + a) :=
    degree_mul_lt_add_of_lt_of_le (degree_eval_C_lt_of_coeff_degree_lt E y hEX) (hrow y hy).le
  have hcolDeg (x : F) (hx : x ∈ A) : (col x).degree < ↑(eY + b) :=
    degree_mul_lt_add_of_lt_of_le (degree_map_le.trans_lt hEY) (hcol x hx).le
  have hagree (x : F) (hx : x ∈ A) (y : F) (hy : y ∈ B) : (row y).eval x = (col x).eval y := by
    unfold row col
    rw [eval_mul, eval_mul, map_evalRingHom_eval]
    change E.evalEval x y * (rows y).eval x = E.evalEval x y * (cols x).eval y
    by_cases heq : (rows y).eval x = (cols x).eval y
    · rw [heq]
    · have hz := hzero (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, heq⟩)
      rw [hz, zero_mul, zero_mul]
  obtain ⟨N, hNX, hNY, hN⟩ := exists_bivariate_of_reedSolomon_rows_columns A B _ _ ha
    (fun x y => (row y).eval x)
    (fun y => eval_mem_reedSolomon Subtype.val (hrowDeg y y.property))
    (fun x => mem_reedSolomon.mpr ⟨col x, hcolDeg x x.property,
      funext fun y => (hagree x x.property y y.property).symm⟩)
  refine ⟨E, N, hE, hEX, hEY, hNX, hNY, ?_, ?_⟩
  · intro y hy
    exact eq_of_degrees_lt_of_eval_finset_eq A
      ((degree_eval_C_lt_of_coeff_degree_lt N y hNX).trans_le (Nat.cast_le.mpr ha))
      ((hrowDeg y hy).trans_le (Nat.cast_le.mpr ha)) (fun x hx => hN x hx y hy)
  · intro x hx
    apply eq_of_degrees_lt_of_eval_finset_eq B
      (degree_map_le.trans_lt (hNY.trans_le (Nat.cast_le.mpr hb)))
      ((hcolDeg x hx).trans_le (Nat.cast_le.mpr hb))
    intro y hy
    rw [map_evalRingHom_eval, hN x hx y hy]
    exact hagree x hx y hy

/-- If the row and column fits disagree at fewer than `eX * eY` grid points, the
same bivariate polynomial fits all but at most `eY - 1` rows and `eX - 1` columns,
provided the two interpolant degree bounds divided by the corresponding grid sizes
sum to less than one. The degree cutoffs `a` and `b` are positive. This is a slice
agreement step toward the product-set proximity estimate in [BenSassonSudan2008], §6.6. -/
theorem exists_bivariate_agree_on_grid_slices [DecidableEq F] (A B : Finset F)
    (rows cols : F → F[X])
    {a b eX eY : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hrow : ∀ y ∈ B, (rows y).degree < a) (hcol : ∀ x ∈ A, (cols x).degree < b)
    (hsize : (eX + a - 1) * B.card + (eY + b - 1) * A.card < A.card * B.card)
    (hbad : ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ (cols z.1).eval z.2).card < eX * eY) :
    ∃ Q : F[X][Y], (∀ j, (Q.coeff j).degree < a) ∧ Q.degree < b ∧
      B.card - (eY - 1) ≤ (B.filter fun y => Q.eval (C y) = rows y).card ∧
      A.card - (eX - 1) ≤ (A.filter fun x => Q.map (evalRingHom x) = cols x).card := by
  have hA : eX + a ≤ A.card := by
    have := Nat.lt_of_mul_lt_mul_right ((Nat.le_add_right _ _).trans_lt hsize)
    omega
  have hB : eY + b ≤ B.card := by
    have h := (Nat.le_add_left _ _).trans_lt hsize
    rw [Nat.mul_comm (eY + b - 1)] at h
    have := Nat.lt_of_mul_lt_mul_left h
    omega
  obtain ⟨E, N, hE, hEX, hEY, hNX, hNY, hNrow, hNcol⟩ :=
    exists_bivariate_locator_mul_slices A B rows cols hrow hcol hA hB hbad
  have hEdegX := (Bivariate.natDegree_swap_le_iff E _).2 fun j =>
    natDegree_le_pred_of_degree_lt (hEX j)
  have hEdegY := natDegree_le_pred_of_degree_lt hEY
  obtain ⟨Q, _, hQX, hQY, hQcol, hQrow⟩ := Bivariate.exists_quotient_of_slice_mul
    (rX := a - 1) (rY := b - 1) A B hE
    ((Bivariate.natDegree_swap_le_iff N _).2 fun j => natDegree_le_pred_of_degree_lt (hNX j))
    (natDegree_le_pred_of_degree_lt hNY) hsize (by omega) (by omega)
    (fun x hx => ⟨natDegree_le_pred_of_degree_lt (hcol x hx), hNcol x hx⟩)
    (fun y hy => ⟨natDegree_le_pred_of_degree_lt (hrow y hy), hNrow y hy⟩)
  refine ⟨Q, fun j => degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_),
    degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega)), ?_, ?_⟩
  · have := (Bivariate.natDegree_swap_le_iff Q _).1 hQX j
    omega
  · have hcount : B.card - E.natDegree ≤ (B.filter fun y => E.eval (C y) ≠ 0).card := by
      simpa only [Bivariate.swap_swap_apply, ← Bivariate.eval_C_eq_map_swap] using
        Bivariate.card_sub_natDegree_swap_le_filter_map_ne_zero B
          ((map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).2 hE)
    exact (Nat.sub_le_sub_left hEdegY _).trans (hcount.trans
      (Finset.card_le_card (Finset.monotone_filter_right B hQrow)))
  · exact (Nat.sub_le_sub_left hEdegX _).trans
      ((Bivariate.card_sub_natDegree_swap_le_filter_map_ne_zero A hE).trans
        (Finset.card_le_card (Finset.monotone_filter_right A hQcol)))

private theorem card_filter_eval_ne_le_twice [DecidableEq F] (A S : Finset F)
    (hSA : S ⊆ A) {p q : F[X]} {d : ℕ} (hp : p.degree < d) (hq : q.degree < d)
    (hsize : A.card ≤ 2 * (S.card - (d - 1))) (f : F → F)
    (hf : ∀ x ∈ S, q.eval x = f x) :
    (A.filter fun x => p.eval x ≠ q.eval x).card ≤ 2 * (A.filter fun x => p.eval x ≠ f x).card := by
  by_cases heq : p = q
  · simp [heq]
  have hagree : (S.filter fun x => p.eval x = q.eval x).card ≤ d - 1 := by
    have h := card_filter_eval_eq_eval_le (ι := S) Subtype.val_injective
      (natDegree_le_pred_of_degree_lt hp) (natDegree_le_pred_of_degree_lt hq) heq
    rw [Finset.univ_eq_attach, Finset.filter_attach (fun x => p.eval x = q.eval x) S,
      Finset.card_map, Finset.card_attach] at h
    exact h
  have hsep := Finset.card_filter_add_card_filter_not (s := S) (fun x => p.eval x = q.eval x)
  change _ + (S.filter fun x => p.eval x ≠ q.eval x).card = S.card at hsep
  have hsub : (S.filter fun x => p.eval x ≠ q.eval x) ⊆ (A.filter fun x => p.eval x ≠ f x) := by
    intro x hx
    obtain ⟨hxS, hne⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hSA hxS, hf x hxS ▸ hne⟩
  exact (Finset.card_filter_le _ _).trans (hsize.trans (Nat.mul_le_mul_left _
    ((show S.card - (d - 1) ≤ (S.filter fun x => p.eval x ≠ q.eval x).card by omega).trans
      (Finset.card_le_card hsub))))

/-- A common low-degree fit whose pointwise distance from each family of slices is at
most twice the distance between those families. The disagreement threshold ensures that
the slice-agreement theorem applies. The half-side degree bounds ensure any different
slice still disagrees on enough of the good coordinates. This is the small-disagreement
step toward the product-set proximity estimate of [BenSassonSudan2008], §6.6. -/
private theorem exists_bivariate_close_to_grid_slices_of_small_disagreement [DecidableEq F]
    (A B : Finset F)
    (rows cols : F → F[X]) {a b eX eY : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hrow : ∀ y ∈ B, (rows y).degree < a) (hcol : ∀ x ∈ A, (cols x).degree < b)
    (hwideA : 2 * (eX + a - 1) < A.card) (hwideB : 2 * (eY + b - 1) < B.card)
    (hbad : ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ (cols z.1).eval z.2).card < eX * eY) :
    let bad := ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ (cols z.1).eval z.2).card
    ∃ Q : F[X][Y], (∀ j, (Q.coeff j).degree < a) ∧ Q.degree < b ∧
      ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ Q.evalEval z.1 z.2).card ≤ 2 * bad ∧
      ((A ×ˢ B).filter fun z => (cols z.1).eval z.2 ≠ Q.evalEval z.1 z.2).card ≤ 2 * bad := by
  dsimp only
  have hsize : (eX + a - 1) * B.card + (eY + b - 1) * A.card < A.card * B.card := by
    nlinarith only [Nat.mul_lt_mul_of_pos_right hwideA (show 0 < B.card by omega),
      Nat.mul_lt_mul_of_pos_right hwideB (show 0 < A.card by omega)]
  obtain ⟨Q, hQX, hQY, hgoodRows, hgoodCols⟩ :=
    exists_bivariate_agree_on_grid_slices A B rows cols ha hb hrow hcol hsize hbad
  let goodRows := B.filter fun y => Q.eval (C y) = rows y
  let goodCols := A.filter fun x => Q.map (evalRingHom x) = cols x
  have hrows : B.card ≤ 2 * (goodRows.card - (b - 1)) := by
    change B.card - (eY - 1) ≤ goodRows.card at hgoodRows
    omega
  have hcols : A.card ≤ 2 * (goodCols.card - (a - 1)) := by
    change A.card - (eX - 1) ≤ goodCols.card at hgoodCols
    omega
  refine ⟨Q, hQX, hQY, ?_, ?_⟩
  · have h := Finset.sum_le_sum (s := B) fun y hy =>
      card_filter_eval_ne_le_twice A goodCols (Finset.filter_subset _ _) (hrow y hy)
        (degree_eval_C_lt_of_coeff_degree_lt Q y hQX) hcols (fun x => (cols x).eval y)
        (fun x hx => by
          change Q.evalEval x y = _
          rw [← map_evalRingHom_eval, (Finset.mem_filter.1 hx).2])
    rw [← Finset.mul_sum] at h
    simpa only [Finset.card_filter, Finset.sum_product_right, evalEval] using h
  · have h := Finset.sum_le_sum (s := A) fun x hx =>
      card_filter_eval_ne_le_twice B goodRows (Finset.filter_subset _ _) (hcol x hx)
        (degree_map_le.trans_lt hQY) hrows (fun y => (rows y).eval x)
        (fun y hy => by rw [map_evalRingHom_eval, evalEval, (Finset.mem_filter.1 hy).2])
    rw [← Finset.mul_sum] at h
    simpa only [Finset.card_filter, Finset.sum_product, map_evalRingHom_eval, ne_comm] using h

/-- For degree cutoffs at most one quarter of the corresponding side lengths, a common
bivariate fit disagrees with each family of slice fits on at most sixteen times the
number of grid points where the families disagree. This bounds the distance to the
common fit in the product-set argument of [BenSassonSudan2008], §6.6. -/
theorem exists_bivariate_close_to_grid_slices [DecidableEq F] (A B : Finset F)
    (rows cols : F → F[X]) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hA : 4 * a ≤ A.card) (hB : 4 * b ≤ B.card)
    (hrow : ∀ y ∈ B, (rows y).degree < a) (hcol : ∀ x ∈ A, (cols x).degree < b) :
    let bad := ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ (cols z.1).eval z.2).card
    ∃ Q : F[X][Y], (∀ j, (Q.coeff j).degree < a) ∧ Q.degree < b ∧
      ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ Q.evalEval z.1 z.2).card ≤ 16 * bad ∧
      ((A ×ˢ B).filter fun z => (cols z.1).eval z.2 ≠ Q.evalEval z.1 z.2).card ≤ 16 * bad := by
  let bad := ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ (cols z.1).eval z.2).card
  let eX := (A.card + 3) / 4
  let eY := (B.card + 3) / 4
  by_cases hsmall : bad < eX * eY
  · have hwideA : 2 * (eX + a - 1) < A.card := by dsimp only [eX]; omega
    have hwideB : 2 * (eY + b - 1) < B.card := by dsimp only [eY]; omega
    obtain ⟨Q, hQX, hQY, hrows, hcols⟩ :=
      exists_bivariate_close_to_grid_slices_of_small_disagreement A B rows cols ha hb hrow hcol
        hwideA hwideB hsmall
    have hscale : 2 * bad ≤ 16 * bad := Nat.mul_le_mul_right _ (by decide)
    exact ⟨Q, hQX, hQY, hrows.trans hscale, hcols.trans hscale⟩
  · have hgrid : (A ×ˢ B).card ≤ 16 * bad := calc
      (A ×ˢ B).card = A.card * B.card := Finset.card_product _ _
      _ ≤ (4 * eX) * (4 * eY) := Nat.mul_le_mul (by dsimp only [eX]; omega)
        (by dsimp only [eY]; omega)
      _ = 16 * (eX * eY) := by ring
      _ ≤ 16 * bad := Nat.mul_le_mul_left _ (Nat.le_of_not_gt hsmall)
    exact ⟨0, by simp, by simp, (Finset.card_filter_le _ _).trans hgrid,
      (Finset.card_filter_le _ _).trans hgrid⟩

private theorem card_filter_ne_triangle {ι β : Type*} [DecidableEq β] (S : Finset ι)
    (f g h : ι → β) :
    (S.filter fun i => f i ≠ h i).card ≤
      (S.filter fun i => f i ≠ g i).card + (S.filter fun i => g i ≠ h i).card := by
  have htriangle := hammingDist_triangle (fun i : S => f i) (fun i : S => g i) (fun i : S => h i)
  rw [hammingDist, hammingDist, hammingDist, Finset.univ_eq_attach,
    Finset.filter_attach (fun i => f i ≠ h i) S, Finset.filter_attach (fun i => f i ≠ g i) S,
    Finset.filter_attach (fun i => g i ≠ h i) S] at htriangle
  simpa only [Finset.card_map, Finset.card_attach] using htriangle

/-- A table on a product set has a common bivariate fit with distance at most seventeen
times the sum of the supplied row and column error counts on that grid. The positive
strict degree cutoffs `a` and `b` satisfy `4 * a ≤ A.card` and `4 * b ≤ B.card`.
This estimate is adapted from [BenSassonSudan2008], Lemma 6.13, which uses minimum
fractional errors over all fits and inclusive degree bounds `d₁ ≤ |A| / 4` and
`d₂ ≤ |B| / 8`. The strict first-axis cutoff here can exclude the lemma's endpoint
when `A.card` is a multiple of four. -/
theorem exists_bivariate_close_to_received_grid [DecidableEq F] (A B : Finset F)
    (table : F → F → F) (rows cols : F → F[X]) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hA : 4 * a ≤ A.card) (hB : 4 * b ≤ B.card)
    (hrow : ∀ y ∈ B, (rows y).degree < a) (hcol : ∀ x ∈ A, (cols x).degree < b) :
    let grid := A ×ˢ B
    let rowErrors := (grid.filter fun z => table z.1 z.2 ≠ (rows z.2).eval z.1).card
    let colErrors := (grid.filter fun z => table z.1 z.2 ≠ (cols z.1).eval z.2).card
    ∃ Q : F[X][Y], (∀ j, (Q.coeff j).degree < a) ∧ Q.degree < b ∧
      (grid.filter fun z => table z.1 z.2 ≠ Q.evalEval z.1 z.2).card ≤
        17 * (rowErrors + colErrors) := by
  dsimp only
  obtain ⟨Q, hQX, hQY, hQrow, _⟩ :=
    exists_bivariate_close_to_grid_slices A B rows cols ha hb hA hB hrow hcol
  have hfam := card_filter_ne_triangle (A ×ˢ B) (fun z => (rows z.2).eval z.1)
    (fun z => table z.1 z.2) (fun z => (cols z.1).eval z.2)
  have htable := card_filter_ne_triangle (A ×ˢ B) (fun z => table z.1 z.2)
    (fun z => (rows z.2).eval z.1) (fun z => Q.evalEval z.1 z.2)
  have hrowSwap : ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ table z.1 z.2) =
      ((A ×ˢ B).filter fun z => table z.1 z.2 ≠ (rows z.2).eval z.1) :=
    Finset.filter_congr fun _ _ => ne_comm
  rw [hrowSwap] at hfam
  exact ⟨Q, hQX, hQY, by omega⟩

/-- If all enlarged rows and common columns are codewords, the additive split's
input graph is a codeword. This is the exact-agreement case of the table argument
in [BenSassonSudan2008], §6.4. -/
theorem mem_reedSolomon_additiveGraph_of_rows_columns [Algebra (ZMod 2) F]
    [FiniteDimensional (ZMod 2) F] {k : ℕ} (v : Fin k → F)
    (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k) (table : F → F → F) :
    let split := reedSolomonSplitOfBasis v hk
    (∀ label : split.rowLabels, (fun x : split.rowSpace label =>
      table x (split.vertical.eval label)) ∈ reedSolomon Subtype.val
        (Nat.card (split.rowSpace label) / 8)) →
    (∀ x : split.columnLabels, (fun y : split.columnSpace => table x y) ∈
      reedSolomon Subtype.val (Nat.card split.columnSpace / 8)) →
    (fun z : Submodule.span (ZMod 2) (Set.range v) => table z (split.vertical.eval z)) ∈
      reedSolomon Subtype.val (2 ^ k / 8) := by
  classical
  intro split hrow hcolumn
  let : Finite F := Module.finite_of_finite (ZMod 2)
  let A := (Set.toFinite (split.columnLabels : Set F)).toFinset
  let B := (Set.toFinite (split.columnSpace : Set F)).toFinset
  have hA {x : F} : x ∈ A ↔ x ∈ split.columnLabels := Set.Finite.mem_toFinset _
  have hB {y : F} : y ∈ B ↔ y ∈ split.columnSpace := Set.Finite.mem_toFinset _
  have hW (label : F) : split.columnLabels ≤ split.rowSpace label := le_sup_left
  have hcardA : A.card = 4 * 2 ^ (k / 2) :=
    card_toFinset_reedSolomonSplitOfBasis_columnLabels v hv hk
  have hcard : 2 ^ (k / 2) ≤ A.card := by omega
  obtain ⟨hrowCutoff, hcolCutoff⟩ := additive_rowColumn_cutoffs v hv hk
  choose row hdeg heval using fun label => mem_reedSolomon.mp (hrow label)
  have hrows (y : B) : (fun x : A => table x y) ∈ reedSolomon Subtype.val (2 ^ (k / 2)) := by
    have hy : (y : F) ∈ split.columnSpace := hB.mp y.property
    obtain ⟨label, hlabel, hyl⟩ := Submodule.mem_map.mp hy
    change split.vertical.eval label = y.val at hyl
    let l : split.rowLabels := ⟨label, hlabel⟩
    refine mem_reedSolomon.mpr ⟨row l, hrowCutoff label ▸ hdeg l, funext fun x => ?_⟩
    exact (congrFun (heval l) ⟨x, hW label (hA.mp x.property)⟩).trans
      (congrArg (table x) hyl)
  have hcols (x : A) : (fun y : B => table x y) ∈
      reedSolomon Subtype.val (2 ^ (k - k / 2) / 8) := by
    obtain ⟨p, hp, hpval⟩ := mem_reedSolomon.mp (hcolumn ⟨x, hA.mp x.property⟩)
    exact mem_reedSolomon.mpr ⟨p, hcolCutoff ▸ hp, funext fun y =>
      congrFun hpval ⟨y, hB.mp y.property⟩⟩
  obtain ⟨Q, hcoeff, hQdeg, hagree⟩ :=
    exists_bivariate_of_reedSolomon_rows_columns A B _ _ hcard table hrows hcols
  obtain ⟨_, hgraph, _, _, _, _⟩ := reedSolomon_row_column_domains_of_basis v hv hk
  suffices h : ∀ z : Submodule.span (ZMod 2) (Set.range v),
      Q.evalEval (z : F) (split.vertical.eval (z : F)) = table z (split.vertical.eval z) by
    rw [← funext h]
    exact evalEval_additiveGraph_mem_reedSolomon v hk Q hcoeff hQdeg
      (Submodule.span (ZMod 2) (Set.range v) : Set F)
  intro z
  obtain ⟨label, hlabel, hz, hy⟩ := hgraph z z.property
  change split.vertical.eval (z : F) = split.vertical.eval label at hy
  let l : split.rowLabels := ⟨label, hlabel⟩
  have hQrow : Q.eval (C (split.vertical.eval label)) = row l := by
    apply eq_of_degrees_lt_of_eval_finset_eq A
      ((degree_eval_C_lt_of_coeff_degree_lt _ _ hcoeff).trans_le (Nat.cast_le.mpr hcard))
      ((hrowCutoff label ▸ hdeg l).trans_le (Nat.cast_le.mpr hcard))
    intro x hx
    exact (hagree x hx _ (hB.mpr (Submodule.mem_map.mpr ⟨label, hlabel, rfl⟩))).trans
      (congrFun (heval l) ⟨x, hW label (hA.mp hx)⟩).symm
  rw [hy, evalEval, hQrow]
  exact congrFun (heval l) ⟨z, hz⟩

end Cslib.PCP
