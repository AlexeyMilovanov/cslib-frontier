/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.TotallyRegular
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Basic

import CslibFrontier.Foundations.Combinatorics.KovariSosTuran
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.LinearCode
import CslibFrontier.Foundations.NumberTheory.FiniteField.QuadraticChar
import CslibFrontier.Tactic.SumRing
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# All-rank totally regular, Galois-subfield Cauchy, and cross-characteristic Paley rigidity

This module proves four families of unconditional matrix rigidity lower bounds ([Valiant1977];
[Lokam2009], Definition 2.1):

1. **All-rank, all-field rigidity of totally regular matrices**
   (`Matrix.IsTotallyRegular.mul_ceil_div_le_rigidity`): partitioning `n` columns into
   `n / (r + 1)` disjoint blocks of size `r + 1` shows that every `m × n` totally regular matrix
   over any field requires at least `(m - r) * (n / (r + 1))` entry changes to reduce its rank to
   at most `r` for every `r : ℕ` (with `n / (r + 1) = ⌈(n - r) / (r + 1)⌉` when `r < n`, and `0`
   when `min m n ≤ r`; cf. [Valiant1977]).
2. **Unconditional Kővári–Sós–Turán and `K_{2, 2}`-free rank-`1` rigidity bounds**
   (`Matrix.IsTotallyRegular.sub_rigidity_pow_le_kovariSosTuran`,
   `Matrix.IsTotallyRegular.two_mul_sub_rigidity_one_le`): applying `Cslib.kovari_sos_turan`
   ([Bollobas1998], §IV.2, Theorem 10; [Lokam2009], Lemma 2.3) to the uncorrupted entries of a
   rank-`≤ r` approximation gives
   `((m * n - A.rigidity r - r * m) : ℝ) ^ (r + 1) ≤ r * m ^ r * (n - r) ^ (r + 1)` without rank
   upper-cutoff hypotheses, while double-counting ordered off-diagonal pairs of uncorrupted rows per
   column yields the sharp `K_{2, 2}`-free quadratic upper bound on `2 * (m * n - A.rigidity 1)`.
3. **Zero-rank-loss Galois subfield row expansion and fixed-`ZMod p` square Cauchy matrices**
   (`Matrix.galoisRowExpand`, `Matrix.rigidity_le_galoisRowExpand`, `Matrix.galoisCauchySquare`,
   `Matrix.mul_rigidity_cauchy_le_galoisCauchySquare`, `Matrix.galoisCauchySquare_rigidity_lb`):
   expanding each `E`-entry into `e` rows over `F` along a basis `b : Module.Basis (Fin e) F E`
   preserves or increases rigidity at every target rank `r`, and tiling `e` horizontal copies of an
   `M × M` Cauchy matrix (`Matrix.galoisCauchySquare b x y`) multiplies its rigidity by at least `e`
   via `Matrix.sum_submatrix_rigidity_le`. Instantiating over `GaloisField p e` (`M = p ^ e / 2`,
   `N = e * M`) establishes existence of `N × N` matrices over fixed `ZMod p` (including `ZMod 2`)
   satisfying both `e * ((M - r) * (M / (r + 1))) ≤ C.rigidity r` and the scaled
   Friedman–Shokrollahi–Spielman–Stemann bound
   `(N ^ 2 / (4 * e * (r + 1))) * (log (M / r) / log 2) ≤ C.rigidity r` ([Friedman1993];
   [ShokrollahiSpielmanStemann1997]; [Lokam2009], Theorem 2.5; note `(log₂ (M / r)) / e < log₂ p`,
   so the `1 / e` factor cancels the extension degree `e` in `log₂ M` and gives `Θ_p(N ^ 2 / r)`).
4. **Over-`ℤ` Paley character orthogonality and `RCLike` Frobenius / bounded-entry rigidity**
   (`Matrix.paley_frobSq_and_bounded_rigidity`): for every finite field `F` of odd cardinality `q`
   and every `RCLike` scalar field `K` (`ℝ` or `ℂ`), projecting `P - L` onto the orthogonal
   complement of the row space of `L` and the all-ones vector and using `2 P u = Q u - u` on `(1)ᗮ`
   for the `quadraticChar F` Jacobsthal matrix `Q` (`‖Q u‖₂² = q ‖u‖₂²`) gives
   `((√q - 1) ^ 2 / 4) * (q - r - 1) ≤ ‖P - L‖_F ^ 2` and
   `(√q - 1) ^ 2 * (q - r - 1) ≤ 4 * (θ + 1) ^ 2 * diffCount P L` whenever `∀ x y, ‖L x y‖ ≤ θ`.

## Main definitions

* `Matrix.galoisRowExpand`: expands `A : Matrix α β E` into a `(Fin e × α) × β` matrix over a
  subfield `F` via coordinates in `b : Module.Basis (Fin e) F E`.
* `Matrix.galoisCauchySquare`: `(e * M) × (e * M)` matrix over `F` tiling `e` horizontal copies
  of `galoisRowExpand b (cauchy x y)` for a caller-supplied basis `b` and nodes `x, y : Fin M → E`.

## Main results

* `Matrix.IsTotallyRegular.mul_ceil_div_le_rigidity`: `(m - r) * (n / (r + 1)) ≤ A.rigidity r`
  for every `r : ℕ`.
* `Matrix.IsTotallyRegular.sub_rigidity_pow_le_kovariSosTuran`: unconditional Kővári–Sós–Turán
  power bound on `m * n - A.rigidity r - r * m`.
* `Matrix.IsTotallyRegular.two_mul_sub_rigidity_one_le`: `K_{2, 2}`-free quadratic upper bound on
  `2 * (m * n - A.rigidity 1)`.
* `Matrix.rigidity_le_galoisRowExpand`: `A.rigidity r ≤ (galoisRowExpand b A).rigidity r`.
* `Matrix.mul_rigidity_cauchy_le_galoisCauchySquare`:
  `e * (cauchy x y).rigidity r ≤ (galoisCauchySquare b x y).rigidity r`.
* `Matrix.galoisCauchySquare_rigidity_lb`: existence of `N × N` matrices over fixed `ZMod p` with
  `N = e * (p ^ e / 2)` achieving `(M - r) * (M / (r + 1)) * e` and `Θ_p(N ^ 2 / r)` rigidity
  bounds (`(log₂ (M / r)) / e < log₂ p`).
* `Matrix.paley_frobSq_and_bounded_rigidity`: Frobenius-norm and `θ`-bounded-entry rigidity of the
  `{0, 1}` Paley quadratic-residue matrix over any `RCLike` field `K`.

## References

* [B. Bollobás, *Modern Graph Theory*][Bollobas1998], §IV.2, Theorem 10
* [J. Friedman, *A note on matrix rigidity*][Friedman1993]
* [S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*][Lokam2009], Definition 2.1,
  Lemma 2.3, and Theorem 2.5
* [M. A. Shokrollahi, D. A. Spielman, V. Stemann,
  *A remark on matrix rigidity*][ShokrollahiSpielmanStemann1997]
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

open scoped BigOperators

namespace Matrix

/-! ### 1. All-rank and Kővári–Sós–Turán / `K_{2, 2}`-free rigidity of totally regular matrices -/

/-- No `(r + 1) × (r + 1)` submatrix of a totally regular matrix `A` can agree entrywise with a
matrix `B` of rank at most `r`. -/
private theorem not_forall_eq_of_isTotallyRegular {α β K : Type*} [Finite β]
    [Field K] {A B : Matrix α β K} (hA : A.IsTotallyRegular) {r : ℕ} (hB : B.rank ≤ r)
    {I : Finset α} {J : Finset β} (hI : I.card = r + 1) (hJ : J.card = r + 1)
    (hagree : ∀ i ∈ I, ∀ j ∈ J, A i j = B i j) : False := by
  have := Fintype.ofFinite β
  let f : Fin (r + 1) → α := Subtype.val ∘ (I.equivFinOfCardEq hI).symm
  let g : Fin (r + 1) → β := Subtype.val ∘ (J.equivFinOfCardEq hJ).symm
  have hf : f.Injective := Subtype.val_injective.comp (Equiv.injective _)
  have hg : g.Injective := Subtype.val_injective.comp (Equiv.injective _)
  have hsub : A.submatrix f g = B.submatrix f g := by
    ext a b
    exact hagree _ ((I.equivFinOfCardEq hI).symm a).property _
      ((J.equivFinOfCardEq hJ).symm b).property
  have hdet : (B.submatrix f g).det ≠ 0 := hsub ▸ hA (r + 1) f g hf hg
  have hrank : (B.submatrix f g).rank = r + 1 := by
    rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)),
      Fintype.card_fin]
  have hle := (rank_submatrix_le B f g).trans hB
  omega

/-- **All-rank, all-field totally regular rigidity** (cf. [Valiant1977]): every `m × n` totally
regular matrix `A` over any field `K` satisfies `(m - r) * (n / (r + 1)) ≤ A.rigidity r` for every
`r : ℕ` (with `n / (r + 1) = ⌈(n - r) / (r + 1)⌉` when `r < n`, and `0` when `min m n ≤ r`; tight at
`r = 0` and at `m = n, r = n - 1`). -/
theorem IsTotallyRegular.mul_ceil_div_le_rigidity {K : Type*} [Field K] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) K} (hA : A.IsTotallyRegular) (r : ℕ) :
    (m - r) * (n / (r + 1)) ≤ A.rigidity r := by
  classical
  rw [le_rigidity_iff]
  intro B hB
  let k := n / (r + 1)
  have hk : k * (r + 1) ≤ n := Nat.div_mul_le_self n (r + 1)
  let g : Fin k → Fin (r + 1) → Fin n := fun t j =>
    ⟨t.val * (r + 1) + j.val, by
      have ht := t.isLt
      have hj := j.isLt
      nlinarith⟩
  let S : Fin k → Finset (Fin m × Fin (r + 1)) := fun t =>
    Finset.univ.filter fun p => A p.1 (g t p.2) ≠ B p.1 (g t p.2)
  have hS_lb : ∀ t : Fin k, m - r ≤ (S t).card := fun t => by
    have hg_inj : Function.Injective (g t) := fun j₁ j₂ h => by
      have hv : t.val * (r + 1) + j₁.val = t.val * (r + 1) + j₂.val := congrArg Fin.val h
      exact Fin.ext (by omega)
    let clean : Finset (Fin m) :=
      Finset.univ.filter fun i => ∀ j : Fin (r + 1), A i (g t j) = B i (g t j)
    let dirty : Finset (Fin m) :=
      Finset.univ.filter fun i => ∃ j : Fin (r + 1), A i (g t j) ≠ B i (g t j)
    have hclean_le : clean.card ≤ r := by
      by_contra hlt
      obtain ⟨I, hI_sub, hI_card⟩ :=
        Finset.exists_subset_card_eq (s := clean) (n := r + 1) (by omega)
      let J : Finset (Fin n) := Finset.univ.map ⟨g t, hg_inj⟩
      have hJ_card : J.card = r + 1 := by simp only [J, Finset.card_map, Finset.card_fin]
      exact not_forall_eq_of_isTotallyRegular hA hB hI_card hJ_card fun i hi j hj => by
        obtain ⟨j₀, _, rfl⟩ := Finset.mem_map.mp hj
        exact (Finset.mem_filter.mp (hI_sub hi)).2 j₀
    have hunion : clean ∪ dirty = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, clean, dirty]
      by_cases h : ∀ j : Fin (r + 1), A i (g t j) = B i (g t j)
      · exact iff_of_true (Or.inl h) trivial
      · push Not at h
        exact iff_of_true (Or.inr h) trivial
    have hm_le : m ≤ clean.card + dirty.card := by
      calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
        _ = (clean ∪ dirty).card := by rw [hunion]
        _ ≤ clean.card + dirty.card := Finset.card_union_le clean dirty
    have hdirty_sub : dirty ⊆ (S t).image Prod.fst := fun i hi => by
      obtain ⟨j, hij⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
    have hdirty_le : dirty.card ≤ (S t).card :=
      (Finset.card_le_card hdirty_sub).trans Finset.card_image_le
    omega
  let D : Finset (Fin m × Fin n) := Finset.univ.filter fun p => A p.1 p.2 ≠ B p.1 p.2
  have hsigma_le : (Finset.univ.sigma S).card ≤ D.card := by
    refine Finset.card_le_card_of_injOn (fun q => (q.snd.1, g q.fst q.snd.2)) (fun q hq => ?_) ?_
    · have hq' := Finset.mem_sigma.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq'.2).2⟩)
    · intro ⟨t₁, i₁, j₁⟩ _ ⟨t₂, i₂, j₂⟩ _ heq
      obtain ⟨rfl, hg_eq⟩ := Prod.mk.inj heq
      have hval : (r + 1) * t₁.val + j₁.val = (r + 1) * t₂.val + j₂.val := by
        have hv := congrArg Fin.val hg_eq
        dsimp only [g] at hv
        linarith
      have hdiv₁ : ((r + 1) * t₁.val + j₁.val) / (r + 1) = t₁.val := by
        rw [Nat.mul_add_div (Nat.succ_pos r), Nat.div_eq_of_lt j₁.isLt, add_zero]
      have hdiv₂ : ((r + 1) * t₂.val + j₂.val) / (r + 1) = t₂.val := by
        rw [Nat.mul_add_div (Nat.succ_pos r), Nat.div_eq_of_lt j₂.isLt, add_zero]
      have ht_eq : t₁ = t₂ := Fin.ext (by rw [← hdiv₁, hval, hdiv₂])
      subst ht_eq
      have hj_eq : j₁ = j₂ := Fin.ext (by omega)
      subst hj_eq
      rfl
  rw [diffCount_eq_card_filter]
  calc (m - r) * k
      = k * (m - r) := mul_comm _ _
    _ = ∑ _t : Fin k, (m - r) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    _ ≤ ∑ t : Fin k, (S t).card := Finset.sum_le_sum fun t _ => hS_lb t
    _ = (Finset.univ.sigma S).card := (Finset.card_sigma _ _).symm
    _ ≤ D.card := hsigma_le

/-- **Unconditional Kővári–Sós–Turán rigidity bound** (after [Bollobas1998], §IV.2, Theorem 10;
[Lokam2009], Lemma 2.3): for every `r : ℕ` and every `m × n` totally regular matrix `A` over a
field `K`,
`((m * n - A.rigidity r - r * m : ℕ) : ℝ) ^ (r + 1) ≤ r * m ^ r * ((n - r : ℕ) : ℝ) ^ (r + 1)`. -/
theorem IsTotallyRegular.sub_rigidity_pow_le_kovariSosTuran {K : Type*} [Field K] {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) K} (hA : A.IsTotallyRegular) :
    ((m * n - A.rigidity r - r * m : ℕ) : ℝ) ^ (r + 1) ≤
      (r : ℝ) * (m : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (r + 1) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [zero_mul, Nat.zero_sub, mul_zero, Nat.cast_zero, zero_pow (Nat.succ_ne_zero r)]
    positivity
  obtain ⟨B, hB, hAB⟩ := exists_rigidity_eq A r
  let U : Finset (Fin n × Fin m) := Finset.univ.filter fun p => A p.2 p.1 = B p.2 p.1
  let D : Finset (Fin n × Fin m) := Finset.univ.filter fun p => A p.2 p.1 ≠ B p.2 p.1
  have hD_card : D.card = A.rigidity r := by
    rw [← hAB, diffCount_eq_card_filter]
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      fun q hq => ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩
  have hUD_disj : Disjoint U D := Finset.disjoint_left.mpr fun p hpU hpD =>
    (Finset.mem_filter.mp hpD).2 (Finset.mem_filter.mp hpU).2
  have hUD_union : U ∪ D = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, U, D]
    tauto
  have hU_card : U.card = m * n - A.rigidity r := by
    have hsum : U.card + D.card = n * m := by
      rw [← Finset.card_union_of_disjoint hUD_disj, hUD_union, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hD_card, mul_comm n m] at hsum
    omega
  have hno_rect : ∀ J : Finset (Fin n), ∀ I : Finset (Fin m),
      J.card = r + 1 → I.card = r + 1 → ¬ J ×ˢ I ⊆ U :=
    fun J I hJ hI hsub => not_forall_eq_of_isTotallyRegular hA hB hI hJ fun i hi j hj => by
      have hmem : (j, i) ∈ U := hsub (Finset.mem_product.mpr ⟨hj, hi⟩)
      exact (Finset.mem_filter.mp hmem).2
  have hKST := Cslib.kovari_sos_turan U (s := r + 1) hno_rect
  simp only [Fintype.card_fin, Nat.add_sub_cancel] at hKST
  have hnat_mul : m * (U.card - r * m) ^ (r + 1) ≤ m * (r * m ^ r * (n - r) ^ (r + 1)) := by
    calc m * (U.card - r * m) ^ (r + 1)
        ≤ r * (m * (n + 1 - (r + 1))) ^ (r + 1) := hKST
      _ = r * (m * (n - r)) ^ (r + 1) := by rw [Nat.add_sub_add_right]
      _ = m * (r * m ^ r * (n - r) ^ (r + 1)) := by ring
  have hnat : (m * n - A.rigidity r - r * m) ^ (r + 1) ≤ r * m ^ r * (n - r) ^ (r + 1) := by
    rw [← hU_card]
    exact Nat.le_of_mul_le_mul_left hnat_mul hm
  exact_mod_cast hnat

/-- **`K_{2, 2}`-free rank-`1` rigidity bound**: for every `m × n` totally regular matrix `A` over
a field `K`,
`2 * ((m * n - A.rigidity 1 : ℕ) : ℝ) ≤ n + √(n ^ 2 + 4 * n * m * (m - 1))`. -/
theorem IsTotallyRegular.two_mul_sub_rigidity_one_le {K : Type*} [Field K] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) K} (hA : A.IsTotallyRegular) :
    2 * ((m * n - A.rigidity 1 : ℕ) : ℝ) ≤
      (n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + 4 * (n : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
  classical
  obtain ⟨B, hB, hAB⟩ := exists_rigidity_eq A 1
  let S : Finset (Fin m × Fin n) := Finset.univ.filter fun p => A p.1 p.2 = B p.1 p.2
  let D : Finset (Fin m × Fin n) := Finset.univ.filter fun p => A p.1 p.2 ≠ B p.1 p.2
  have hSD_disj : Disjoint S D := Finset.disjoint_left.mpr fun p hpS hpD =>
    (Finset.mem_filter.mp hpD).2 (Finset.mem_filter.mp hpS).2
  have hSD_union : S ∪ D = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S, D]
    tauto
  have hS_card : S.card = m * n - A.rigidity 1 := by
    have hsum : S.card + D.card = m * n := by
      rw [← Finset.card_union_of_disjoint hSD_disj, hSD_union, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hD : D.card = A.rigidity 1 := by rw [← hAB, diffCount_eq_card_filter]
    omega
  let col : Fin n → Finset (Fin m) := fun j => Finset.univ.filter fun i => (i, j) ∈ S
  have hsum_col : ∑ j : Fin n, (col j).card = S.card := by
    simp only [col, Finset.card_filter]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    simp only [Prod.mk.eta, Finset.sum_boole]
    exact congrArg Finset.card (Finset.ext fun x => by simp)
  -- Double-count ordered distinct row pairs `(i₁, i₂)` together with a column `j` containing both.
  let rowPairs : Finset (Fin m × Fin m) := (Finset.univ : Finset (Fin m)).offDiag
  have hpair_col_le : ∀ p ∈ rowPairs,
      (Finset.univ.filter fun j : Fin n => p.1 ∈ col j ∧ p.2 ∈ col j).card ≤ 1 := by
    rintro ⟨i₁, i₂⟩ hp
    dsimp only
    have hi_ne : i₁ ≠ i₂ := (Finset.mem_offDiag.mp hp).2.2
    by_contra hlt
    obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter fun j : Fin n => i₁ ∈ col j ∧ i₂ ∈ col j) (n := 2) (by omega)
    let I : Finset (Fin m) := {i₁, i₂}
    have hI_card : I.card = 2 := Finset.card_pair hi_ne
    exact not_forall_eq_of_isTotallyRegular hA hB hI_card hJ_card fun i hi j hj => by
      have hj_col := (Finset.mem_filter.mp (hJ_sub hj)).2
      rcases Finset.mem_insert.mp hi with rfl | hi₂
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj_col.1).2).2
      · rw [Finset.mem_singleton.mp hi₂]
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj_col.2).2).2
  have hoff_eq : ∀ s : Finset (Fin m), s.offDiag.card = s.card * (s.card - 1) := fun s => by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hdouble : ∑ j : Fin n, (col j).card * ((col j).card - 1) ≤ m * (m - 1) := by
    let F_left : Fin n → Finset (Fin m × Fin m) := fun j => (col j).offDiag
    let F_right : Fin m × Fin m → Finset (Fin n) :=
      fun p => Finset.univ.filter fun j => p.1 ∈ col j ∧ p.2 ∈ col j
    have hswap : ∑ j : Fin n, (F_left j).card = ∑ p ∈ rowPairs, (F_right p).card := by
      rw [← Finset.card_sigma, ← Finset.card_sigma]
      refine Finset.card_bij (fun q _ => ⟨q.snd, q.fst⟩) (fun ⟨j, i₁, i₂⟩ hq => ?_)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => ?_) (fun ⟨⟨i₁, i₂⟩, j⟩ hq => ?_)
      · rw [Finset.mem_sigma, Finset.mem_offDiag] at hq
        exact Finset.mem_sigma.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
          hq.2.2.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.1, hq.2.2.1⟩⟩
      · obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp h
        rfl
      · rw [Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_filter] at hq
        exact ⟨⟨j, i₁, i₂⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_offDiag.mpr ⟨hq.2.2.1, hq.2.2.2, hq.1.2.2⟩⟩, rfl⟩
    calc ∑ j : Fin n, (col j).card * ((col j).card - 1)
        = ∑ j : Fin n, (F_left j).card := Finset.sum_congr rfl fun j _ => (hoff_eq _).symm
      _ = ∑ p ∈ rowPairs, (F_right p).card := hswap
      _ ≤ ∑ _p ∈ rowPairs, 1 := Finset.sum_le_sum hpair_col_le
      _ = rowPairs.card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
      _ = m * (m - 1) := by
          dsimp only [rowPairs]
          rw [hoff_eq, Finset.card_fin]
  have hsq_split : ∀ d : ℕ, d ^ 2 = d * (d - 1) + d := fun d => by
    rcases d with _ | d
    · simp
    · simp only [Nat.add_sub_cancel]
      ring
  have hcs_real : (S.card : ℝ) ^ 2 ≤
      (n : ℝ) * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) + (S.card : ℝ)) := by
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun j => ((col j).card : ℝ)) (fun _ => 1)
    have hsum_r : (∑ j : Fin n, ((col j).card : ℝ) * 1) = (S.card : ℝ) := by
      simp only [mul_one]
      exact_mod_cast hsum_col
    have hones_r : (∑ _j : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) := by
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    rw [hsum_r, hones_r, mul_comm _ (n : ℝ)] at hcs1
    have hsq_sum_nat : ∑ j : Fin n, (col j).card ^ 2 ≤ m * (m - 1) + S.card := by
      calc ∑ j : Fin n, (col j).card ^ 2
          = (∑ j : Fin n, (col j).card * ((col j).card - 1)) +
              ∑ j : Fin n, (col j).card := by
            simp_rw [hsq_split, Finset.sum_add_distrib]
        _ ≤ m * (m - 1) + S.card := by
            rw [hsum_col]
            gcongr
    have hsq_sum_r : (∑ j : Fin n, ((col j).card : ℝ) ^ 2) ≤
        (m : ℝ) * ((m - 1 : ℕ) : ℝ) + (S.card : ℝ) := by
      exact_mod_cast hsq_sum_nat
    exact hcs1.trans (mul_le_mul_of_nonneg_left hsq_sum_r (Nat.cast_nonneg n))
  have hquad : (2 * (S.card : ℝ) - (n : ℝ)) ^ 2 ≤
      (n : ℝ) ^ 2 + 4 * (n : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
    nlinarith [hcs_real]
  have hsqrt : 2 * (S.card : ℝ) - (n : ℝ) ≤
      Real.sqrt ((n : ℝ) ^ 2 + 4 * (n : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
    calc 2 * (S.card : ℝ) - (n : ℝ)
        ≤ |2 * (S.card : ℝ) - (n : ℝ)| := le_abs_self _
      _ = Real.sqrt ((2 * (S.card : ℝ) - (n : ℝ)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((n : ℝ) ^ 2 + 4 * (n : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) :=
          Real.sqrt_le_sqrt hquad
  rw [← hS_card]
  linarith

/-! ### 2. Galois subfield row expansion and fixed-`ZMod p` square Cauchy matrices -/

/-- Expands each entry of `A : Matrix α β E` into `e` rows over `F` using its coordinates with
respect to a basis `b : Module.Basis (Fin e) F E`. -/
@[expose] noncomputable def galoisRowExpand {F E α β : Type*} [Field F] [Field E] [Algebra F E]
    {e : ℕ} (b : Module.Basis (Fin e) F E) (A : Matrix α β E) : Matrix (Fin e × α) β F :=
  Matrix.of fun ki j => b.repr (A ki.2 j) ki.1

/-- **Zero-rank-loss Galois subfield row expansion**: expanding `A : Matrix α β E` over `F` along
any basis `b : Module.Basis (Fin e) F E` satisfies
`A.rigidity r ≤ (galoisRowExpand b A).rigidity r` for every target rank `r`. -/
theorem rigidity_le_galoisRowExpand {F E α β : Type*} [Field F] [Field E] [Algebra F E]
    [Finite α] [Finite β] {e : ℕ} (b : Module.Basis (Fin e) F E)
    (A : Matrix α β E) (r : ℕ) :
    A.rigidity r ≤ (galoisRowExpand b A).rigidity r := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [le_rigidity_iff]
  intro B hB
  let B_E : Matrix α β E := Matrix.of fun i j => ∑ k : Fin e, B (k, i) j • b k
  obtain ⟨U, V, hB_fac⟩ := B.exists_eq_mul_rank
  let U_E : Matrix α (Fin B.rank) E := Matrix.of fun i t => ∑ k : Fin e, U (k, i) t • b k
  let V_E : Matrix (Fin B.rank) β E := V.map (algebraMap F E)
  have hBE_fac : B_E = U_E * V_E := Matrix.ext fun i j => by
    rw [Matrix.mul_apply]
    change (∑ k : Fin e, B (k, i) j • b k) =
      ∑ t : Fin B.rank, (∑ k : Fin e, U (k, i) t • b k) * algebraMap F E (V t j)
    have hij : ∀ k : Fin e, B (k, i) j = ∑ t : Fin B.rank, U (k, i) t * V t j := fun k => by
      simpa only [Matrix.mul_apply] using congr_fun₂ hB_fac (k, i) j
    sum_ring [hij, Algebra.smul_def, map_sum, map_mul]
  have hBE_rank : B_E.rank ≤ r := by
    rw [hBE_fac]
    exact (rank_mul_le_left U_E V_E).trans
      ((rank_le_card_width U_E).trans (by simp only [Fintype.card_fin, hB]))
  have hdiff : diffCount A B_E ≤ diffCount (galoisRowExpand b A) B := by
    rw [diffCount_eq_card_filter, diffCount_eq_card_filter]
    let S₁ := Finset.univ.filter fun p : α × β => A p.1 p.2 ≠ B_E p.1 p.2
    let S₂ := Finset.univ.filter fun q : (Fin e × α) × β =>
      galoisRowExpand b A q.1 q.2 ≠ B q.1 q.2
    have hex : ∀ p ∈ S₁, ∃ k : Fin e, galoisRowExpand b A (k, p.1) p.2 ≠ B (k, p.1) p.2 := by
      rintro ⟨i, j⟩ hp
      by_contra hall
      push Not at hall
      have heq : B_E i j = A i j := by
        calc B_E i j
            = ∑ k : Fin e, B (k, i) j • b k := rfl
          _ = ∑ k : Fin e, b.repr (A i j) k • b k :=
              Finset.sum_congr rfl fun k _ => by rw [← hall k]; rfl
          _ = A i j := b.sum_repr (A i j)
      exact (Finset.mem_filter.mp hp).2 heq.symm
    let emb : {p // p ∈ S₁} → {q // q ∈ S₂} := fun p =>
      ⟨((Classical.choose (hex p.val p.property), p.val.1), p.val.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec (hex p.val p.property)⟩⟩
    have hemb_inj : Function.Injective emb := fun p₁ p₂ h => by
      have hv := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj hv).1).2 (Prod.mk.inj hv).2)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective emb hemb_inj
  exact (rigidity_le hBE_rank).trans hdiff

/-- Square `(e * M) × (e * M)` matrix over `F` obtained by expanding `cauchy x y : Matrix (Fin M)
(Fin M) E` along `b : Module.Basis (Fin e) F E` and tiling `e` horizontal copies via
`finProdFinEquiv`. -/
@[expose] noncomputable def galoisCauchySquare {F E : Type*} [Field F] [Field E] [Algebra F E]
    {e M : ℕ} (b : Module.Basis (Fin e) F E) (x y : Fin M → E) :
    Matrix (Fin (e * M)) (Fin (e * M)) F :=
  Matrix.of fun row col =>
    galoisRowExpand b (cauchy x y) (finProdFinEquiv.symm row) (finProdFinEquiv.symm col).2

/-- **Horizontal tiling rigidity amplification for `galoisCauchySquare`**: for any basis
`b : Module.Basis (Fin e) F E`, node tuples `x y : Fin M → E`, and target rank `r`,
`e * (cauchy x y).rigidity r ≤ (galoisCauchySquare b x y).rigidity r`. -/
theorem mul_rigidity_cauchy_le_galoisCauchySquare {F E : Type*} [Field F] [Field E] [Algebra F E]
    {e M : ℕ} (b : Module.Basis (Fin e) F E) (x y : Fin M → E) (r : ℕ) :
    e * (cauchy x y).rigidity r ≤ (galoisCauchySquare b x y).rigidity r := by
  let G := galoisRowExpand b (cauchy x y)
  let eqvN : Fin (e * M) ≃ Fin e × Fin M := finProdFinEquiv.symm
  let row : Fin e → Fin e × Fin M → Fin (e * M) := fun _ => eqvN.symm
  let col : Fin e → Fin M → Fin (e * M) := fun t j => eqvN.symm (t, j)
  have hsub : ∀ t : Fin e, (galoisCauchySquare b x y).submatrix (row t) (col t) = G := fun t =>
    Matrix.ext fun ki j => by
      simp only [galoisCauchySquare, G, row, col, eqvN, submatrix_apply, of_apply,
        Equiv.apply_symm_apply]
  have hadd := sum_submatrix_rigidity_le (galoisCauchySquare b x y) row col
    (fun t _ _ hp => Prod.ext (eqvN.symm.injective (Prod.mk.inj hp).1)
      (Prod.mk.inj (eqvN.symm.injective (Prod.mk.inj hp).2)).2)
    (fun t₁ t₂ hne p₁ p₂ hp =>
      hne (Prod.mk.inj (eqvN.symm.injective (Prod.mk.inj hp).2)).1) r
  simp_rw [hsub] at hadd
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hadd
  exact (Nat.mul_le_mul_left e (rigidity_le_galoisRowExpand b (cauchy x y) r)).trans hadd

/-- **Existence of square Galois–Cauchy matrices over fixed `ZMod p`**: for every prime `p`
(including `p = 2`) and every extension degree `2 ≤ e`, with `M = p ^ e / 2` and `N = e * M`,
instantiating `galoisCauchySquare` over `GaloisField p e` yields an `N × N` matrix `C` over
`ZMod p` satisfying both `e * ((M - r) * (M / (r + 1))) ≤ C.rigidity r` for every `r : ℕ` and
`(N ^ 2 / (4 * e * (r + 1))) * (log (M / r) / log 2) ≤ C.rigidity r` whenever `1 ≤ r`,
`2 * r ≤ M`, and `M ≤ 2 ^ r`.

Note: because `M = p ^ e / 2` and `1 ≤ r`, `(log (M / r) / log 2) / e < log p / log 2` (in
particular `< 1` for `p = 2`), so the `1 / e` factor cancels the extension degree `e` in `log₂ M`
and yields a `Θ_p(N ^ 2 / r)` lower bound rather than a super-constant logarithmic factor over
`N ^ 2 / r`. -/
theorem galoisCauchySquare_rigidity_lb (p e : ℕ) [Fact p.Prime] (he : 2 ≤ e) :
    let M := p ^ e / 2
    let N := e * M
    ∃ C : Matrix (Fin N) (Fin N) (ZMod p),
      (∀ r : ℕ, e * ((M - r) * (M / (r + 1))) ≤ C.rigidity r) ∧
      (∀ r : ℕ, 1 ≤ r → 2 * r ≤ M → M ≤ 2 ^ r →
        ((N : ℝ) ^ 2 / (4 * (e : ℝ) * ((r + 1 : ℕ) : ℝ))) *
          (Real.log ((M : ℝ) / (r : ℝ)) / Real.log 2) ≤ (C.rigidity r : ℝ)) := by
  dsimp only
  set M := p ^ e / 2
  set N := e * M
  let E := GaloisField p e
  let _ : Fintype E := Fintype.ofFinite E
  have he0 : e ≠ 0 := by omega
  have hcardE : Fintype.card E = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he0]
  have hfinrank : Module.finrank (ZMod p) E = e := GaloisField.finrank p he0
  let b : Module.Basis (Fin e) (ZMod p) E :=
    (Module.finBasis (ZMod p) E).reindex (finCongr hfinrank)
  have h2M : 2 * M ≤ Fintype.card E := by
    rw [hcardE]
    exact Nat.mul_div_le (p ^ e) 2
  let eqvE : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let x : Fin M → E := fun i => eqvE ⟨i.val, by omega⟩
  let y : Fin M → E := fun j => eqvE ⟨M + j.val, by omega⟩
  have hx : Function.Injective x := fun i₁ i₂ h => by
    have hv := congrArg Fin.val (eqvE.injective h)
    exact Fin.ext hv
  have hy : Function.Injective y := fun j₁ j₂ h => by
    have hv : M + j₁.val = M + j₂.val := congrArg Fin.val (eqvE.injective h)
    exact Fin.ext (by omega)
  have hxy : ∀ i j, x i ≠ y j := fun i j h => by
    have hv : i.val = M + j.val := congrArg Fin.val (eqvE.injective h)
    omega
  have hA₀ : (cauchy x y).IsTotallyRegular := isTotallyRegular_cauchy hx hy hxy
  let C : Matrix (Fin N) (Fin N) (ZMod p) := galoisCauchySquare b x y
  have hC_lb : ∀ r : ℕ, e * (cauchy x y).rigidity r ≤ C.rigidity r :=
    mul_rigidity_cauchy_le_galoisCauchySquare b x y
  refine ⟨C, fun r => ?_, fun r hr1 h2r hM2 => ?_⟩
  · exact (Nat.mul_le_mul_left e (hA₀.mul_ceil_div_le_rigidity r)).trans (hC_lb r)
  · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have he_ne : (e : ℝ) ≠ 0 := by exact_mod_cast he0
    have hbase := hA₀.le_rigidity_of_le_two_pow (r := r) hr1
      (by simpa only [Fintype.card_fin] using hM2)
      (by simpa only [Fintype.card_fin] using h2r)
    simp only [Fintype.card_fin, Real.logb] at hbase
    have hmul : (e : ℝ) * ((M : ℝ) ^ 2 / (4 * ((r : ℝ) + 1)) *
        (Real.log ((M : ℝ) / (r : ℝ)) / Real.log 2)) ≤ (e : ℝ) * ((cauchy x y).rigidity r : ℝ) :=
      mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg e)
    have hlhs : ((N : ℝ) ^ 2 / (4 * (e : ℝ) * ((r + 1 : ℕ) : ℝ))) *
        (Real.log ((M : ℝ) / (r : ℝ)) / Real.log 2) =
        (e : ℝ) * ((M : ℝ) ^ 2 / (4 * ((r : ℝ) + 1)) *
          (Real.log ((M : ℝ) / (r : ℝ)) / Real.log 2)) := by
      have hN_cast : (N : ℝ) = (e : ℝ) * (M : ℝ) := by exact_mod_cast rfl
      have hr1_cast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
      have hr1_ne : (r : ℝ) + 1 ≠ 0 := by linarith
      rw [hN_cast, hr1_cast]
      field_simp [he_ne, hr1_ne]
    have hrhs : (e : ℝ) * ((cauchy x y).rigidity r : ℝ) ≤ (C.rigidity r : ℝ) := by
      exact_mod_cast hC_lb r
    linarith

/-! ### 3. Over-`ℤ` Paley character orthogonality and `RCLike` Frobenius / bounded-entry rigidity -/

/-- Coerces a sum of squared norms from `ℝ` to `K` as `∑ i ∈ s, star (f i) * f i`. -/
private theorem ofReal_sum_norm_sq {ι K : Type*} [RCLike K] (s : Finset ι) (f : ι → K) :
    (((∑ i ∈ s, ‖f i‖ ^ 2 : ℝ) : K)) = ∑ i ∈ s, star (f i) * f i := by
  push_cast
  exact Finset.sum_congr rfl fun i _ => (RCLike.conj_mul (f i)).symm

/-- Homogeneous Paley `ℓ₂` bound:
`((√q - 1) ^ 2 / 4) * ∑ y, ‖u y‖ ^ 2 ≤ ∑ x, ‖(P *ᵥ u) x‖ ^ 2` for every vector `u : F → K`
satisfying `∑ y : F, u y = 0`. -/
private theorem paley_mulVec_norm_sq_ge {F K : Type*} [Field F] [Fintype F] [RCLike K]
    (hodd : Fintype.card F % 2 = 1) (u : F → K) (hsum0 : ∑ y : F, u y = 0) :
    open Classical in
    let q := Fintype.card F
    let P : Matrix F F K := Matrix.of fun x y => if y ≠ x ∧ IsSquare (y - x) then 1 else 0
    ((Real.sqrt q - 1) ^ 2 / 4) * (∑ y : F, ‖u y‖ ^ 2) ≤ ∑ x : F, ‖(P *ᵥ u) x‖ ^ 2 := by
  classical
  dsimp only
  set q := Fintype.card F
  let P : Matrix F F K := Matrix.of fun x y => if y ≠ x ∧ IsSquare (y - x) then 1 else 0
  let Q : Matrix F F K := Matrix.of fun x y => (quadraticChar F (y - x) : K)
  have hchar : ringChar F ≠ 2 := fun h2 => by
    have heven := FiniteField.even_card_of_char_two h2
    omega
  -- Pointwise identity `2 * P x y = Q x y + 1 - δ_{y, x}`.
  have h2P_entry : ∀ x y : F, (2 : K) * P x y = Q x y + 1 - if y = x then 1 else 0 := by
    intro x y
    change (2 : K) * (if y ≠ x ∧ IsSquare (y - x) then 1 else 0) =
      (quadraticChar F (y - x) : K) + 1 - if y = x then 1 else 0
    by_cases hyx : y = x
    · subst hyx
      simp
    · have hsub0 : y - x ≠ 0 := sub_ne_zero.mpr hyx
      by_cases hsq : IsSquare (y - x)
      · have hq1 : quadraticChar F (y - x) = 1 := (quadraticChar_one_iff_isSquare hsub0).mpr hsq
        simp only [hyx, ne_eq, not_false_eq_true, hsq, and_self, ↓reduceIte, hq1, Int.cast_one]
        norm_num
      · have hqm1 : quadraticChar F (y - x) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
        simp only [hyx, ne_eq, not_false_eq_true, hsq, and_false, ↓reduceIte, hqm1, Int.cast_neg,
          Int.cast_one]
        norm_num
  -- On `∑ y, u y = 0`, we have `2 * (P *ᵥ u) x = (Q *ᵥ u) x - u x`.
  have h2P_vec : ∀ x : F, (2 : K) * (P *ᵥ u) x = (Q *ᵥ u) x - u x := fun x => by
    calc (2 : K) * (P *ᵥ u) x
        = ∑ y : F, (2 : K) * P x y * u y := by sum_ring [mulVec, dotProduct]
      _ = ∑ y : F, (Q x y + 1 - if y = x then 1 else 0) * u y := by simp_rw [h2P_entry]
      _ = (Q *ᵥ u) x - u x := by
          sum_ring [mulVec, dotProduct, add_mul, sub_mul, one_mul, hsum0, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Exact Gram norm `∑ x, ‖(Q *ᵥ u) x‖ ^ 2 = q * ∑ y, ‖u y‖ ^ 2`.
  have hQ_norm_K : (((∑ x : F, ‖(Q *ᵥ u) x‖ ^ 2 : ℝ) : K)) =
      (((q : ℝ) * ∑ y : F, ‖u y‖ ^ 2 : ℝ) : K) := by
    rw [ofReal_sum_norm_sq, RCLike.ofReal_mul, RCLike.ofReal_natCast, ofReal_sum_norm_sq]
    simp_rw [RCLike.star_def]
    calc ∑ x : F, starRingEnd K ((Q *ᵥ u) x) * (Q *ᵥ u) x
        = ∑ y₁ : F, ∑ y₂ : F, starRingEnd K (u y₁) * u y₂ *
            ((∑ x : F, quadraticChar F (y₁ - x) * quadraticChar F (y₂ - x) : ℤ) : K) := by
          sum_ring [Q, mulVec, dotProduct, of_apply, map_sum, map_mul, map_intCast, Int.cast_mul,
            Int.cast_sum]
      _ = ∑ y₁ : F, ∑ y₂ : F, starRingEnd K (u y₁) * u y₂ *
            ((if y₂ = y₁ then (q : K) else 0) - 1) := by
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
          congr 1
          rw [Cslib.NumberTheory.FiniteField.sum_quadraticChar_sub_left_mul_sub_left hchar y₁ y₂]
          by_cases hy : y₁ = y₂
          · subst hy
            simp [q]
          · simp [hy, Ne.symm hy]
      _ = (q : K) * ∑ y₁ : F, starRingEnd K (u y₁) * u y₁ := by
          have h1 : ∑ y₁ : F, ∑ y₂ : F, starRingEnd K (u y₁) * u y₂ *
                ((if y₂ = y₁ then (q : K) else 0) - 1) =
              (q : K) * (∑ y₁ : F, starRingEnd K (u y₁) * u y₁) -
                (∑ y₁ : F, starRingEnd K (u y₁)) * (∑ y₂ : F, u y₂) := by
            sum_ring [mul_sub, mul_one, mul_ite, mul_zero, Finset.sum_sub_distrib,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [h1, hsum0]
          ring
  have hQ_norm : ∑ x : F, ‖(Q *ᵥ u) x‖ ^ 2 = (q : ℝ) * ∑ y : F, ‖u y‖ ^ 2 :=
    RCLike.ofReal_inj.mp hQ_norm_K
  set U_sq : ℝ := ∑ y : F, ‖u y‖ ^ 2
  have hU_nn : 0 ≤ U_sq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Reverse triangle inequality in `ℓ₂` via Cauchy–Schwarz.
  have hcs_sq : (∑ x : F, ‖(Q *ᵥ u) x‖ * ‖u x‖) ^ 2 ≤ (Real.sqrt q * U_sq) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : F => ‖(Q *ᵥ u) x‖) (fun x => ‖u x‖)
    change (∑ x : F, ‖(Q *ᵥ u) x‖ * ‖u x‖) ^ 2 ≤
      (∑ x : F, ‖(Q *ᵥ u) x‖ ^ 2) * U_sq at h1
    rw [hQ_norm] at h1
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    nlinarith
  have hcs : ∑ x : F, ‖(Q *ᵥ u) x‖ * ‖u x‖ ≤ Real.sqrt q * U_sq := by
    have hrhs_nn : 0 ≤ Real.sqrt q * U_sq := mul_nonneg (Real.sqrt_nonneg _) hU_nn
    calc ∑ x : F, ‖(Q *ᵥ u) x‖ * ‖u x‖
        ≤ |∑ x : F, ‖(Q *ᵥ u) x‖ * ‖u x‖| := le_abs_self _
      _ = Real.sqrt ((∑ x : F, ‖(Q *ᵥ u) x‖ * ‖u x‖) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((Real.sqrt q * U_sq) ^ 2) := Real.sqrt_le_sqrt hcs_sq
      _ = Real.sqrt q * U_sq := Real.sqrt_sq hrhs_nn
  have hdiff_pt : ∀ x : F, (‖(Q *ᵥ u) x‖ - ‖u x‖) ^ 2 ≤ 4 * ‖(P *ᵥ u) x‖ ^ 2 := fun x => by
    have htri : |‖(Q *ᵥ u) x‖ - ‖u x‖| ≤ ‖(Q *ᵥ u) x - u x‖ :=
      abs_norm_sub_norm_le ((Q *ᵥ u) x) (u x)
    have hsq : (‖(Q *ᵥ u) x‖ - ‖u x‖) ^ 2 ≤ ‖(Q *ᵥ u) x - u x‖ ^ 2 := by
      rw [← sq_abs (‖(Q *ᵥ u) x‖ - ‖u x‖)]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2
    have h2P_norm : ‖(Q *ᵥ u) x - u x‖ ^ 2 = 4 * ‖(P *ᵥ u) x‖ ^ 2 := by
      rw [← h2P_vec x, norm_mul]
      have hnorm2 : ‖(2 : K)‖ = 2 := by
        rw [show (2 : K) = ((2 : ℝ) : K) by push_cast; rfl, RCLike.norm_ofReal]
        norm_num
      rw [hnorm2]
      ring
    linarith
  have hsum_ge : (Real.sqrt q - 1) ^ 2 * U_sq ≤ 4 * ∑ x : F, ‖(P *ᵥ u) x‖ ^ 2 := by
    have hsum_pt : ∑ x : F, (‖(Q *ᵥ u) x‖ - ‖u x‖) ^ 2 ≤
        4 * ∑ x : F, ‖(P *ᵥ u) x‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => hdiff_pt x
    have hexp_lhs : ∑ x : F, (‖(Q *ᵥ u) x‖ - ‖u x‖) ^ 2 =
        (q : ℝ) * U_sq - 2 * (∑ x : F, ‖(Q *ᵥ u) x‖ * ‖u x‖) + U_sq := by
      rw [← hQ_norm]
      sum_ring [sub_sq, U_sq]
    have hsq_sqrt : (Real.sqrt q - 1) ^ 2 * U_sq =
        (q : ℝ) * U_sq - 2 * (Real.sqrt q * U_sq) + U_sq := by
      have hq_sq : (Real.sqrt q) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
      nlinarith [sub_sq (Real.sqrt q) 1]
    linarith
  linarith

/-- Elementary `Fin`-indexed Gram–Schmidt decomposition over `[RCLike K]`. -/
private theorem exists_orth_decomp_rclike {α K : Type*} [Fintype α] [RCLike K] :
    ∀ (k : ℕ) (v : Fin k → α → K),
      ∃ (q : Fin k → α → K) (R : Matrix (Fin k) (Fin k) K),
        (∀ a : Fin k, (∑ y : α, ‖q a y‖ ^ 2 = 1) ∨ q a = 0) ∧
        (∀ a b : Fin k, a ≠ b → ∑ y : α, star (q a y) * q b y = 0) ∧
        ∀ (b : Fin k) (y : α), v b y = ∑ a : Fin k, R a b * q a y
  | 0, _ =>
    ⟨Fin.elim0, 0, fun a => a.elim0, fun a => a.elim0, fun b => b.elim0⟩
  | k + 1, v => by
    obtain ⟨q₀, R₀, hnorm₀, horth₀, hspan₀⟩ :=
      exists_orth_decomp_rclike k (fun a => v a.castSucc)
    let w : α → K := v (Fin.last k)
    let c : Fin k → K := fun a => ∑ y : α, star (q₀ a y) * w y
    let w_perp : α → K := fun y => w y - ∑ a : Fin k, c a * q₀ a y
    have hperp : ∀ a₀ : Fin k, ∑ y : α, star (q₀ a₀ y) * w_perp y = 0 := fun a₀ => by
      have hexp : ∑ y : α, star (q₀ a₀ y) * w_perp y =
          c a₀ - ∑ a : Fin k, c a * (∑ y : α, star (q₀ a₀ y) * q₀ a y) := by
        sum_ring [w_perp, c]
      rw [hexp, Finset.sum_eq_single a₀]
      · rcases hnorm₀ a₀ with hunit | hzero
        · have h1 := (ofReal_sum_norm_sq Finset.univ (q₀ a₀)).symm
          rw [hunit, RCLike.ofReal_one] at h1
          rw [h1, mul_one, sub_self]
        · simp [c, hzero]
      · intro a _ hne
        rw [horth₀ a₀ a hne.symm, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ a₀) hnot
    let S_sq : ℝ := ∑ y : α, ‖w_perp y‖ ^ 2
    have hS_nn : 0 ≤ S_sq := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · have hw_perp0 : ∀ y : α, w_perp y = 0 := fun y => by
        have hle : ‖w_perp y‖ ^ 2 ≤ 0 :=
          hS0 ▸ Finset.single_le_sum (fun z _ => sq_nonneg ‖w_perp z‖) (Finset.mem_univ y)
        have hnorm0 : ‖w_perp y‖ = 0 := by nlinarith [norm_nonneg (w_perp y)]
        exact norm_eq_zero.mp hnorm0
      let q : Fin (k + 1) → α → K := Fin.lastCases 0 q₀
      let R : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
        Matrix.of (Fin.lastCases (Fin.lastCases 0 (fun _ => 0))
          (fun a => Fin.lastCases (c a) (fun b => R₀ a b)))
      refine ⟨q, R, ?_, ?_, ?_⟩
      · intro a
        refine Fin.lastCases (Or.inr (by simp [q])) (fun a' => ?_) a
        simpa only [q, Fin.lastCases_castSucc] using hnorm₀ a'
      · intro a b hne
        induction a using Fin.lastCases with
        | last => simp [q]
        | cast a' =>
          induction b using Fin.lastCases with
          | last => simp [q]
          | cast b' =>
            simpa only [q, Fin.lastCases_castSucc] using
              horth₀ a' b' fun h => hne (congrArg Fin.castSucc h)
      · intro b y
        induction b using Fin.lastCases with
        | last =>
          rw [Fin.sum_univ_castSucc]
          simp only [q, R, of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, Pi.zero_apply,
            mul_zero, add_zero]
          exact sub_eq_zero.mp (hw_perp0 y)
        | cast b' =>
          rw [Fin.sum_univ_castSucc]
          simp only [q, R, of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, Pi.zero_apply,
            mul_zero, add_zero]
          exact hspan₀ b' y
    · let nw : ℝ := Real.sqrt S_sq
      have hnw_pos : 0 < nw := Real.sqrt_pos.mpr hS_pos
      have hnw_sq : nw ^ 2 = S_sq := Real.sq_sqrt hS_nn
      let inv_nw : K := ((nw : K))⁻¹
      let q_last : α → K := fun y => inv_nw * w_perp y
      let q : Fin (k + 1) → α → K := Fin.lastCases q_last q₀
      let R : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
        Matrix.of (Fin.lastCases (Fin.lastCases (nw : K) (fun _ => 0))
          (fun a => Fin.lastCases (c a) (fun b => R₀ a b)))
      refine ⟨q, R, ?_, ?_, ?_⟩
      · intro a
        refine Fin.lastCases (Or.inl ?_) (fun a' => ?_) a
        · simp only [q, Fin.lastCases_last, q_last, norm_mul, inv_nw, norm_inv,
            RCLike.norm_ofReal, abs_of_pos hnw_pos, mul_pow, inv_pow, ← Finset.mul_sum, hnw_sq]
          exact inv_mul_cancel₀ hS_pos.ne'
        · simpa only [q, Fin.lastCases_castSucc] using hnorm₀ a'
      · intro a b hne
        induction a using Fin.lastCases with
        | last =>
          induction b using Fin.lastCases with
          | last => exact absurd rfl hne
          | cast b' =>
            simp only [q, Fin.lastCases_last, Fin.lastCases_castSucc, q_last]
            have hpull : ∑ y : α, star (inv_nw * w_perp y) * q₀ b' y =
                star inv_nw * star (∑ y : α, star (q₀ b' y) * w_perp y) := by
              sum_ring [star_sum, star_mul, star_star]
            rw [hpull, hperp b', star_zero, mul_zero]
        | cast a' =>
          induction b using Fin.lastCases with
          | last =>
            simp only [q, Fin.lastCases_last, Fin.lastCases_castSucc, q_last]
            have hpull : ∑ y : α, star (q₀ a' y) * (inv_nw * w_perp y) =
                inv_nw * ∑ y : α, star (q₀ a' y) * w_perp y := by
              sum_ring
            rw [hpull, hperp a', mul_zero]
          | cast b' =>
            simpa only [q, Fin.lastCases_castSucc] using
              horth₀ a' b' fun h => hne (congrArg Fin.castSucc h)
      · intro b y
        induction b using Fin.lastCases with
        | last =>
          rw [Fin.sum_univ_castSucc]
          simp only [q, R, of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, q_last]
          have hnw_ne : (nw : K) ≠ 0 := by
            rw [RCLike.ofReal_ne_zero]
            exact hnw_pos.ne'
          have hmul : (nw : K) * (inv_nw * w_perp y) = w_perp y := by
            dsimp only [inv_nw]
            rw [← mul_assoc, mul_inv_cancel₀ hnw_ne, one_mul]
          rw [hmul]
          dsimp only [w_perp]
          ring
        | cast b' =>
          rw [Fin.sum_univ_castSucc]
          simp only [q, R, of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul,
            add_zero]
          exact hspan₀ b' y

/-- Exact Pythagorean identity for the orthogonal residual of `m : α → K` against a pairwise
orthogonal `{0, 1}`-norm family `q : Fin k → α → K`. -/
private theorem bessel_residual_norm_sq {α K : Type*} [Fintype α] [RCLike K] {k : ℕ}
    (q : Fin k → α → K)
    (hq_norm : ∀ a, (∑ y : α, ‖q a y‖ ^ 2 = 1) ∨ q a = 0)
    (hq_orth : ∀ a b, a ≠ b → ∑ y : α, star (q a y) * q b y = 0)
    (m : α → K) :
    let c : Fin k → K := fun a => ∑ y : α, m y * q a y
    let res : α → K := fun y => m y - ∑ a : Fin k, c a * star (q a y)
    ∑ y : α, ‖res y‖ ^ 2 = (∑ y : α, ‖m y‖ ^ 2) - ∑ a : Fin k, ‖c a‖ ^ 2 := by
  intro c res
  apply (RCLike.ofReal_inj (K := K)).mp
  rw [ofReal_sum_norm_sq, RCLike.ofReal_sub, ofReal_sum_norm_sq, ofReal_sum_norm_sq]
  have h1 : ∀ y : α, star (res y) * res y =
      star (m y) * m y - (∑ a : Fin k, star (c a) * (m y * q a y)) -
        (∑ b : Fin k, c b * (star (m y) * star (q b y))) +
        ∑ a : Fin k, ∑ b : Fin k, star (c a) * c b * (q a y * star (q b y)) := fun y => by
    sum_ring [res, star_sub, star_sum, star_mul, star_star]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ha : ∑ y : α, ∑ a : Fin k, star (c a) * (m y * q a y) =
      ∑ a : Fin k, star (c a) * c a := by
    sum_ring [c]
  have hb : ∑ y : α, ∑ b : Fin k, c b * (star (m y) * star (q b y)) =
      ∑ b : Fin k, star (c b) * c b := by
    sum_ring [c, star_sum, star_mul]
  have hab : ∑ y : α, ∑ a : Fin k, ∑ b : Fin k, star (c a) * c b * (q a y * star (q b y)) =
      ∑ a : Fin k, star (c a) * c a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin k,
        ∑ y : α, star (c a) * c b * (q a y * star (q b y)) =
          star (c a) * c b * star (∑ y : α, star (q a y) * q b y) := fun b => by
      sum_ring [star_sum, star_mul, star_star]
    simp_rw [hinner]
    rw [Finset.sum_eq_single a]
    · rcases hq_norm a with hunit | hzero
      · have hnorm_a := (ofReal_sum_norm_sq Finset.univ (q a)).symm
        rw [hunit, RCLike.ofReal_one] at hnorm_a
        rw [hnorm_a, star_one, mul_one]
      · simp [c, hzero]
    · intro b _ hne
      rw [hq_orth a b hne.symm, star_zero, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ a) hnot
  rw [ha, hb, hab]
  ring

open Classical in
/-- **Over-`ℤ` Paley character orthogonality and `RCLike` Frobenius / bounded-entry rigidity**:
for every finite field `F` of odd cardinality `q = Fintype.card F` and every `RCLike` scalar field
`K` (`ℝ` or `ℂ`), the `{0, 1}` Paley quadratic-residue matrix `P` satisfies
`((√q - 1) ^ 2 / 4) * (q - r - 1) ≤ ∑ x, ∑ y, ‖P x y - L x y‖ ^ 2` for every matrix `L` of rank
at most `r`, and `(√q - 1) ^ 2 * (q - r - 1) ≤ 4 * (θ + 1) ^ 2 * diffCount P L` whenever
`∀ x y, ‖L x y‖ ≤ θ`. -/
theorem paley_frobSq_and_bounded_rigidity {F K : Type*} [Field F] [Fintype F] [RCLike K]
    (hodd : Fintype.card F % 2 = 1) {r : ℕ}
    (L : Matrix F F K) (hL : L.rank ≤ r) :
    let q := Fintype.card F
    let P : Matrix F F K := Matrix.of fun x y => if y ≠ x ∧ IsSquare (y - x) then 1 else 0
    ((Real.sqrt q - 1) ^ 2 / 4) * ((q - r - 1 : ℕ) : ℝ) ≤
      ∑ x : F, ∑ y : F, ‖P x y - L x y‖ ^ 2 ∧
    ∀ θ : ℝ, (∀ x y, ‖L x y‖ ≤ θ) →
      (Real.sqrt q - 1) ^ 2 * ((q - r - 1 : ℕ) : ℝ) ≤
        4 * (θ + 1) ^ 2 * (diffCount P L : ℝ) := by
  dsimp only
  set q := Fintype.card F
  let P : Matrix F F K := Matrix.of fun x y => if y ≠ x ∧ IsSquare (y - x) then 1 else 0
  -- Factor `L = C_fac * D_fac` through `Fin L.rank` and adjoin the all-ones constraint.
  obtain ⟨C_fac, D_fac, hL_fac⟩ := L.exists_eq_mul_rank
  let k := L.rank + 1
  let v_con : Fin k → F → K :=
    Fin.lastCases (fun _ => (1 : K)) (fun t y => star (D_fac t y))
  obtain ⟨q_con, R_con, hq_norm, hq_orth, hq_span⟩ := exists_orth_decomp_rclike k v_con
  -- Orthogonal-projection columns `u z : F → K`.
  let u : F → F → K := fun z y =>
    (if y = z then (1 : K) else 0) - ∑ a : Fin k, star (q_con a z) * q_con a y
  have hu_orth_q : ∀ (z : F) (a₀ : Fin k), ∑ y : F, star (q_con a₀ y) * u z y = 0 :=
    fun z a₀ => by
      have hexp : ∑ y : F, star (q_con a₀ y) * u z y =
          star (q_con a₀ z) -
            ∑ a : Fin k, star (q_con a z) * (∑ y : F, star (q_con a₀ y) * q_con a y) := by
        sum_ring [u, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [hexp, Finset.sum_eq_single a₀]
      · rcases hq_norm a₀ with hunit | hzero
        · have h1 := (ofReal_sum_norm_sq Finset.univ (q_con a₀)).symm
          rw [hunit, RCLike.ofReal_one] at h1
          rw [h1, mul_one, sub_self]
        · simp [hzero]
      · intro a _ hne
        rw [hq_orth a₀ a hne.symm, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ a₀) hnot
  have hu_orth_v : ∀ (z : F) (b : Fin k), ∑ y : F, star (v_con b y) * u z y = 0 :=
    fun z b => by
      have hexp : ∑ y : F, star (v_con b y) * u z y =
          ∑ a : Fin k, star (R_con a b) * (∑ y : F, star (q_con a y) * u z y) := by
        sum_ring [hq_span, star_sum, star_mul]
      rw [hexp]
      exact Finset.sum_eq_zero fun a _ => by rw [hu_orth_q z a, mul_zero]
  have hu_sum0 : ∀ z : F, ∑ y : F, u z y = 0 := fun z => by
    have h1 := hu_orth_v z (Fin.last L.rank)
    simpa only [v_con, Fin.lastCases_last, star_one, one_mul] using h1
  have hu_L0 : ∀ z : F, L *ᵥ u z = 0 := fun z => by
    have hD0 : D_fac *ᵥ u z = 0 := funext fun t => by
      have ht := hu_orth_v z t.castSucc
      simpa only [v_con, Fin.lastCases_castSucc, star_star, mulVec, dotProduct,
        Pi.zero_apply] using ht
    rw [hL_fac, ← mulVec_mulVec, hD0, mulVec_zero]
  -- Trace of the orthogonal projector: `∑ z, ∑ y, ‖u z y‖ ^ 2 ≥ q - r - 1`.
  have htrace_ge : ((q - r - 1 : ℕ) : ℝ) ≤ ∑ z : F, ∑ y : F, ‖u z y‖ ^ 2 := by
    have hcol_norm : ∀ z : F,
        ∑ y : F, ‖u z y‖ ^ 2 = 1 - ∑ a : Fin k, ‖q_con a z‖ ^ 2 := fun z => by
      let m_z : F → K := fun y => if y = z then 1 else 0
      have hb := bessel_residual_norm_sq q_con hq_norm hq_orth m_z
      have hres_eq : ∀ y : F,
          m_z y - (∑ a : Fin k, (∑ w : F, m_z w * q_con a w) * star (q_con a y)) =
            star (u z y) := fun y => by
        dsimp only [m_z, u]
        rw [star_sub, star_sum]
        congr 1
        · split_ifs <;> simp
        · refine Finset.sum_congr rfl fun a _ => ?_
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            star_mul, star_star]
          ring
      have hlhs : ∑ y : F, ‖u z y‖ ^ 2 =
          ∑ y : F, ‖m_z y - ∑ a : Fin k, (∑ w : F, m_z w * q_con a w) * star (q_con a y)‖ ^ 2 :=
        Finset.sum_congr rfl fun y _ => by rw [hres_eq y, norm_star]
      have hm_sq : ∑ y : F, ‖m_z y‖ ^ 2 = 1 := by
        dsimp only [m_z]
        have hite : ∀ y : F, ‖if y = z then (1 : K) else 0‖ ^ 2 =
            if y = z then (1 : ℝ) else 0 := fun y => by
          split_ifs <;> simp
        simp_rw [hite]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hc_sq : ∑ a : Fin k, ‖∑ w : F, m_z w * q_con a w‖ ^ 2 =
          ∑ a : Fin k, ‖q_con a z‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [m_z]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hlhs, hb, hm_sq, hc_sq]
    have hsum_nn : 0 ≤ ∑ z : F, ∑ y : F, ‖u z y‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum_eq : ∑ z : F, ∑ y : F, ‖u z y‖ ^ 2 =
        (q : ℝ) - ∑ a : Fin k, ∑ z : F, ‖q_con a z‖ ^ 2 := by
      sum_ring [hcol_norm, q]
    have hq_le : ∑ a : Fin k, ∑ z : F, ‖q_con a z‖ ^ 2 ≤ (r : ℝ) + 1 := by
      have ha_le : ∀ a : Fin k, ∑ z : F, ‖q_con a z‖ ^ 2 ≤ 1 := fun a => by
        rcases hq_norm a with h1 | h0
        · exact h1.le
        · simp [h0]
      calc ∑ a : Fin k, ∑ z : F, ‖q_con a z‖ ^ 2
          ≤ ∑ _a : Fin k, (1 : ℝ) := Finset.sum_le_sum fun a _ => ha_le a
        _ = (L.rank : ℝ) + 1 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
            push_cast [k]
            rfl
        _ ≤ (r : ℝ) + 1 := by
            have hL_r : (L.rank : ℝ) ≤ (r : ℝ) := by exact_mod_cast hL
            linarith
    rcases le_or_gt q (r + 1) with hle | hgt
    · have h0 : q - r - 1 = 0 := by omega
      rw [h0, Nat.cast_zero]
      exact hsum_nn
    · have hcast : ((q - r - 1 : ℕ) : ℝ) = (q : ℝ) - (r : ℝ) - 1 := by
        have h1 : q - r - 1 + (r + 1) = q := by omega
        have h2 : ((q - r - 1 : ℕ) : ℝ) + ((r : ℝ) + 1) = (q : ℝ) := by exact_mod_cast h1
        linarith
      linarith
  -- Bessel upper bound row-by-row:
  -- `∑ x, ∑ z, ‖((P - L) *ᵥ u z) x‖ ^ 2 ≤ ∑ x, ∑ y, ‖P x y - L x y‖ ^ 2`.
  have hbessel_ub : ∑ z : F, ∑ x : F, ‖((P - L) *ᵥ u z) x‖ ^ 2 ≤
      ∑ x : F, ∑ y : F, ‖P x y - L x y‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    let m_x : F → K := fun y => P x y - L x y
    have hb := bessel_residual_norm_sq q_con hq_norm hq_orth m_x
    have hres_eq : ∀ z : F,
        ((P - L) *ᵥ u z) x =
          m_x z - ∑ a : Fin k, (∑ y : F, m_x y * q_con a y) * star (q_con a z) := fun z => by
      sum_ring [mulVec, dotProduct, u, m_x, Matrix.sub_apply, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hres_eq]
    rw [hb]
    have hnn : 0 ≤ ∑ a : Fin k, ‖∑ y : F, m_x y * q_con a y‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hfrob : ((Real.sqrt q - 1) ^ 2 / 4) * ((q - r - 1 : ℕ) : ℝ) ≤
      ∑ x : F, ∑ y : F, ‖P x y - L x y‖ ^ 2 := by
    calc ((Real.sqrt q - 1) ^ 2 / 4) * ((q - r - 1 : ℕ) : ℝ)
        ≤ ((Real.sqrt q - 1) ^ 2 / 4) * ∑ z : F, ∑ y : F, ‖u z y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left htrace_ge (by positivity)
      _ = ∑ z : F, ((Real.sqrt q - 1) ^ 2 / 4) * ∑ y : F, ‖u z y‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ∑ z : F, ∑ x : F, ‖((P - L) *ᵥ u z) x‖ ^ 2 := by
          refine Finset.sum_le_sum fun z _ => ?_
          have hPL : ∀ x : F, ((P - L) *ᵥ u z) x = (P *ᵥ u z) x := fun x => by
            rw [sub_mulVec, Pi.sub_apply, hu_L0 z, Pi.zero_apply, sub_zero]
          simp_rw [hPL]
          exact paley_mulVec_norm_sq_ge hodd (u z) (hu_sum0 z)
      _ ≤ ∑ x : F, ∑ y : F, ‖P x y - L x y‖ ^ 2 := hbessel_ub
  refine ⟨hfrob, fun θ hL_bd => ?_⟩
  have hP_norm : ∀ x y : F, ‖P x y‖ ≤ 1 := fun x y => by
    simp only [P, of_apply]
    split_ifs
    · simp only [norm_one, le_rfl]
    · simp only [norm_zero, zero_le_one]
  have hdiff_ub : ∑ x : F, ∑ y : F, ‖P x y - L x y‖ ^ 2 ≤
      (θ + 1) ^ 2 * (diffCount P L : ℝ) := by
    rw [← Fintype.sum_prod_type', diffCount_eq_card_filter]
    let D := Finset.univ.filter fun p : F × F => P p.1 p.2 ≠ L p.1 p.2
    have hsplit : ∑ p : F × F, ‖P p.1 p.2 - L p.1 p.2‖ ^ 2 =
        ∑ p ∈ D, ‖P p.1 p.2 - L p.1 p.2‖ ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ D) fun p _ hpD => ?_).symm
      have heq : P p.1 p.2 = L p.1 p.2 := by
        by_contra hne
        exact hpD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp only [heq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [hsplit]
    calc ∑ p ∈ D, ‖P p.1 p.2 - L p.1 p.2‖ ^ 2
        ≤ ∑ _p ∈ D, (θ + 1) ^ 2 := by
          refine Finset.sum_le_sum fun p _ => ?_
          have htri : ‖P p.1 p.2 - L p.1 p.2‖ ≤ θ + 1 := by
            have h1 := norm_sub_le (P p.1 p.2) (L p.1 p.2)
            linarith [hP_norm p.1 p.2, hL_bd p.1 p.2]
          exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = (θ + 1) ^ 2 * (D.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

end Matrix

end
