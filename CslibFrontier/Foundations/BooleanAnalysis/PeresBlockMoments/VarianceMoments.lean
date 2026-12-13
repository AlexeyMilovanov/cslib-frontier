/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PeresBlockMoments.ChainCrossing
import CslibFrontier.Foundations.BooleanAnalysis.PeresBlockMoments.SparseKhintchine
import CslibFrontier.Foundations.Probability.EfronStein

/-!
# Symmetric Efron–Stein variance and third-moment bounds for Peres block sums

Fourth-moment, Efron–Stein variance, and third-moment estimates for the paired outer block
differences `blockPairDiff` and their sum of squares `blockPairDiffSqSum` used in Peres's
asymptotic noise-sensitivity proof [Peres][Peres2004], [O'Donnell, Section 5.5][ODonnell2014],
[EfronStein1981], [Steele1986].

## Main results

* `Cslib.BitString.variance_blockPairDiffSqSum_le`: symmetric Efron–Stein variance upper bound for
  `blockPairDiffSqSum` ([EfronStein1981], [Steele1986]).
* `Cslib.BitString.expect_sum_blockPairDiff_pow_three_le`: third-moment upper bound
  `𝔼 [∑ r, blockPairDiff a z π ℓ hℓ r ^ 3] ≤ m √(3 + (∑ i, a i ^ 4) / m)`.

## Implementation notes

To avoid repeating local block-geometry definitions across perturbation lemmas, the outer-block
predicate `IsOuterBlock`, mirror index `mirrorBlock`, pair projection `outerPairIndex`,
product-indexed sum of squares `blockPairDiffSqSumOfProd`, and leave-one-out block sum
`blockSumErase` are defined as private helpers. The Efron–Stein bound is obtained by transferring
`Fintype.expect_expect_sq_sub_le_sum_expect_expect_sq_sub_update` to `(ι → Bool) × (ι → Fin m)` via
`Equiv.arrowProdEquivProdArrow` and bounding each coordinate resampling separately for outer and
middle target blocks.

## References

* [B. Efron, C. Stein, *The Jackknife Estimate of Variance*][EfronStein1981]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [Y. Peres, *Noise stability of weighted majority*][Peres2004]
* [J. M. Steele, *An Efron-Stein Inequality for Nonsymmetric Statistics*][Steele1986]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Fourth moment of a single block sum -/

private theorem expect_mul_of_indep_coord {m : ℕ} [NeZero m] (k : ι)
    (fX : Bool → Fin m → ℝ) (fY : (ι → Bool) → (ι → Fin m) → ℝ)
    (hYz : ∀ z π b, fY (update z k b) π = fY z π)
    (hYπ : ∀ z π c, fY z (update π k c) = fY z π) :
    (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, fX (z k) (π k) * fY z π) =
      (𝔼 b : Bool, 𝔼 c : Fin m, fX b c) * (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, fY z π) := by
  rw [← Fintype.expect_expect_update
    (fun z : ι → Bool => 𝔼 π : ι → Fin m, fX (z k) (π k) * fY z π) k]
  have hπ (z : ι → Bool) (b : Bool) : (𝔼 π : ι → Fin m, fX b (π k) * fY z π) =
      (𝔼 c : Fin m, fX b c) * (𝔼 π : ι → Fin m, fY z π) := by
    rw [← Fintype.expect_expect_update (fun π : ι → Fin m => fX b (π k) * fY z π) k]
    simp only [update_self, hYπ, ← expect_mul]
    rw [← mul_expect]
  simp only [update_self, hYz, hπ, ← expect_mul, ← mul_expect]

private theorem expect_blockTerm_pow_odd {m : ℕ} (r : Fin m) (w : ℝ)
    {n : ℕ} (hn : Odd n) :
    𝔼 b : Bool, 𝔼 c : Fin m, (if c = r then w * signVal b else 0) ^ n = 0 := by
  rw [Finset.expect_comm]
  refine expect_eq_zero fun c _ => ?_
  rw [Fintype.expect_bool, signVal_false, signVal_true]
  split_ifs
  · rw [mul_one, mul_neg_one, hn.neg_pow, add_neg_cancel, zero_div]
  · rw [zero_pow hn.pos.ne', add_zero, zero_div]

private theorem expect_blockTerm_pow_even {m : ℕ} (r : Fin m) (w : ℝ)
    {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) :
    𝔼 b : Bool, 𝔼 c : Fin m, (if c = r then w * signVal b else 0) ^ n = w ^ n / m := by
  rw [Finset.expect_comm]
  have hb (c : Fin m) :
      (𝔼 b : Bool, (if c = r then w * signVal b else 0) ^ n) =
        if c = r then w ^ n else 0 := by
    rw [Fintype.expect_bool, signVal_false, signVal_true]
    split_ifs
    · rw [mul_one, mul_neg_one, hn.neg_pow]
      ring
    · rw [zero_pow hn0, add_zero, zero_div]
  simp only [hb, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_ite_eq',
    mem_univ, ite_true]

private theorem expect_blockSum_pow_four {m : ℕ} [NeZero m] (a : ι → ℝ) (r : Fin m) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, blockSum a z π r ^ 4 =
      3 / (m : ℝ) ^ 2 * (∑ i, a i ^ 2) ^ 2 + (1 / (m : ℝ) - 3 / (m : ℝ) ^ 2) * ∑ i, a i ^ 4 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  let S : Finset ι → (ι → Bool) → (ι → Fin m) → ℝ := fun s z π =>
    ∑ i ∈ s, if π i = r then a i * signVal (z i) else 0
  have hS_sq (s : Finset ι) :
      𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, S s z π ^ 2 = (∑ i ∈ s, a i ^ 2) / m := by
    let a' : ι → ℝ := fun i => if i ∈ s then a i else 0
    have hEq (z : ι → Bool) (π : ι → Fin m) : S s z π = blockSum a' z π r := by
      simp only [S, blockSum, sum_filter, a']
      exact (sum_congr rfl fun i hi => by simp [hi]).trans
        (sum_subset (subset_univ s) fun i _ hi => by simp [hi])
    have hsum : ∑ i, a' i ^ 2 = ∑ i ∈ s, a i ^ 2 := by
      simp only [a', ite_pow, zero_pow two_ne_zero, sum_ite_mem, univ_inter]
    simpa only [hEq, hsum] using expect_blockSum_sq a' r
  -- Induct on the coordinate set `s`, expanding `(X_k + S s)^4` and factoring out `(z k, π k)`.
  have hS_four : ∀ s : Finset ι, 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, S s z π ^ 4 =
      3 / (m : ℝ) ^ 2 * (∑ i ∈ s, a i ^ 2) ^ 2 +
        (1 / (m : ℝ) - 3 / (m : ℝ) ^ 2) * ∑ i ∈ s, a i ^ 4 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp [S]
    | insert k s hk ih =>
      have hS_upd_z (z : ι → Bool) (π : ι → Fin m) (b : Bool) : S s (update z k b) π = S s z π :=
        sum_congr rfl fun i hi => by rw [update_of_ne (fun h : i = k => hk (h ▸ hi))]
      have hS_upd_π (z : ι → Bool) (π : ι → Fin m) (c : Fin m) : S s z (update π k c) = S s z π :=
        sum_congr rfl fun i hi => by rw [update_of_ne (fun h : i = k => hk (h ▸ hi))]
      have hexp (z : ι → Bool) (π : ι → Fin m) : S (insert k s) z π ^ 4 =
          (if π k = r then a k * signVal (z k) else 0) ^ 4 * 1 +
          4 * ((if π k = r then a k * signVal (z k) else 0) ^ 3 * S s z π) +
          6 * ((if π k = r then a k * signVal (z k) else 0) ^ 2 * S s z π ^ 2) +
          4 * ((if π k = r then a k * signVal (z k) else 0) ^ 1 * S s z π ^ 3) + S s z π ^ 4 := by
        simp only [S, sum_insert hk]
        ring
      simp only [hexp, expect_add_distrib, ← mul_expect]
      rw [expect_mul_of_indep_coord k (fun b c => (if c = r then a k * signVal b else 0) ^ 4)
          (fun _ _ => 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl),
        expect_mul_of_indep_coord k (fun b c => (if c = r then a k * signVal b else 0) ^ 3)
          (fun z π => S s z π) hS_upd_z hS_upd_π,
        expect_mul_of_indep_coord k (fun b c => (if c = r then a k * signVal b else 0) ^ 2)
          (fun z π => S s z π ^ 2)
          (fun z π b => by rw [hS_upd_z]) (fun z π c => by rw [hS_upd_π]),
        expect_mul_of_indep_coord k (fun b c => (if c = r then a k * signVal b else 0) ^ 1)
          (fun z π => S s z π ^ 3)
          (fun z π b => by rw [hS_upd_z]) (fun z π c => by rw [hS_upd_π]),
        expect_blockTerm_pow_even r (a k) (n := 4) ⟨2, rfl⟩ (by norm_num),
        expect_blockTerm_pow_odd r (a k) (n := 3) ⟨1, rfl⟩,
        expect_blockTerm_pow_even r (a k) even_two two_ne_zero,
        expect_blockTerm_pow_odd r (a k) odd_one,
        Fintype.expect_const, Fintype.expect_const, hS_sq s, ih, sum_insert hk, sum_insert hk]
      field_simp
      ring
  simpa only [S, blockSum, sum_filter] using hS_four Finset.univ

/-! ### Efron–Stein inequality on product-function spaces -/

/-- Efron–Stein variance inequality on product-function spaces `(ι → α) × (ι → β)`. -/
private theorem efronStein_prod_fun_le {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (F : (ι → α) × (ι → β) → ℝ) :
    2 * (𝔼 p : (ι → α) × (ι → β), (F p - 𝔼 q : (ι → α) × (ι → β), F q) ^ 2) ≤
      ∑ i : ι, 𝔼 u : ι → α × β, 𝔼 x : α × β, 𝔼 x' : α × β,
        (F (fun k => (update u i x k).1, fun k => (update u i x k).2) -
          F (fun k => (update u i x' k).1, fun k => (update u i x' k).2)) ^ 2 := by
  let V : (ι → α × β) → ℝ := fun u => F (fun i => (u i).1, fun i => (u i).2)
  let e := Fintype.equivFin ι
  let g : (Fin (Fintype.card ι) → α × β) → ℝ := fun u => V (fun i => u (e i))
  -- Rewrite twice the variance as the expected squared difference of independent copies.
  have hvar2 : 2 * (𝔼 p : (ι → α) × (ι → β), (F p - 𝔼 q, F q) ^ 2) =
      𝔼 u, 𝔼 v, (g u - g v) ^ 2 := by
    have hpair : 2 * (𝔼 x, (F x - 𝔼 y, F y) ^ 2) = 𝔼 x, 𝔼 y, (F x - F y) ^ 2 := by
      set μ := 𝔼 y, F y
      have h0 : 𝔼 x, (F x - μ) = 0 := by rw [expect_sub_distrib, Fintype.expect_const, sub_self]
      have h1 (y : (ι → α) × (ι → β)) :
          (𝔼 x, (F x - F y) ^ 2) = (𝔼 x, (F x - μ) ^ 2) + (F y - μ) ^ 2 := by
        have hsq : (𝔼 x, (F x - F y) ^ 2) =
            𝔼 x, ((F x - μ) ^ 2 + 2 * (μ - F y) * (F x - μ) + (F y - μ) ^ 2) :=
          expect_congr rfl fun _ _ => by ring
        rw [hsq, expect_add_distrib, expect_add_distrib, ← mul_expect, h0, mul_zero, add_zero,
          Fintype.expect_const]
      rw [Finset.expect_comm]
      simp only [h1, expect_add_distrib, Fintype.expect_const]
      ring
    rw [hpair]
    let eAll :=
      (Equiv.arrowProdEquivProdArrow (α := ι) (β := fun _ => α) (γ := fun _ => β)).symm.trans
        (e.arrowCongr (Equiv.refl (α × β)))
    have hg_eq (p' : (ι → α) × (ι → β)) : g (eAll p') = F p' := by
      simp [g, eAll, V]
    exact Fintype.expect_equiv eAll _ _ fun p =>
      Fintype.expect_equiv eAll _ _ fun q => by rw [hg_eq p, hg_eq q]
  rw [hvar2]
  -- Apply `Fintype.expect_expect_sq_sub_le_sum_expect_expect_sq_sub_update` and transport back.
  refine (Fintype.expect_expect_sq_sub_le_sum_expect_expect_sq_sub_update g).trans_eq ?_
  rw [← e.symm.sum_comp]
  refine sum_congr rfl fun j _ => ?_
  have hstep : (𝔼 u, 𝔼 x', (g u - g (update u j x')) ^ 2) =
      𝔼 u : ι → α × β, 𝔼 x' : α × β, (V u - V (update u (e.symm j) x')) ^ 2 :=
    Fintype.expect_equiv (e.symm.arrowCongr (Equiv.refl (α × β))) _ _ fun u =>
      expect_congr rfl fun x' _ => by
        have heu : (e.symm.arrowCongr (Equiv.refl (α × β))) u = fun i => u (e i) := by
          funext i
          simp
        have hupd : (fun i => update u j x' (e i)) = update (fun i => u (e i)) (e.symm j) x' :=
          update_comp_equiv u e j x'
        simp only [g, heu, hupd]
  rw [hstep, ← Fintype.expect_expect_update (fun u : ι → α × β =>
      𝔼 x' : α × β, (V u - V (update u (e.symm j) x')) ^ 2) (e.symm j)]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    expect_congr rfl fun _ _ => by rw [update_idem]

/-! ### Perturbation bounds and outer-block geometry -/

/-- Centered perturbation inequality for `(|x + t| - |y|)² - (|x| - |y|)² - a²` when `|t| = |a|`. -/
private theorem abs_pairDiffSq_pert_le {a x y t : ℝ} (ht : |t| = |a|) :
    |((|x + t| - |y|) ^ 2 - (|x| - |y|) ^ 2) - a ^ 2| ≤ 2 * |a| * (|x| + |y|) := by
  have ht2 : t ^ 2 = a ^ 2 := by rw [← sq_abs, ht, sq_abs]
  have hsq : |x + t| ^ 2 - |x| ^ 2 = 2 * t * x + a ^ 2 := by
    rw [sq_abs, sq_abs]
    nlinarith
  have hdiff : ((|x + t| - |y|) ^ 2 - (|x| - |y|) ^ 2) - a ^ 2 =
      2 * t * x - 2 * |y| * (|x + t| - |x|) := by linarith
  rw [hdiff]
  have hd : |(|x + t| - |x|)| ≤ |a| := by
    simpa only [add_sub_cancel_left, ht] using abs_abs_sub_abs_le_abs_sub (x + t) x
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_abs, ht]
  nlinarith [abs_nonneg y]

/-- Uncentered squared perturbation bound for `(|x + t| - |y|)² - (|x| - |y|)²` when `|t| = |a|`. -/
private theorem sq_pairDiffSq_pert_le {a x y t : ℝ} (ht : |t| = |a|) :
    ((|x + t| - |y|) ^ 2 - (|x| - |y|) ^ 2) ^ 2 ≤ 8 * a ^ 2 * (x ^ 2 + y ^ 2) + 2 * a ^ 4 := by
  set d := |x + t| - |x|
  have hd2 : d ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs d, ← sq_abs a]
    exact sq_le_sq.mpr (by
      simpa only [d, add_sub_cancel_left, ht, abs_abs] using abs_abs_sub_abs_le_abs_sub (x + t) x)
  have hxy : (|x| - |y|) ^ 2 ≤ x ^ 2 + y ^ 2 := by
    have hx := sq_abs x
    have hy := sq_abs y
    nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  have hfac : (|x + t| - |y|) ^ 2 - (|x| - |y|) ^ 2 = d * (2 * (|x| - |y|) + d) := by
    dsimp only [d]
    ring
  rw [hfac, mul_pow]
  have h2 : (2 * (|x| - |y|) + d) ^ 2 ≤ 8 * (|x| - |y|) ^ 2 + 2 * d ^ 2 := by
    nlinarith [sq_nonneg (2 * (|x| - |y|) - d)]
  nlinarith [sq_nonneg d, sq_nonneg a, sq_nonneg x, sq_nonneg y]

/-- Difference of two centered squared pair-difference perturbations when `|t₁| = |t₂| = |a|`. -/
private theorem sq_pairDiffSq_pert_sub_le {a x₁ y₁ t₁ x₂ y₂ t₂ : ℝ}
    (ht₁ : |t₁| = |a|) (ht₂ : |t₂| = |a|) :
    ((((|x₁ + t₁| - |y₁|) ^ 2 - (|x₁| - |y₁|) ^ 2) - a ^ 2) -
      (((|x₂ + t₂| - |y₂|) ^ 2 - (|x₂| - |y₂|) ^ 2) - a ^ 2)) ^ 2 ≤
      16 * a ^ 2 * (x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2) := by
  have habs : |(((|x₁ + t₁| - |y₁|) ^ 2 - (|x₁| - |y₁|) ^ 2) - a ^ 2) -
      (((|x₂ + t₂| - |y₂|) ^ 2 - (|x₂| - |y₂|) ^ 2) - a ^ 2)| ≤
      2 * |a| * (|x₁| + |y₁| + |x₂| + |y₂|) :=
    (abs_sub _ _).trans <|
      (add_le_add (abs_pairDiffSq_pert_le ht₁) (abs_pairDiffSq_pert_le ht₂)).trans_eq (by ring)
  have hsq1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at hsq1
  have hx1 := sq_abs x₁
  have hy1 := sq_abs y₁
  have hx2 := sq_abs x₂
  have hy2 := sq_abs y₂
  have ha := sq_abs a
  have hcs : (|x₁| + |y₁| + |x₂| + |y₂|) ^ 2 ≤ 4 * (x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2) := by
    nlinarith [sq_nonneg (|x₁| - |y₁|), sq_nonneg (|x₁| - |x₂|), sq_nonneg (|x₁| - |y₂|),
      sq_nonneg (|y₁| - |x₂|), sq_nonneg (|y₁| - |y₂|), sq_nonneg (|x₂| - |y₂|)]
  nlinarith [sq_nonneg a]

/-- The mirror block `m - 1 - j` of `j : Fin m`. -/
private def mirrorBlock {m : ℕ} (j : Fin m) : Fin m :=
  ⟨m - 1 - j.val, by omega⟩

private theorem mirrorBlock_mirrorBlock {m : ℕ} (j : Fin m) :
    mirrorBlock (mirrorBlock j) = j := by
  apply Fin.ext
  dsimp only [mirrorBlock]
  omega

/-- Predicate indicating that block `j : Fin m` belongs to one of the `ℓ` outer pairs. -/
private def IsOuterBlock (m ℓ : ℕ) (j : Fin m) : Prop :=
  j.val < ℓ ∨ m - ℓ ≤ j.val

private instance (m ℓ : ℕ) : DecidablePred (IsOuterBlock m ℓ) :=
  fun j => inferInstanceAs (Decidable (j.val < ℓ ∨ m - ℓ ≤ j.val))

/-- The outer-pair index `p : Fin ℓ` containing an outer block `j : Fin m`. -/
private def outerPairIndex {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (j : Fin m) (hj : IsOuterBlock m ℓ j) :
    Fin ℓ :=
  if h : j.val < ℓ then ⟨j.val, h⟩
  else ⟨m - 1 - j.val, by
    have := j.isLt
    rcases hj with _ | _ <;> omega⟩

private theorem mem_outerPair_iff {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (j : Fin m) (hj : IsOuterBlock m ℓ j)
    (p : Fin ℓ) :
    (j = ⟨p.val, by omega⟩ ∨ j = ⟨m - 1 - p.val, by omega⟩) ↔ p = outerPairIndex hℓ j hj := by
  have hp := p.isLt
  have hjlt := j.isLt
  simp only [outerPairIndex, Fin.ext_iff]
  split_ifs with h
  · refine ⟨fun h' => ?_, fun h' => Or.inl ?_⟩
    · rcases h' with h' | h' <;> (dsimp only at h' ⊢; omega)
    · dsimp only at h' ⊢
      omega
  · have := hj.resolve_left h
    refine ⟨fun h' => ?_, fun h' => Or.inr ?_⟩
    · rcases h' with h' | h' <;> (dsimp only at h' ⊢; omega)
    · dsimp only at h' ⊢
      omega

private theorem ne_outerPair_of_not_isOuter {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (j : Fin m)
    (hj : ¬IsOuterBlock m ℓ j) (p : Fin ℓ) :
    j ≠ ⟨p.val, by omega⟩ ∧ j ≠ ⟨m - 1 - p.val, by omega⟩ := by
  have hp := p.isLt
  simp only [IsOuterBlock, not_or, not_lt, not_le] at hj
  constructor
  · intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega

/-- `blockPairDiffSqSum` viewed on the bundled coordinate assignment `v : ι → Bool × Fin m`. -/
private noncomputable def blockPairDiffSqSumOfProd {m ℓ : ℕ} (a : ι → ℝ) (hℓ : 2 * ℓ ≤ m)
    (v : ι → Bool × Fin m) : ℝ :=
  blockPairDiffSqSum a (fun k => (v k).1) (fun k => (v k).2) ℓ hℓ

/-- The block sum of `j : Fin m` with coordinate `i` zeroed out. -/
private def blockSumErase {m : ℕ} (a : ι → ℝ) (i : ι) (u : ι → Bool × Fin m) (j : Fin m) : ℝ :=
  blockSum (update a i 0) (fun k => (u k).1) (fun k => (u k).2) j

/-- Moving coordinate `i` to `(b, c)` adds `a i * signVal b` only to block `c`. -/
private theorem blockSum_update_eq {m : ℕ} (a : ι → ℝ) (i : ι) (u : ι → Bool × Fin m)
    (b : Bool) (c j : Fin m) :
    blockSum a (fun k => (update u i (b, c) k).1) (fun k => (update u i (b, c) k).2) j =
      blockSumErase a i u j + if c = j then a i * signVal b else 0 := by
  simp only [blockSumErase, blockSum, sum_filter]
  have herase : (∑ k ∈ Finset.univ.erase i,
      if (update u i (b, c) k).2 = j then a k * signVal (update u i (b, c) k).1 else 0) =
      ∑ k ∈ Finset.univ.erase i, if (u k).2 = j then update a i 0 k * signVal (u k).1 else 0 :=
    sum_congr rfl fun _ hk => by simp only [update_of_ne (mem_erase.mp hk).1]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i), herase,
    update_self, update_self, zero_mul, ite_self, zero_add, add_comm]

/-- Rewriting the `outerPairIndex`-th summand when perturbing an outer block `j` by `t₁` and
its mirror block `mirrorBlock j` by `t₂`. -/
private theorem outer_pair_term_eq {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (W0 : Fin m → ℝ)
    (j : Fin m) (hj : IsOuterBlock m ℓ j) (t₁ t₂ : ℝ) :
    (|W0 ⟨(outerPairIndex hℓ j hj).val, by omega⟩ +
        (if j = ⟨(outerPairIndex hℓ j hj).val, by omega⟩ then t₁ else t₂)| -
      |W0 ⟨m - 1 - (outerPairIndex hℓ j hj).val, by omega⟩ +
        (if j = ⟨m - 1 - (outerPairIndex hℓ j hj).val, by omega⟩ then t₁ else t₂)|) ^ 2 =
      (|W0 j + t₁| - |W0 (mirrorBlock j) + t₂|) ^ 2 := by
  have hjlt := j.isLt
  have hne : j ≠ mirrorBlock j := fun h => by
    have hv := congrArg Fin.val h
    dsimp only [mirrorBlock] at hv
    rcases hj with _ | _ <;> omega
  by_cases h1 : j.val < ℓ
  · have hleft : (⟨(outerPairIndex hℓ j hj).val, by omega⟩ : Fin m) = j :=
      Fin.ext (by simp [outerPairIndex, h1])
    have hright : (⟨m - 1 - (outerPairIndex hℓ j hj).val, by omega⟩ : Fin m) = mirrorBlock j :=
      Fin.ext (by simp [outerPairIndex, mirrorBlock, h1])
    rw [hleft, hright]
    simp [hne]
  · have h2 := hj.resolve_left h1
    have hleft : (⟨(outerPairIndex hℓ j hj).val, by omega⟩ : Fin m) = mirrorBlock j :=
      Fin.ext (by simp [outerPairIndex, mirrorBlock, h1])
    have hright : (⟨m - 1 - (outerPairIndex hℓ j hj).val, by omega⟩ : Fin m) = j := by
      apply Fin.ext
      simp only [outerPairIndex, h1, dite_false]
      omega
    rw [hleft, hright]
    simp only [hne, ite_true, ite_false]
    ring

private theorem outer_pair_term_zero {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (W0 : Fin m → ℝ)
    (j : Fin m) (hj : IsOuterBlock m ℓ j) :
    (|W0 ⟨(outerPairIndex hℓ j hj).val, by omega⟩| -
      |W0 ⟨m - 1 - (outerPairIndex hℓ j hj).val, by omega⟩|) ^ 2 =
      (|W0 j| - |W0 (mirrorBlock j)|) ^ 2 := by
  simpa only [ite_self, add_zero] using outer_pair_term_eq hℓ W0 j hj 0 0

private theorem blockPairDiffSqSumOfProd_update_sub_eq {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (a : ι → ℝ)
    (i : ι) (u : ι → Bool × Fin m) (c₁ c₂ : Bool) (j₁ j₂ : Fin m) :
    blockPairDiffSqSumOfProd a hℓ (update u i (c₁, j₁)) -
        blockPairDiffSqSumOfProd a hℓ (update u i (c₂, j₂)) =
      ∑ p : Fin ℓ,
        ((|blockSumErase a i u ⟨p.val, by omega⟩ +
            if j₁ = ⟨p.val, by omega⟩ then a i * signVal c₁ else 0| -
          |blockSumErase a i u ⟨m - 1 - p.val, by omega⟩ +
            if j₁ = ⟨m - 1 - p.val, by omega⟩ then a i * signVal c₁ else 0|) ^ 2 -
        (|blockSumErase a i u ⟨p.val, by omega⟩ +
            if j₂ = ⟨p.val, by omega⟩ then a i * signVal c₂ else 0| -
          |blockSumErase a i u ⟨m - 1 - p.val, by omega⟩ +
            if j₂ = ⟨m - 1 - p.val, by omega⟩ then a i * signVal c₂ else 0|) ^ 2) := by
  rw [blockPairDiffSqSumOfProd, blockPairDiffSqSum, blockPairDiffSqSumOfProd, blockPairDiffSqSum,
    ← sum_sub_distrib]
  simp only [blockPairDiff, sq_abs, blockSum_update_eq]

private theorem blockPairDiffSqSumOfProd_update_sub_one_outer_le {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m)
    {a : ι → ℝ} (i : ι) (u : ι → Bool × Fin m) (c₁ c₂ : Bool) {j₁ j₂ : Fin m}
    (hj₁ : IsOuterBlock m ℓ j₁) (hj₂ : ¬IsOuterBlock m ℓ j₂) :
    (blockPairDiffSqSumOfProd a hℓ (update u i (c₁, j₁)) -
        blockPairDiffSqSumOfProd a hℓ (update u i (c₂, j₂))) ^ 2 ≤
      8 * a i ^ 2 * (blockSumErase a i u j₁ ^ 2 + blockSumErase a i u (mirrorBlock j₁) ^ 2) +
        2 * a i ^ 4 := by
  rw [blockPairDiffSqSumOfProd_update_sub_eq hℓ a i u c₁ c₂ j₁ j₂,
    Finset.sum_eq_single (outerPairIndex hℓ j₁ hj₁) (fun p _ hne => by
      have hnr := not_or.mp ((mem_outerPair_iff hℓ j₁ hj₁ p).not.mpr hne)
      have hns := ne_outerPair_of_not_isOuter hℓ j₂ hj₂ p
      simp [hnr.1, hnr.2, hns.1, hns.2]) (fun h => absurd (mem_univ _) h)]
  have hns := ne_outerPair_of_not_isOuter hℓ j₂ hj₂ (outerPairIndex hℓ j₁ hj₁)
  simp only [hns.1, hns.2, ite_false, add_zero]
  rw [outer_pair_term_eq hℓ (blockSumErase a i u) j₁ hj₁ (a i * signVal c₁) 0,
    outer_pair_term_zero hℓ (blockSumErase a i u) j₁ hj₁, add_zero]
  exact sq_pairDiffSq_pert_le (by rw [abs_mul, abs_signVal, mul_one])

private theorem blockPairDiffSqSumOfProd_update_sub_both_outer_eq {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m)
    {a : ι → ℝ} (i : ι) (u : ι → Bool × Fin m) (b₁ b₂ : Bool) {r s : Fin m}
    (hr : IsOuterBlock m ℓ r) (hs : IsOuterBlock m ℓ s) :
    blockPairDiffSqSumOfProd a hℓ (update u i (b₁, r)) -
        blockPairDiffSqSumOfProd a hℓ (update u i (b₂, s)) =
      (((|blockSumErase a i u r + a i * signVal b₁| - |blockSumErase a i u (mirrorBlock r)|) ^ 2 -
        (|blockSumErase a i u r| - |blockSumErase a i u (mirrorBlock r)|) ^ 2) - a i ^ 2) -
      (((|blockSumErase a i u s + a i * signVal b₂| - |blockSumErase a i u (mirrorBlock s)|) ^ 2 -
        (|blockSumErase a i u s| - |blockSumErase a i u (mirrorBlock s)|) ^ 2) - a i ^ 2) := by
  by_cases hsame : outerPairIndex hℓ r hr = outerPairIndex hℓ s hs
  · rw [blockPairDiffSqSumOfProd_update_sub_eq hℓ a i u b₁ b₂ r s,
      Finset.sum_eq_single (outerPairIndex hℓ r hr) (fun p _ hne => by
        have hnr := not_or.mp ((mem_outerPair_iff hℓ r hr p).not.mpr hne)
        have hns := not_or.mp ((mem_outerPair_iff hℓ s hs p).not.mpr (hsame ▸ hne))
        simp [hnr.1, hnr.2, hns.1, hns.2]) (fun h => absurd (mem_univ _) h)]
    have hrel : s = r ∨ s = mirrorBlock r := by
      have h1 := (mem_outerPair_iff hℓ s hs (outerPairIndex hℓ r hr)).mpr hsame
      have h2 := (mem_outerPair_iff hℓ r hr (outerPairIndex hℓ r hr)).mpr rfl
      have hp := (outerPairIndex hℓ r hr).isLt
      simp only [Fin.ext_iff, mirrorBlock] at h1 h2 ⊢
      omega
    rcases hrel with rfl | rfl
    · rw [outer_pair_term_eq hℓ (blockSumErase a i u) s hr (a i * signVal b₁) 0,
        outer_pair_term_eq hℓ (blockSumErase a i u) s hr (a i * signVal b₂) 0]
      simp only [add_zero]
      ring
    · rw [outer_pair_term_eq hℓ (blockSumErase a i u) r hr (a i * signVal b₁) 0, hsame,
        outer_pair_term_eq hℓ (blockSumErase a i u) (mirrorBlock r) hs (a i * signVal b₂) 0]
      change ((|blockSumErase a i u r + a i * signVal b₁| -
          |blockSumErase a i u (mirrorBlock r) + 0|) ^ 2 -
        (|blockSumErase a i u (mirrorBlock r) + a i * signVal b₂| -
          |blockSumErase a i u (mirrorBlock (mirrorBlock r)) + 0|) ^ 2) = _
      rw [mirrorBlock_mirrorBlock]
      simp only [add_zero]
      ring
  · rw [blockPairDiffSqSumOfProd_update_sub_eq hℓ a i u b₁ b₂ r s,
      ← sum_subset (subset_univ ({outerPairIndex hℓ r hr, outerPairIndex hℓ s hs} : Finset (Fin ℓ)))
        (fun p _ hp => by
          simp only [mem_insert, mem_singleton, not_or] at hp
          have hnr := not_or.mp ((mem_outerPair_iff hℓ r hr p).not.mpr hp.1)
          have hns := not_or.mp ((mem_outerPair_iff hℓ s hs p).not.mpr hp.2)
          simp [hnr.1, hnr.2, hns.1, hns.2]), sum_pair hsame]
    have hns_r := not_or.mp ((mem_outerPair_iff hℓ s hs (outerPairIndex hℓ r hr)).not.mpr hsame)
    have hnr_s := not_or.mp
      ((mem_outerPair_iff hℓ r hr (outerPairIndex hℓ s hs)).not.mpr (Ne.symm hsame))
    simp only [hns_r.1, hns_r.2, hnr_s.1, hnr_s.2, ite_false, add_zero]
    rw [outer_pair_term_eq hℓ (blockSumErase a i u) r hr (a i * signVal b₁) 0,
      outer_pair_term_zero hℓ (blockSumErase a i u) r hr,
      outer_pair_term_eq hℓ (blockSumErase a i u) s hs (a i * signVal b₂) 0,
      outer_pair_term_zero hℓ (blockSumErase a i u) s hs]
    simp only [add_zero]
    ring

/-- Outer-block difference bound when moving coordinate `i` from `(b₁, r)` to `(b₂, s)`. -/
private theorem blockPairDiffSqSum_update_sub_outer_le {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) {a : ι → ℝ}
    (i : ι) (u : ι → Bool × Fin m) (b₁ b₂ : Bool) (r s : Fin m) :
    (blockPairDiffSqSumOfProd a hℓ (update u i (b₁, r)) -
        blockPairDiffSqSumOfProd a hℓ (update u i (b₂, s))) ^ 2 ≤
      if IsOuterBlock m ℓ r ∧ IsOuterBlock m ℓ s then
        16 * a i ^ 2 *
          (blockSumErase a i u r ^ 2 + blockSumErase a i u (mirrorBlock r) ^ 2 +
            blockSumErase a i u s ^ 2 + blockSumErase a i u (mirrorBlock s) ^ 2)
      else if IsOuterBlock m ℓ r then
        8 * a i ^ 2 * (blockSumErase a i u r ^ 2 + blockSumErase a i u (mirrorBlock r) ^ 2) +
          2 * a i ^ 4
      else if IsOuterBlock m ℓ s then
        8 * a i ^ 2 * (blockSumErase a i u s ^ 2 + blockSumErase a i u (mirrorBlock s) ^ 2) +
          2 * a i ^ 4
      else 0 := by
  by_cases hr : IsOuterBlock m ℓ r <;> by_cases hs : IsOuterBlock m ℓ s
  · simp only [hr, hs, and_self, ite_true]
    rw [blockPairDiffSqSumOfProd_update_sub_both_outer_eq hℓ i u b₁ b₂ hr hs]
    exact sq_pairDiffSq_pert_sub_le (by rw [abs_mul, abs_signVal, mul_one])
      (by rw [abs_mul, abs_signVal, mul_one])
  · simp only [hr, hs, and_false, ite_false, ite_true]
    exact blockPairDiffSqSumOfProd_update_sub_one_outer_le hℓ i u b₁ b₂ hr hs
  · simp only [hr, hs, false_and, ite_false, ite_true]
    rw [← neg_sub, neg_sq]
    exact blockPairDiffSqSumOfProd_update_sub_one_outer_le hℓ i u b₂ b₁ hs hr
  · simp only [hr, hs, and_self, ite_false]
    rw [blockPairDiffSqSumOfProd_update_sub_eq hℓ a i u b₁ b₂ r s, sum_eq_zero fun p _ => by
      have hnr := ne_outerPair_of_not_isOuter hℓ r hr p
      have hns := ne_outerPair_of_not_isOuter hℓ s hs p
      simp [hnr.1, hnr.2, hns.1, hns.2], zero_pow two_ne_zero]

/-! ### Variance and third-moment bounds (Lemma 4.4) -/

private theorem expect_not_isOuter_indicator {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) :
    (𝔼 j : Fin m, if ¬IsOuterBlock m ℓ j then (1 : ℝ) else 0) = ((m - 2 * ℓ : ℕ) : ℝ) / m := by
  have hcard : #{j : Fin m | ¬IsOuterBlock m ℓ j} = m - 2 * ℓ := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    have himg : (Finset.univ.filter fun j : Fin m => ¬IsOuterBlock m ℓ j).image Fin.val =
        Finset.Ico ℓ (m - ℓ) := by
      ext n
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico, IsOuterBlock, not_or, not_lt,
        not_le]
      exact ⟨fun ⟨_, hj, h⟩ => h ▸ hj, fun hn => ⟨⟨n, by omega⟩, hn, rfl⟩⟩
    rw [himg, Nat.card_Ico]
    omega
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, sum_boole, hcard]

private theorem expect_blockSumErase_sq_le_one {m : ℕ} [NeZero m] {a : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = m) (i : ι) (j : Fin m) :
    𝔼 u : ι → Bool × Fin m, blockSumErase a i u j ^ 2 ≤ 1 := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have heq : (𝔼 u : ι → Bool × Fin m, blockSumErase a i u j ^ 2) =
      𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, blockSum (update a i 0) z π j ^ 2 := by
    rw [← Fintype.expect_prod_type
      (fun p : (ι → Bool) × (ι → Fin m) => blockSum (update a i 0) p.1 p.2 j ^ 2)]
    exact (Fintype.expect_equiv
      (Equiv.arrowProdEquivProdArrow (α := ι) (β := fun _ => Bool) (γ := fun _ => Fin m)).symm
      _ _ fun _ => rfl).symm
  rw [heq, expect_blockSum_sq, div_le_one hmpos, ← ha]
  refine sum_le_sum fun k _ => ?_
  rcases eq_or_ne k i with rfl | hk
  · simp [update_self, sq_nonneg]
  · simp [update_of_ne hk]

private theorem expect_blockPairDiffSqSumOfProd_update_sq_le {m ℓ : ℕ} [NeZero m]
    (hℓ : 2 * ℓ ≤ m) {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = m) (i : ι) :
    (𝔼 u : ι → Bool × Fin m, 𝔼 x : Bool × Fin m, 𝔼 x' : Bool × Fin m,
        (blockPairDiffSqSumOfProd a hℓ (update u i x) -
          blockPairDiffSqSumOfProd a hℓ (update u i x')) ^ 2) ≤
      96 * a i ^ 2 + 4 * ((m - 2 * ℓ : ℕ) : ℝ) / m * a i ^ 4 := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hcase (b₁ b₂ : Bool) (r s : Fin m) :
      (𝔼 u : ι → Bool × Fin m,
        (blockPairDiffSqSumOfProd a hℓ (update u i (b₁, r)) -
          blockPairDiffSqSumOfProd a hℓ (update u i (b₂, s))) ^ 2) ≤
        64 * a i ^ 2 + (16 * a i ^ 2 + 2 * a i ^ 4) *
          ((if ¬IsOuterBlock m ℓ r then (1 : ℝ) else 0) +
            (if ¬IsOuterBlock m ℓ s then 1 else 0)) := by
    refine (expect_le_expect fun u _ =>
      blockPairDiffSqSum_update_sub_outer_le hℓ i u b₁ b₂ r s).trans ?_
    by_cases hr : IsOuterBlock m ℓ r <;> by_cases hs : IsOuterBlock m ℓ s
    · simp only [hr, hs, and_self, ite_true, not_true_eq_false, ite_false, add_zero, mul_zero]
      rw [← mul_expect, expect_add_distrib, expect_add_distrib, expect_add_distrib]
      nlinarith [expect_blockSumErase_sq_le_one ha i r,
        expect_blockSumErase_sq_le_one ha i (mirrorBlock r),
        expect_blockSumErase_sq_le_one ha i s,
        expect_blockSumErase_sq_le_one ha i (mirrorBlock s), sq_nonneg (a i)]
    · simp only [hr, hs, and_false, ite_false, ite_true, not_true_eq_false, not_false_eq_true,
        zero_add, mul_one]
      rw [expect_add_distrib, ← mul_expect, expect_add_distrib, Fintype.expect_const]
      nlinarith [expect_blockSumErase_sq_le_one ha i r,
        expect_blockSumErase_sq_le_one ha i (mirrorBlock r), sq_nonneg (a i)]
    · simp only [hr, hs, false_and, ite_false, ite_true, not_true_eq_false, not_false_eq_true,
        add_zero, mul_one]
      rw [expect_add_distrib, ← mul_expect, expect_add_distrib, Fintype.expect_const]
      nlinarith [expect_blockSumErase_sq_le_one ha i s,
        expect_blockSumErase_sq_le_one ha i (mirrorBlock s), sq_nonneg (a i)]
    · simp only [hr, hs, and_self, ite_false, not_false_eq_true, ite_true, Fintype.expect_const]
      positivity
  rw [Finset.expect_comm, expect_congr rfl fun _ _ => Finset.expect_comm ..]
  calc (𝔼 x : Bool × Fin m, 𝔼 x' : Bool × Fin m, 𝔼 u : ι → Bool × Fin m,
          (blockPairDiffSqSumOfProd a hℓ (update u i x) -
            blockPairDiffSqSumOfProd a hℓ (update u i x')) ^ 2)
      ≤ 𝔼 x : Bool × Fin m, 𝔼 x' : Bool × Fin m, (64 * a i ^ 2 + (16 * a i ^ 2 + 2 * a i ^ 4) *
          ((if ¬IsOuterBlock m ℓ x.2 then (1 : ℝ) else 0) +
            (if ¬IsOuterBlock m ℓ x'.2 then 1 else 0))) :=
        expect_le_expect fun x _ => expect_le_expect fun x' _ => hcase x.1 x'.1 x.2 x'.2
    _ = 64 * a i ^ 2 + (16 * a i ^ 2 + 2 * a i ^ 4) * (2 * ((m - 2 * ℓ : ℕ) : ℝ) / m) := by
        simp only [Fintype.expect_prod_type, expect_add_distrib, Fintype.expect_const, ← mul_expect]
        simp only [Fintype.expect_const, expect_not_isOuter_indicator hℓ]
        ring
    _ ≤ 96 * a i ^ 2 + 4 * ((m - 2 * ℓ : ℕ) : ℝ) / m * a i ^ 4 := by
        have hbm : ((m - 2 * ℓ : ℕ) : ℝ) / m ≤ 1 :=
          (div_le_one hmpos).mpr (by exact_mod_cast Nat.sub_le m (2 * ℓ))
        have h4 : 4 * ((m - 2 * ℓ : ℕ) : ℝ) / m = 4 * (((m - 2 * ℓ : ℕ) : ℝ) / m) := by ring
        have h2 : 2 * ((m - 2 * ℓ : ℕ) : ℝ) / m = 2 * (((m - 2 * ℓ : ℕ) : ℝ) / m) := by ring
        rw [h4, h2]
        nlinarith [sq_nonneg (a i)]

/-- **Lemma 4.4(1) (Symmetric Efron–Stein variance bound)** [EfronStein1981], [Steele1986]. -/
theorem variance_blockPairDiffSqSum_le {m ℓ : ℕ} (hm : 4 ≤ m) (hℓ : 2 * ℓ ≤ m) {a : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = m) :
    𝔼 p : (ι → Bool) × (ι → Fin m),
      (blockPairDiffSqSum a p.1 p.2 ℓ hℓ -
        𝔼 q : (ι → Bool) × (ι → Fin m), blockPairDiffSqSum a q.1 q.2 ℓ hℓ) ^ 2 ≤
      48 * m + 2 * ((m - 2 * ℓ : ℕ) : ℝ) / m * ∑ i, a i ^ 4 := by
  have : NeZero m := ⟨by omega⟩
  have hsum := (efronStein_prod_fun_le (fun p : (ι → Bool) × (ι → Fin m) =>
    blockPairDiffSqSum a p.1 p.2 ℓ hℓ)).trans
      (sum_le_sum fun i _ => expect_blockPairDiffSqSumOfProd_update_sq_le hℓ ha i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ha] at hsum
  have h4 : 4 * ((m - 2 * ℓ : ℕ) : ℝ) / m = 2 * (2 * ((m - 2 * ℓ : ℕ) : ℝ) / m) := by ring
  rw [h4] at hsum
  linarith

private theorem expect_abs_blockSum_pow_three_le {m : ℕ} [NeZero m] {a : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = m) (r : Fin m) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |blockSum a z π r| ^ 3 ≤ √(3 + (∑ i, a i ^ 4) / m) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let W : (ι → Bool) × (ι → Fin m) → ℝ := fun p => blockSum a p.1 p.2 r
  have hcs := Real.expect_mul_le_sqrt_mul_sqrt Finset.univ (fun p => |W p|) (fun p => W p ^ 2)
  have h3 : (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |blockSum a z π r| ^ 3) =
      𝔼 p : (ι → Bool) × (ι → Fin m), |W p| * W p ^ 2 := by
    rw [Fintype.expect_prod_type]
    refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
    simp only [W]
    rw [pow_succ, sq_abs, mul_comm]
  have h2 : (𝔼 p : (ι → Bool) × (ι → Fin m), |W p| ^ 2) = 1 := by
    simp only [sq_abs, Fintype.expect_prod_type, W, expect_blockSum_sq, ha, div_self hmpos.ne']
  have h4 : (𝔼 p : (ι → Bool) × (ι → Fin m), (W p ^ 2) ^ 2) ≤ 3 + (∑ i, a i ^ 4) / m := by
    have hpow : (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, (W (z, π) ^ 2) ^ 2) =
        𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, blockSum a z π r ^ 4 :=
      expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => by
        simp only [W]
        ring
    have hcoef : 3 / (m : ℝ) ^ 2 * (m : ℝ) ^ 2 = 3 := by field_simp
    rw [Fintype.expect_prod_type, hpow, expect_blockSum_pow_four, ha, hcoef, sub_mul,
      one_div_mul_eq_div]
    have hnonneg : 0 ≤ 3 / (m : ℝ) ^ 2 * ∑ i, a i ^ 4 :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
    linarith
  rw [h3]
  refine hcs.trans ?_
  rw [h2, Real.sqrt_one, one_mul]
  exact Real.sqrt_le_sqrt h4

/-- **Lemma 4.4(2) (Third-moment bound)**:
`𝔼 [∑ r, blockPairDiff a z π ℓ hℓ r ^ 3] ≤ m √(3 + (∑ a_i^4) / m)`. -/
theorem expect_sum_blockPairDiff_pow_three_le {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 2 * ℓ ≤ m) {a : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = m) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, ∑ r : Fin ℓ, blockPairDiff a z π ℓ hℓ r ^ 3 ≤
      (m : ℝ) * √(3 + (∑ i, a i ^ 4) / m) := by
  have : NeZero m := ⟨by omega⟩
  have hcube (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : |x - y| ^ 3 ≤ x ^ 3 + y ^ 3 := by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (y - x)]
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - y)]
  simp only [expect_sum_comm]
  calc (∑ r : Fin ℓ, 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, blockPairDiff a z π ℓ hℓ r ^ 3)
      ≤ ∑ _r : Fin ℓ, (√(3 + (∑ i, a i ^ 4) / m) + √(3 + (∑ i, a i ^ 4) / m)) :=
        sum_le_sum fun r _ => (expect_le_expect fun _ _ => expect_le_expect fun _ _ =>
          hcube _ _ (abs_nonneg _) (abs_nonneg _)).trans <| by
            simp only [expect_add_distrib]
            exact add_le_add (expect_abs_blockSum_pow_three_le ha _)
              (expect_abs_blockSum_pow_three_le ha _)
    _ = (2 * (ℓ : ℝ)) * √(3 + (∑ i, a i ^ 4) / m) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (m : ℝ) * √(3 + (∑ i, a i ^ 4) / m) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hℓ) (Real.sqrt_nonneg _)

end Cslib.BitString
