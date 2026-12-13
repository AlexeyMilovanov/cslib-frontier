/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.GaussJacobiAndWeil.GaussJacobi

import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Diagonal Projective Hypersurface Point Counts and Weil's Formula

Purely algebraic foundation (built on Mathlib's `MulChar` and `finJacobiSum`, with zero `ℝ` or `ℂ`
in any statement or proof term) for counting rational points on smooth diagonal projective
hypersurfaces `∑_{i : Fin (n + 1)} a i * x i ^ d = 0` in `ℙ ^ n(F)`:

* Computable affine-cone and projective point counts `affDiagConeCount` and `projDiagCount`,
  together with the exact `Fˣ`-scaling homogeneity relation `(q - 1) * #X(F) + 1 = #C(F)`.
* Primitive middle Betti number `weilDiagBetti n d`, admissible exponent tuples
  `WeilDiagAdmTuple n d`, exact cardinality `|WeilDiagAdmTuple n d| = weilDiagBetti n d`, integer
  identity, and monotonicity in `d`.
* Weil's (1949) exact Jacobi-sum projective point-count formula `projDiagCount_eq_jacobiSum`.

## Main definitions

* `Cslib.NumberTheory.GaussJacobiAndWeil.affDiagConeCount`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.projDiagCount`: affine-cone and projective point counts.
* `Cslib.NumberTheory.GaussJacobiAndWeil.weilDiagBetti`: primitive middle Betti number `B(n, d)`.
* `Cslib.NumberTheory.GaussJacobiAndWeil.WeilDiagAdmTuple`: admissible exponent tuples in
  `(ZMod d) ^ (n + 1)`.

## Main results

* `Cslib.NumberTheory.GaussJacobiAndWeil.projDiagCount_mul_pred_card`.
* `Cslib.NumberTheory.GaussJacobiAndWeil.weilDiagBetti_one`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.card_weilDiagAdmTuple`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.weilDiagBetti_mul_eq`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.weilDiagBetti_mono`.
* `Cslib.NumberTheory.GaussJacobiAndWeil.projDiagCount_eq_jacobiSum`.

## References

* A. Weil, *Numbers of solutions of equations in finite fields*, Bull. Amer. Math. Soc. 55 (1949),
  497–508.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics 84, Springer, New York, 1990, Ch. 11.
-/

public section

namespace Cslib.NumberTheory.GaussJacobiAndWeil

open scoped BigOperators

universe u v

/-! ### Affine-cone and projective diagonal point counts -/

/-- Computable affine-cone point count `#{x : Fin (n + 1) → F | ∑ i, a i * x i ^ d = 0}`. -/
@[expose] def affDiagConeCount (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (a : Fin (n + 1) → F) (d : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (n + 1) → F)).filter fun x =>
    ∑ i : Fin (n + 1), a i * x i ^ d = 0).card

/-- Computable projective point count `#X(F)` of the diagonal hypersurface
`∑ i : Fin (n + 1), a i * x i ^ d = 0` in `ℙ ^ n(F)` (`d ≥ 1`). -/
@[expose] def projDiagCount (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (a : Fin (n + 1) → F) (d : ℕ) : ℕ :=
  (affDiagConeCount F a d - 1) / (Fintype.card F - 1)

private theorem exists_first_nonzero_coord {F : Type u} [Zero F] {n : ℕ}
    {x : Fin (n + 1) → F} (hx : x ≠ 0) :
    ∃ idx : Fin (n + 1), x idx ≠ 0 ∧ ∀ j : Fin (n + 1), j < idx → x j = 0 := by
  classical
  let nzIdx : Finset (Fin (n + 1)) := Finset.univ.filter fun i => x i ≠ 0
  have hne : nzIdx.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hx; funext i; by_contra hxi
    have hmem : i ∈ nzIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
    rw [hempty] at hmem; exact Finset.notMem_empty i hmem
  refine ⟨nzIdx.min' hne, (Finset.mem_filter.mp (nzIdx.min'_mem hne)).right, fun j hj => ?_⟩
  by_contra hxj
  exact not_le_of_gt hj (nzIdx.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩))

private theorem proj_norm_scale_inj {F : Type u} [Field F] {n : ℕ}
    {y₁ y₂ : Fin (n + 1) → F} {u₁ u₂ : Fˣ}
    (h₁ : ∃ idx : Fin (n + 1), y₁ idx = 1 ∧ ∀ j : Fin (n + 1), j < idx → y₁ j = 0)
    (h₂ : ∃ idx : Fin (n + 1), y₂ idx = 1 ∧ ∀ j : Fin (n + 1), j < idx → y₂ j = 0)
    (heq : (fun i => u₁.val * y₁ i) = (fun i => u₂.val * y₂ i)) :
    u₁ = u₂ ∧ y₁ = y₂ := by
  rcases h₁ with ⟨idx₁, hy₁_1, hy₁_lt⟩
  rcases h₂ with ⟨idx₂, hy₂_1, hy₂_lt⟩
  have hidx : idx₁ = idx₂ := by
    rcases lt_trichotomy idx₁ idx₂ with hlt | h_eq | hgt
    · have h1 := congrFun heq idx₁
      rw [hy₁_1, mul_one, hy₂_lt idx₁ hlt, mul_zero] at h1
      exact absurd h1 u₁.ne_zero
    · exact h_eq
    · have h2 := congrFun heq idx₂
      rw [hy₂_1, mul_one, hy₁_lt idx₂ hgt, mul_zero] at h2
      exact absurd h2.symm u₂.ne_zero
  subst hidx
  have hu : u₁ = u₂ := Units.ext <| by
    have h1 := congrFun heq idx₁; rwa [hy₁_1, hy₂_1, mul_one, mul_one] at h1
  subst hu
  exact ⟨rfl, funext fun i => mul_left_cancel₀ u₁.ne_zero (congrFun heq i)⟩

/-- Exact homogeneity relation `(q - 1) * projDiagCount F a d + 1 = affDiagConeCount F a d`
(free scaling action of `Fˣ` on nonzero zeros for every `d ≥ 1`). -/
theorem projDiagCount_mul_pred_card (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (a : Fin (n + 1) → F) {d : ℕ} (hd : 1 ≤ d) :
    (Fintype.card F - 1) * projDiagCount F a d + 1 = affDiagConeCount F a d := by
  let S : Finset (Fin (n + 1) → F) :=
    Finset.univ.filter fun x => ∑ i : Fin (n + 1), a i * x i ^ d = 0
  have h0_mem : (0 : Fin (n + 1) → F) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.sum_eq_zero fun i _ => by simp only [Pi.zero_apply, zero_pow (by omega : d ≠ 0),
      mul_zero]⟩
  let isNorm : (Fin (n + 1) → F) → Prop := fun y =>
    ∃ idx : Fin (n + 1), y idx = 1 ∧ ∀ j : Fin (n + 1), j < idx → y j = 0
  let _ : DecidablePred isNorm := Classical.decPred isNorm
  let Snorm : Finset (Fin (n + 1) → F) := (S.erase 0).filter isNorm
  have hscale_sum : ∀ (c : F) (v : Fin (n + 1) → F),
      (∑ i : Fin (n + 1), a i * (c * v i) ^ d) = c ^ d * ∑ i : Fin (n + 1), a i * v i ^ d :=
    fun c v => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
  have hcard_erase : (S.erase 0).card = (Fintype.card F - 1) * Snorm.card := by
    rw [← Fintype.card_units (α := F), ← Finset.card_univ, ← Finset.card_product]
    symm
    refine Finset.card_bij (fun (p : Fˣ × (Fin (n + 1) → F)) _ => fun i => p.fst.val * p.snd i)
      (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun x hx => ?_)
    · rcases Finset.mem_product.mp hp with ⟨_, hy_mem⟩
      rcases Finset.mem_filter.mp hy_mem with ⟨hy_er, idx, hy1, _⟩
      have hsum0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy_er)).right
      refine Finset.mem_erase.mpr ⟨fun hzero => ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · have hi := congrFun hzero idx; rw [Pi.zero_apply, hy1, mul_one] at hi
        exact p.fst.ne_zero hi
      · rw [hscale_sum, hsum0, mul_zero]
    · rcases Finset.mem_product.mp hp₁ with ⟨_, hy₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨_, hy₂⟩
      rcases proj_norm_scale_inj (Finset.mem_filter.mp hy₁).right (Finset.mem_filter.mp hy₂).right
        heq with ⟨hu, hy⟩
      exact Prod.ext hu hy
    · have hx_sum := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).right
      obtain ⟨idx, hx_idx, hx_lt⟩ := exists_first_nonzero_coord (Finset.ne_of_mem_erase hx)
      let u : Fˣ := Units.mk0 (x idx) hx_idx
      let y : Fin (n + 1) → F := fun i => u⁻¹.val * x i
      have hy_idx : y idx = 1 := inv_mul_cancel₀ hx_idx
      have hy_Snorm : y ∈ Snorm := Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨fun h0 => one_ne_zero (hy_idx.symm.trans (congrFun h0 idx)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hscale_sum, hx_sum, mul_zero]⟩⟩,
          ⟨idx, hy_idx, fun j hj => by dsimp only [y]; rw [hx_lt j hj, mul_zero]⟩⟩
      refine ⟨(u, y), Finset.mem_product.mpr ⟨Finset.mem_univ u, hy_Snorm⟩, funext fun i => ?_⟩
      dsimp only [y]; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hcard_S : affDiagConeCount F a d = (Fintype.card F - 1) * Snorm.card + 1 := by
    change S.card = _; rw [← Finset.card_erase_add_one h0_mem, hcard_erase]
  unfold projDiagCount
  rw [hcard_S, Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt Fintype.one_lt_card)]

/-! ### Primitive middle Betti number and admissible tuples -/

/-- Primitive middle Betti number `B(n, d) = ((d - 1) * ((d - 1) ^ n - (-1) ^ n)) / d` of a smooth
degree-`d` hypersurface in `ℙ ^ n` (e.g. `B(n, 1) = 0`, `B(2, 3) = 2`, `B(3, 4) = 21`). -/
@[expose] def weilDiagBetti (n d : ℕ) : ℕ :=
  (((d - 1 : ℤ) * ((d - 1 : ℤ) ^ n - (-1 : ℤ) ^ n)) / (d : ℤ)).toNat

/-- Admissible exponent tuples `e : Fin (n + 1) → ZMod d` with every `e i ≠ 0` and
`∑ i, e i = 0`. -/
abbrev WeilDiagAdmTuple (n d : ℕ) : Type :=
  {e : Fin (n + 1) → ZMod d // (∀ i : Fin (n + 1), e i ≠ 0) ∧ ∑ i : Fin (n + 1), e i = 0}

private theorem card_weilDiagAdmTuple_rec {m d : ℕ} [NeZero d] :
    Fintype.card (WeilDiagAdmTuple m d) + Fintype.card (WeilDiagAdmTuple (m + 1) d) =
      (d - 1) ^ (m + 1) := by
  let Nz := {x : ZMod d // x ≠ 0}
  have hcard_Nz : Fintype.card Nz = d - 1 := by
    rw [Fintype.card_subtype_compl, ZMod.card d, Fintype.card_unique]
  let AllNz := Fin (m + 1) → Nz
  have hcard_All : Fintype.card AllNz = (d - 1) ^ (m + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, hcard_Nz]
  rw [← hcard_All, ← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun s => match s with
        | Sum.inl e => fun i => ⟨e.val i, e.prop.left i⟩
        | Sum.inr e => fun i => ⟨e.val i.castSucc, e.prop.left i.castSucc⟩
      invFun := fun y =>
        if hz : (∑ i : Fin (m + 1), (y i).val) = 0 then
          Sum.inl ⟨fun i => (y i).val, ⟨fun i => (y i).prop, hz⟩⟩
        else
          Sum.inr ⟨Fin.snoc (fun i => (y i).val) (-(∑ i : Fin (m + 1), (y i).val)),
            ⟨fun j => Fin.lastCases (by simp only [Fin.snoc_last]; exact neg_ne_zero.mpr hz)
              (fun i => by simp only [Fin.snoc_castSucc]; exact (y i).prop) j,
             by rw [Fin.sum_univ_castSucc, Fin.snoc_last]; simp only [Fin.snoc_castSucc,
               add_neg_cancel]⟩⟩
      left_inv := fun s => by
        rcases s with e | e
        · dsimp only; rw [dite_eq_left e.prop.right]
        · dsimp only
          have hlast : (∑ i : Fin (m + 1), e.val i.castSucc) + e.val (Fin.last (m + 1)) = 0 := by
            rw [← Fin.sum_univ_castSucc]; exact e.prop.right
          have hz_ne : (∑ i : Fin (m + 1), e.val i.castSucc) ≠ 0 := fun h0 => by
            rw [h0, zero_add] at hlast; exact e.prop.left (Fin.last (m + 1)) hlast
          rw [dite_eq_right hz_ne]
          refine congrArg Sum.inr (Subtype.ext (funext fun j => ?_))
          refine Fin.lastCases ?_ (fun i => by simp only [Fin.snoc_castSucc]) j
          simp only [Fin.snoc_last]; linear_combination -hlast
      right_inv := fun y => by
        dsimp only
        by_cases hz : (∑ i : Fin (m + 1), (y i).val) = 0
        · rw [dite_eq_left hz]
        · rw [dite_eq_right hz]; funext i; exact Subtype.ext (by simp only [Fin.snoc_castSucc]) }

/-- Degree-`1` Betti number vanishes (`weilDiagBetti n 1 = 0`). -/
theorem weilDiagBetti_one (n : ℕ) : weilDiagBetti n 1 = 0 := by
  unfold weilDiagBetti
  simp only [Nat.cast_one, sub_self, zero_mul, EuclideanDomain.zero_div, Int.toNat_zero]

private theorem card_and_mul_weilDiagBetti {n : ℕ} (hn : 1 ≤ n) {d : ℕ} [NeZero d] :
    Fintype.card (WeilDiagAdmTuple n d) = weilDiagBetti n d ∧
      (weilDiagBetti n d : ℤ) * (d : ℤ) =
        (d - 1 : ℤ) * ((d - 1 : ℤ) ^ n - (-1 : ℤ) ^ n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    have hc0 : Fintype.card (WeilDiagAdmTuple 0 d) = 0 := Fintype.card_eq_zero_iff.mpr
      ⟨fun e => e.prop.left 0 (by
        have h : ∑ i : Fin 1, e.val i = 0 := e.prop.right
        rwa [Fin.sum_univ_one] at h)⟩
    have hc1 : Fintype.card (WeilDiagAdmTuple 1 d) = d - 1 := by
      have hrec := card_weilDiagAdmTuple_rec (m := 0) (d := d)
      rwa [hc0, zero_add, pow_one] at hrec
    have hbetti1 : weilDiagBetti 1 d = d - 1 := by
      unfold weilDiagBetti
      have hnum : ((d - 1 : ℤ) * ((d - 1 : ℤ) ^ 1 - (-1 : ℤ) ^ 1)) =
          ((d - 1 : ℕ) : ℤ) * (d : ℤ) := by rw [Nat.cast_sub hd_pos, Nat.cast_one]; ring
      rw [hnum, Int.mul_ediv_cancel _ (by omega : (d : ℤ) ≠ 0), Int.toNat_natCast]
    exact ⟨hc1.trans hbetti1.symm, by rw [hbetti1, Nat.cast_sub hd_pos, Nat.cast_one]; ring⟩
  | succ k ih =>
    have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    obtain ⟨hc_prev, hmul_prev⟩ := ih
    have hrec := card_weilDiagAdmTuple_rec (m := k + 1) (d := d)
    rw [hc_prev] at hrec
    set cNext := Fintype.card (WeilDiagAdmTuple (k + 2) d)
    have hc_int : (cNext : ℤ) * (d : ℤ) =
        (d - 1 : ℤ) * ((d - 1 : ℤ) ^ (k + 2) - (-1 : ℤ) ^ (k + 2)) := by
      have hrec_z : (weilDiagBetti (k + 1) d : ℤ) + (cNext : ℤ) = ((d - 1 : ℤ)) ^ (k + 2) := by
        have hz : ((weilDiagBetti (k + 1) d + cNext : ℕ) : ℤ) =
            (((d - 1) ^ (k + 2) : ℕ) : ℤ) := congrArg Nat.cast hrec
        rwa [Nat.cast_add, Nat.cast_pow, Nat.cast_sub hd_pos, Nat.cast_one] at hz
      linear_combination (d : ℤ) * hrec_z - hmul_prev
    have hb_eq : weilDiagBetti (k + 2) d = cNext := by
      unfold weilDiagBetti
      rw [← hc_int, Int.mul_ediv_cancel _ (by omega : (d : ℤ) ≠ 0), Int.toNat_natCast]
    exact ⟨hb_eq.symm, hb_eq ▸ hc_int⟩

/-- Exact cardinality `Fintype.card (WeilDiagAdmTuple n d) = weilDiagBetti n d` (`1 ≤ n`). -/
theorem card_weilDiagAdmTuple {n d : ℕ} (hn : 1 ≤ n) [NeZero d] :
    Fintype.card (WeilDiagAdmTuple n d) = weilDiagBetti n d :=
  (card_and_mul_weilDiagBetti hn).left

/-- Exact integer identity `weilDiagBetti n d * d = (d - 1) * ((d - 1) ^ n - (-1) ^ n)`. -/
theorem weilDiagBetti_mul_eq {n d : ℕ} (hn : 1 ≤ n) [NeZero d] :
    (weilDiagBetti n d : ℤ) * (d : ℤ) = (d - 1 : ℤ) * ((d - 1 : ℤ) ^ n - (-1 : ℤ) ^ n) :=
  (card_and_mul_weilDiagBetti hn).right

/-- Monotonicity `weilDiagBetti n g ≤ weilDiagBetti n d` for `1 ≤ n` and `1 ≤ g ≤ d`. -/
theorem weilDiagBetti_mono {n g d : ℕ} (hn : 1 ≤ n) (hg : 1 ≤ g) (hgd : g ≤ d) :
    weilDiagBetti n g ≤ weilDiagBetti n d := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k using Nat.strong_induction_on generalizing g d with
  | ind k ih =>
    by_cases hg1 : g = 1
    · subst hg1; rw [weilDiagBetti_one]; exact Nat.zero_le _
    · have hg2 : 2 ≤ g := by omega
      have hd2 : 2 ≤ d := by omega
      have h1x : ∀ x : ℕ, 1 ≤ x → weilDiagBetti 1 x = x - 1 := fun x hx => by
        have : NeZero x := ⟨by omega⟩
        have hm := weilDiagBetti_mul_eq (n := 1) (d := x) (le_refl 1)
        have hz : (weilDiagBetti 1 x : ℤ) * (x : ℤ) = ((x - 1 : ℕ) : ℤ) * (x : ℤ) := by
          rw [hm, Nat.cast_sub hx, Nat.cast_one]; ring
        exact Int.ofNat.inj (mul_right_cancel₀ (by omega : (x : ℤ) ≠ 0) hz)
      have hsum_step : ∀ (r x : ℕ), 1 ≤ r → 1 ≤ x →
          weilDiagBetti r x + weilDiagBetti (r + 1) x = (x - 1) ^ (r + 1) := fun r x hr hx => by
        have : NeZero x := ⟨by omega⟩
        rw [← card_weilDiagAdmTuple hr, ← card_weilDiagAdmTuple (by omega : 1 ≤ r + 1)]
        exact card_weilDiagAdmTuple_rec
      rcases k with _ | _ | k'
      · rw [h1x g hg, h1x d (hg.trans hgd)]; omega
      · have h2x : ∀ x : ℕ, 2 ≤ x → weilDiagBetti 2 x = (x - 1) * (x - 2) := fun x hx2 => by
          have hs := hsum_step 1 x (le_refl 1) (by omega)
          rw [h1x x (by omega)] at hs
          have hsub : (x - 1) + (x - 1) * (x - 2) = (x - 1) ^ 2 := by
            zify [show 1 ≤ x from by omega, hx2]; ring
          exact Nat.add_left_cancel (hs.trans hsub.symm)
        rw [h2x g hg2, h2x d hd2]; exact Nat.mul_le_mul (by omega) (by omega)
      · have hstep2 : ∀ x : ℕ, 2 ≤ x →
            weilDiagBetti (k' + 3) x =
              (x - 1) ^ (k' + 2) * (x - 2) + weilDiagBetti (k' + 1) x := fun x hx2 => by
          have hs1 := hsum_step (k' + 1) x (by omega) (by omega)
          have hs2 := hsum_step (k' + 2) x (by omega) (by omega)
          have hpow_id : (x - 1) ^ (k' + 2) + (x - 1) ^ (k' + 2) * (x - 2) =
              (x - 1) ^ (k' + 3) := by
            calc (x - 1) ^ (k' + 2) + (x - 1) ^ (k' + 2) * (x - 2)
              _ = (x - 1) ^ (k' + 2) * (1 + (x - 2)) := by ring
              _ = (x - 1) ^ (k' + 2) * (x - 1) := by congr 1; omega
              _ = (x - 1) ^ (k' + 3) := (pow_succ _ _).symm
          have hcomb : weilDiagBetti (k' + 2) x + weilDiagBetti (k' + 3) x =
              weilDiagBetti (k' + 2) x +
                ((x - 1) ^ (k' + 2) * (x - 2) + weilDiagBetti (k' + 1) x) := by
            calc weilDiagBetti (k' + 2) x + weilDiagBetti (k' + 3) x
              _ = (x - 1) ^ (k' + 2) + (x - 1) ^ (k' + 2) * (x - 2) := hs2.trans hpow_id.symm
              _ = (weilDiagBetti (k' + 1) x + weilDiagBetti (k' + 2) x) +
                    (x - 1) ^ (k' + 2) * (x - 2) := by rw [hs1]
              _ = weilDiagBetti (k' + 2) x +
                    ((x - 1) ^ (k' + 2) * (x - 2) + weilDiagBetti (k' + 1) x) := by ring
          exact Nat.add_left_cancel hcomb
        rw [hstep2 g hg2, hstep2 d hd2]
        exact Nat.add_le_add
          (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega))
          (ih k' (by omega) hg hgd)

/-! ### Weil's exact Jacobi-sum projective point-count formula -/

private theorem char_eq_one_iff_exists_pow {F : Type u} {L : Type v} [Field F] [Fintype F]
    [Field L] {d g : ℕ} (hg : g = Nat.gcd d (Fintype.card F - 1))
    {χ_g : MulChar F L} (hord : orderOf χ_g = g) (u : Fˣ) :
    χ_g u = 1 ↔ ∃ v : Fˣ, v ^ d = u := by
  set M := Fintype.card F - 1
  have hg_dvd_d : g ∣ d := hg ▸ Nat.gcd_dvd_left d M
  have hg_dvd_M : g ∣ M := hg ▸ Nat.gcd_dvd_right d M
  obtain ⟨g₀, hord_g₀, hgen_g₀⟩ := exists_cyclic_gen_units F
  have hord_χg_g₀ : orderOf (χ_g g₀) = g := Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one (by rw [← MulChar.pow_apply_coe, ← hord, pow_orderOf_eq_one,
      MulChar.one_apply_coe]))
    (hord ▸ orderOf_dvd_of_pow_eq_one ((MulChar.eq_iff hgen_g₀ _ _).mpr
      (by rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, pow_orderOf_eq_one])))
  obtain ⟨k, hgk⟩ := mem_powers_iff_mem_zpowers.mpr (hgen_g₀ u)
  dsimp only at hgk
  rw [← hgk, Units.val_pow_eq_pow_val, map_pow, ← orderOf_dvd_iff_pow_eq_one, hord_χg_g₀]
  constructor
  · rintro ⟨c, rfl⟩
    have hbez : (g : ℤ) = (d : ℤ) * Nat.gcdA d M + (M : ℤ) * Nat.gcdB d M :=
      hg ▸ Nat.gcd_eq_gcd_ab d M
    refine ⟨g₀ ^ ((Nat.gcdA d M) * (c : ℤ)), ?_⟩
    rw [← zpow_natCast _ d, ← zpow_mul]
    have hexp : Nat.gcdA d M * (c : ℤ) * (d : ℤ) =
        ((g * c : ℕ) : ℤ) - (M : ℤ) * (Nat.gcdB d M * (c : ℤ)) := by
      push_cast; linear_combination -(c : ℤ) * hbez
    have hzM : g₀ ^ (M : ℤ) = 1 := by
      rw [zpow_natCast, show M = orderOf g₀ from hord_g₀.symm, pow_orderOf_eq_one]
    rw [hexp, zpow_sub, zpow_mul g₀ (M : ℤ), hzM, one_zpow, inv_one, mul_one, zpow_natCast]
  · rintro ⟨v, hv⟩
    obtain ⟨l, hgl⟩ := mem_powers_iff_mem_zpowers.mpr (hgen_g₀ v)
    dsimp only at hgl
    have hmod : (l * d) ≡ k [MOD M] := by
      rw [show M = orderOf g₀ from hord_g₀.symm]
      exact pow_eq_pow_iff_modEq.mp (by rw [pow_mul, hgl, hv])
    have hdvd_diff : (g : ℤ) ∣ (k : ℤ) - ((l * d : ℕ) : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hg_dvd_M) (Nat.modEq_iff_dvd.mp hmod)
    have hdvd_ld : (g : ℤ) ∣ ((l * d : ℕ) : ℤ) := by
      rw [Nat.cast_mul]; exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hg_dvd_d) (l : ℤ)
    exact Int.natCast_dvd_natCast.mp
      (by simpa only [sub_add_cancel] using dvd_add hdvd_diff hdvd_ld)

private theorem card_units_pow_eq_one (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {d g : ℕ} [NeZero g] (hg : g = Nat.gcd d (Fintype.card F - 1)) :
    ((Finset.univ : Finset Fˣ).filter fun v : Fˣ => v ^ d = 1).card = g := by
  set M := Fintype.card F - 1
  have hM_pos : 1 ≤ M := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hg_pos : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr (NeZero.ne g)
  have hg_dvd_d : g ∣ d := hg ▸ Nat.gcd_dvd_left d M
  have hg_dvd_M : g ∣ M := hg ▸ Nat.gcd_dvd_right d M
  obtain ⟨g₀, hord_g₀, hgen_g₀⟩ := exists_cyclic_gen_units F
  set step := M / g
  have hstep_mul : step * g = M := Nat.div_mul_cancel hg_dvd_M
  have hstep_pos : 0 < step := Nat.div_pos (Nat.le_of_dvd hM_pos hg_dvd_M) hg_pos
  rw [← Fintype.card_fin g, ← Finset.card_univ]; symm
  refine Finset.card_bij (fun (j : Fin g) _ => g₀ ^ (j.val * step))
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    (fun j₁ _ j₂ _ hj => ?_) (fun v hv => ?_)
  · rw [← pow_mul]
    rcases hg_dvd_d with ⟨q_d, hqd⟩
    have hc : j.val * step * d = M * (j.val * q_d) := by rw [hqd, ← hstep_mul]; ring
    rw [hc, pow_mul, show M = orderOf g₀ from hord_g₀.symm, pow_orderOf_eq_one, one_pow]
  · apply Fin.ext
    have h1 : j₁.val * step < orderOf g₀ := by
      rw [hord_g₀]; change j₁.val * step < M
      rw [← hstep_mul, mul_comm step g]; exact Nat.mul_lt_mul_of_pos_right j₁.isLt hstep_pos
    have h2 : j₂.val * step < orderOf g₀ := by
      rw [hord_g₀]; change j₂.val * step < M
      rw [← hstep_mul, mul_comm step g]; exact Nat.mul_lt_mul_of_pos_right j₂.isLt hstep_pos
    exact Nat.eq_of_mul_eq_mul_right hstep_pos (pow_injOn_Iio_orderOf h1 h2 hj)
  · have hvd1 : v ^ d = 1 := (Finset.mem_filter.mp hv).right
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hgen_g₀ v))
    have hl_lt : l < orderOf g₀ := Finset.mem_range.mp hl
    rw [hord_g₀] at hl_lt
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord_g₀] at hvd1
    have hcop : Nat.Coprime step (d / g) := by
      dsimp only [step]; rw [hg, Nat.coprime_comm]; exact Nat.coprime_div_gcd_div_gcd (hg ▸ hg_pos)
    have hdvd_g : step * g ∣ (l * (d / g)) * g := by
      rw [hstep_mul]; convert hvd1 using 1
      rw [mul_assoc, Nat.div_mul_cancel hg_dvd_d]
    rcases hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_right hg_pos).mp hdvd_g) with ⟨j_nat, hj⟩
    have hj_lt : j_nat < g := (Nat.mul_lt_mul_right hstep_pos).mp <| by
      rw [mul_comm j_nat step, ← hj, mul_comm g step, hstep_mul]; exact hl_lt
    exact ⟨⟨j_nat, hj_lt⟩, Finset.mem_univ _, by rw [mul_comm, ← hj]⟩

/-- Character-sum formula for the number of `d`-th roots of `y` in a finite field `F` via any
order-`g` multiplicative character `χ_g` where `g = gcd(d, |F| - 1)`. -/
theorem card_pow_eq_char_sum {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] {d g : ℕ} [NeZero g] (hd : 1 ≤ d) (hg : g = Nat.gcd d (Fintype.card F - 1))
    {χ_g : MulChar F L} (hord : orderOf χ_g = g) (y : F) :
    (((Finset.univ : Finset F).filter fun x : F => x ^ d = y).card : L) =
      ∑ k : ZMod g, if k = 0 ∧ y = 0 then (1 : L) else (χ_g ^ ZMod.val k) y := by
  by_cases hy0 : y = 0
  · subst hy0
    have hlhs1 : ((Finset.univ : Finset F).filter fun x : F => x ^ d = 0) = {0} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        pow_eq_zero_iff (by omega : d ≠ 0)]
    rw [hlhs1, Finset.card_singleton, Nat.cast_one, Fintype.sum_eq_single (0 : ZMod g)]
    · simp only [and_self, ↓reduceIte]
    · intro k hk0; rw [ite_eq_right (fun h => hk0 h.left), MulChar.map_zero]
  · let u : Fˣ := Units.mk0 y hy0
    have hrhs_geom : (∑ k : ZMod g,
        if k = 0 ∧ y = 0 then (1 : L) else (χ_g ^ ZMod.val k) y) =
        ∑ r ∈ Finset.range g, χ_g u ^ r := by
      have h1 : (∑ k : ZMod g,
          if k = 0 ∧ y = 0 then (1 : L) else (χ_g ^ ZMod.val k) y) =
          ∑ k : ZMod g, χ_g u ^ ZMod.val k := Finset.sum_congr rfl fun k _ => by
        rw [ite_eq_right (fun h => hy0 h.right), show y = u.val from rfl, MulChar.pow_apply_coe]
      rw [h1]
      exact Finset.sum_bij (fun k _ => ZMod.val k) (fun k _ => Finset.mem_range.mpr (ZMod.val_lt k))
        (fun _ _ _ _ h => ZMod.val_injective g h)
        (fun r hr => ⟨(r : ZMod g), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩) (fun _ _ => rfl)
    rw [hrhs_geom]
    by_cases hχu : χ_g u = 1
    · obtain ⟨v₀, hv₀⟩ := (char_eq_one_iff_exists_pow hg hord u).mp hχu
      have hcard_g : ((Finset.univ : Finset F).filter fun x : F => x ^ d = y).card = g := by
        rw [← card_units_pow_eq_one F hg]
        refine Finset.card_bij
          (fun x hx => Units.mk0 x (fun hx0 => hy0 <| by
            have hxd := (Finset.mem_filter.mp hx).right
            rw [hx0, zero_pow (by omega : d ≠ 0)] at hxd; exact hxd.symm) * v₀⁻¹)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          (fun _ _ _ _ heq => congrArg Units.val (mul_right_cancel heq)) (fun w hw => ?_)
        · rw [mul_pow, inv_pow, hv₀]; apply Units.ext
          change x ^ d * y⁻¹ = 1; rw [(Finset.mem_filter.mp hx).right, mul_inv_cancel₀ hy0]
        · refine ⟨(w * v₀).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Units.ext ?_⟩
          · rw [Units.val_mul, mul_pow, ← Units.val_pow_eq_pow_val, (Finset.mem_filter.mp hw).right,
              Units.val_one, one_mul, ← Units.val_pow_eq_pow_val, hv₀]; rfl
          · rw [Units.val_mul, Units.mk0_val, Units.val_mul, Units.val_inv_eq_inv_val,
              mul_assoc, mul_inv_cancel₀ v₀.ne_zero, mul_one]
      rw [hcard_g, hχu]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · have hempty : ((Finset.univ : Finset F).filter fun x : F => x ^ d = y) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
          have hxd := (Finset.mem_filter.mp hx).right
          have hx0 : x ≠ 0 := fun h0 => hy0 (hxd.symm.trans (by rw [h0, zero_pow (by omega)]))
          exact hχu ((char_eq_one_iff_exists_pow hg hord u).mpr ⟨Units.mk0 x hx0, Units.ext hxd⟩)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have hpow_g : χ_g u ^ g = 1 := by
        rw [← MulChar.pow_apply_coe, ← hord, pow_orderOf_eq_one, MulChar.one_apply_coe]
      have hmul0 : (χ_g u - 1) * ∑ r ∈ Finset.range g, χ_g u ^ r = 0 := by
        rw [mul_comm, geom_sum_mul, hpow_g, sub_self]
      exact ((mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hχu)).symm

private theorem affDiagConeCount_eq_char_sum (F : Type u) {L : Type v}
    [Field F] [Fintype F] [DecidableEq F] [Field L]
    {n d g : ℕ} [NeZero g] (hd : 1 ≤ d) {a : Fin (n + 1) → F} (ha : ∀ i, a i ≠ 0)
    (hg : g = Nat.gcd d (Fintype.card F - 1)) {χ_g : MulChar F L} (hord : orderOf χ_g = g) :
    let au : Fin (n + 1) → Fˣ := fun i => Units.mk0 (a i) (ha i)
    let termK : ZMod g → F → L := fun k z =>
      if k = 0 ∧ z = 0 then (1 : L) else (χ_g ^ ZMod.val k) z
    (affDiagConeCount F a d : L) =
      ∑ k : Fin (n + 1) → ZMod g, ∑ z : Fin (n + 1) → F,
        if ∑ i : Fin (n + 1), z i = 0 then
          ∏ i : Fin (n + 1), termK (k i) ((au i)⁻¹.val * z i)
        else 0 := by
  intro au termK
  have hfiber : (affDiagConeCount F a d : L) =
      ∑ z : Fin (n + 1) → F,
        if ∑ i : Fin (n + 1), z i = 0 then
          ∏ i : Fin (n + 1),
            (((Finset.univ : Finset F).filter fun x : F => x ^ d = (au i)⁻¹.val * z i).card : L)
        else 0 := by
    unfold affDiagConeCount
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]; simp only [Nat.cast_one]
    let mapZ : (Fin (n + 1) → F) → (Fin (n + 1) → F) := fun x i => a i * x i ^ d
    let zeroHyp := (Finset.univ : Finset (Fin (n + 1) → F)).filter fun z =>
      ∑ i : Fin (n + 1), z i = 0
    rw [← Finset.sum_fiberwise_of_maps_to (t := zeroHyp) (g := mapZ)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).right⟩)]
    have hext : (∑ z ∈ zeroHyp,
        ∑ _x ∈ ((Finset.univ : Finset (Fin (n + 1) → F)).filter
          (fun x => ∑ i : Fin (n + 1), a i * x i ^ d = 0)).filter (fun x => mapZ x = z),
          (1 : L)) =
        ∑ z : Fin (n + 1) → F,
          if ∑ i : Fin (n + 1), z i = 0 then
            (((Finset.univ : Finset (Fin (n + 1) → F)).filter fun x => mapZ x = z).card : L)
          else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz0 : ∑ i : Fin (n + 1), z i = 0 := (Finset.mem_filter.mp hz).right
      have hfilt_eq : (((Finset.univ : Finset (Fin (n + 1) → F)).filter
          (fun x => ∑ i : Fin (n + 1), a i * x i ^ d = 0)).filter (fun x => mapZ x = z)) =
          (Finset.univ.filter fun x => mapZ x = z) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.right, fun h => ⟨by rw [← h] at hz0; exact hz0, h⟩⟩
      rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hext]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with hz0
    · have hpi : ((Finset.univ : Finset (Fin (n + 1) → F)).filter fun x => mapZ x = z) =
          Fintype.piFinset fun i : Fin (n + 1) =>
            (Finset.univ : Finset F).filter fun w : F => w ^ d = (au i)⁻¹.val * z i := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          funext_iff]
        refine forall_congr' fun i => ⟨fun h => ?_, fun h => ?_⟩
        · dsimp only [mapZ] at h
          rw [← h, ← mul_assoc, Units.val_inv_eq_inv_val, show (au i).val = a i from rfl,
            inv_mul_cancel₀ (ha i), one_mul]
        · dsimp only [mapZ]
          rw [h, ← mul_assoc, Units.val_inv_eq_inv_val, show (au i).val = a i from rfl,
            mul_inv_cancel₀ (ha i), one_mul]
      rw [hpi, Fintype.card_piFinset, Nat.cast_prod]
    · rfl
  rw [hfiber]
  simp_rw [card_pow_eq_char_sum hd hg hord]
  trans ∑ z : Fin (n + 1) → F, ∑ k : Fin (n + 1) → ZMod g,
      if ∑ i : Fin (n + 1), z i = 0 then ∏ i : Fin (n + 1), termK (k i) ((au i)⁻¹.val * z i)
      else 0
  · refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : ∑ i : Fin (n + 1), z i = 0
    · rw [ite_eq_left hz]; simp_rw [ite_eq_left hz]
      exact Fintype.prod_sum fun i k => termK k ((au i)⁻¹.val * z i)
    · rw [ite_eq_right hz]; simp_rw [ite_eq_right hz]; exact Finset.sum_const_zero.symm
  · exact Finset.sum_comm

private theorem sum_hyperplane_all_zero_char (F : Type u) (L : Type v) [Field F] [Fintype F]
    [DecidableEq F] [Field L] (n : ℕ) :
    (∑ z : Fin (n + 1) → F, if ∑ i : Fin (n + 1), z i = 0 then (1 : L) else 0) =
      (Fintype.card F : L) ^ n := by
  let eqvH : (Fin n → F) ≃ {z : Fin (n + 1) → F // ∑ i : Fin (n + 1), z i = 0} :=
    { toFun := fun y => ⟨Fin.snoc y (-(∑ i : Fin n, y i)), by
        rw [Fin.sum_univ_castSucc, Fin.snoc_last]
        simp_rw [Fin.snoc_castSucc]; exact add_neg_cancel _⟩
      invFun := fun z => Fin.init z.val
      left_inv := fun _ => by simp only [Fin.init_snoc]
      right_inv := fun z => Subtype.ext (funext fun j => Fin.lastCases (by
        simp only [Fin.snoc_last, Fin.init]
        have hs := z.prop; rw [Fin.sum_univ_castSucc] at hs; linear_combination -hs)
        (fun _ => by simp only [Fin.snoc_castSucc, Fin.init]) j) }
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_hyp : ((Finset.univ : Finset (Fin (n + 1) → F)).filter
      (fun z => ∑ i : Fin (n + 1), z i = 0)).card = Fintype.card F ^ n := by
    rw [← Fintype.card_coe]
    let eqvSub : {z : Fin (n + 1) → F // z ∈ (Finset.univ : Finset (Fin (n + 1) → F)).filter
        (fun z => ∑ i : Fin (n + 1), z i = 0)} ≃
        {z : Fin (n + 1) → F // ∑ i : Fin (n + 1), z i = 0} :=
      Equiv.subtypeEquivRight fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fintype.card_congr (eqvSub.trans eqvH.symm), Fintype.card_fun, Fintype.card_fin]
  rw [hcard_hyp, Nat.cast_pow]

private theorem termK_zero_eq_one {F : Type u} {L : Type v} [Field F] [DecidableEq F] [Field L]
    {g : ℕ} (χ_g : MulChar F L) (z : F) :
    (if (0 : ZMod g) = 0 ∧ z = 0 then (1 : L) else (χ_g ^ ZMod.val (0 : ZMod g)) z) = 1 := by
  by_cases hz : z = 0
  · subst hz; simp only [and_self, ↓reduceIte]
  · rw [ite_eq_right (fun h => hz h.right), ZMod.val_zero, pow_zero χ_g]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hz)

private theorem sum_hyperplane_mixed_char_eq_zero {F : Type u} {L : Type v}
    [Field F] [Fintype F] [DecidableEq F] [Field L]
    {n g : ℕ} [NeZero g] (au : Fin (n + 1) → Fˣ) {χ_g : MulChar F L} (hord : orderOf χ_g = g)
    {k : Fin (n + 1) → ZMod g} {i₀ i₁ : Fin (n + 1)} (hi₀ : k i₀ = 0) (hi₁ : k i₁ ≠ 0) :
    let termK : ZMod g → F → L := fun r z =>
      if r = 0 ∧ z = 0 then (1 : L) else (χ_g ^ ZMod.val r) z
    (∑ z : Fin (n + 1) → F,
      if ∑ i : Fin (n + 1), z i = 0 then
        ∏ i : Fin (n + 1), termK (k i) ((au i)⁻¹.val * z i)
      else 0) = 0 := by
  intro termK
  have htermK_zero : ∀ z : F, termK 0 z = 1 := termK_zero_eq_one χ_g
  have hi₁_ne : i₁ ≠ i₀ := fun heq => hi₁ (heq ▸ hi₀)
  let Compl := {j : Fin (n + 1) // j ≠ i₀}
  let liftZ : (Compl → F) → (Fin (n + 1) → F) := fun w j =>
    if hj : j = i₀ then -(∑ c : Compl, w c) else w ⟨j, hj⟩
  have hlift_sum : ∀ w : Compl → F, ∑ j : Fin (n + 1), liftZ w j = 0 := fun w => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      show liftZ w i₀ = -(∑ c : Compl, w c) from dite_eq_left rfl,
      show (∑ j ∈ Finset.univ.erase i₀, liftZ w j) = ∑ c : Compl, w c from
        Finset.sum_bij (fun j hj => ⟨j, Finset.ne_of_mem_erase hj⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun c _ => ⟨c.val, Finset.mem_erase.mpr ⟨c.prop, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => dite_eq_right (Finset.ne_of_mem_erase hj)),
      neg_add_cancel]
  have hsum_compl : (∑ z : Fin (n + 1) → F,
      if ∑ i : Fin (n + 1), z i = 0 then
        ∏ i : Fin (n + 1), termK (k i) ((au i)⁻¹.val * z i)
      else 0) = ∑ w : Compl → F, ∏ c : Compl, termK (k c.val) ((au c.val)⁻¹.val * w c) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun z _ => fun c : Compl => z c.val) (fun _ _ => Finset.mem_univ _)
      (fun z₁ hz₁ z₂ hz₂ hw => funext fun j => ?_)
      (fun w _ => ⟨liftZ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift_sum w⟩,
        funext fun c => dite_eq_right c.prop⟩)
      (fun z _ => ?_)
    · by_cases hj : j = i₀
      · rw [hj]
        have hs1 : z₁ i₀ + ∑ x ∈ Finset.univ.erase i₀, z₁ x = 0 := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; exact (Finset.mem_filter.mp hz₁).right
        have hs2 : z₂ i₀ + ∑ x ∈ Finset.univ.erase i₀, z₂ x = 0 := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; exact (Finset.mem_filter.mp hz₂).right
        have her_eq : (∑ x ∈ Finset.univ.erase i₀, z₁ x) = ∑ x ∈ Finset.univ.erase i₀, z₂ x :=
          Finset.sum_congr rfl fun x hx => congrFun hw ⟨x, Finset.ne_of_mem_erase hx⟩
        linear_combination hs1 - hs2 - her_eq
      · exact congrFun hw ⟨j, hj⟩
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hi₀, htermK_zero, one_mul]
      exact Finset.prod_bij (fun j hj => ⟨j, Finset.ne_of_mem_erase hj⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun c _ => ⟨c.val, Finset.mem_erase.mpr ⟨c.prop, Finset.mem_univ _⟩, rfl⟩) (fun _ _ => rfl)
  rw [hsum_compl,
    ← Fintype.prod_sum (f := fun (c : Compl) (y : F) => termK (k c.val) ((au c.val)⁻¹.val * y))]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨i₁, hi₁_ne⟩ : Compl)) ?_
  simp_rw [show ∀ z : F, termK (k i₁) z = (χ_g ^ ZMod.val (k i₁)) z from
    fun _ => ite_eq_right (fun h => hi₁ h.left)]
  let mulEqv : F ≃ F :=
    { toFun := fun x => (au i₁).val * x, invFun := fun y => (au i₁)⁻¹.val * y
      left_inv := fun x => by dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mul]
      right_inv := fun y => by dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_mul] }
  rw [← Equiv.sum_comp mulEqv]
  simp_rw [show ∀ x : F, (au i₁)⁻¹.val * mulEqv x = x from fun x => mulEqv.left_inv x]
  refine MulChar.sum_eq_zero_of_ne_one fun h1 => ?_
  have hdvd : orderOf χ_g ∣ ZMod.val (k i₁) := orderOf_dvd_of_pow_eq_one h1
  rw [hord] at hdvd
  exact hi₁ ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)))

/-- **Weil's Exact Jacobi-Sum Projective Point-Count Formula (1949):** valid over every finite
field `F` and every `d ≥ 1` in terms of an exact order-`g` character `χ_g` for
`g = Nat.gcd d (Fintype.card F - 1)`. -/
theorem projDiagCount_eq_jacobiSum (F : Type u) {L : Type v}
    [Field F] [Fintype F] [DecidableEq F] [Field L] [CharZero L]
    {n d : ℕ} (hd : 1 ≤ d) {a : Fin (n + 1) → F} (ha : ∀ i, a i ≠ 0)
    {g : ℕ} [NeZero g] (hg : g = Nat.gcd d (Fintype.card F - 1))
    {χ_g : MulChar F L} (hord : orderOf χ_g = g) :
    (projDiagCount F a d : L) =
      (∑ j ∈ Finset.range n, (Fintype.card F : L) ^ j) -
        ∑ e : WeilDiagAdmTuple n g,
          (∏ i : Fin (n + 1), ((χ_g ^ ZMod.val (e.val i)) (a i))⁻¹) *
            finJacobiSum (fun i => χ_g ^ ZMod.val (e.val i)) := by
  let au : Fin (n + 1) → Fˣ := fun i => Units.mk0 (a i) (ha i)
  let termK : ZMod g → F → L := fun k z =>
    if k = 0 ∧ z = 0 then (1 : L) else (χ_g ^ ZMod.val k) z
  have htermK_zero : ∀ z : F, termK 0 z = 1 := termK_zero_eq_one χ_g
  have hchar_nt : ∀ {k : ZMod g}, k ≠ 0 → χ_g ^ ZMod.val k ≠ 1 := fun {k} hk h1 => by
    have hdvd : orderOf χ_g ∣ ZMod.val k := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    exact hk ((ZMod.val_eq_zero k).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt k)))
  have hprod_pow_eq : ∀ k : Fin (n + 1) → ZMod g,
      (∏ i : Fin (n + 1), χ_g ^ ZMod.val (k i)) = 1 ↔ ∑ i : Fin (n + 1), k i = 0 := fun k => by
    rw [Finset.prod_pow_eq_pow_sum, ← orderOf_dvd_iff_pow_eq_one, hord,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    simp only [ZMod.natCast_zmod_val]
  have hcone_sum := affDiagConeCount_eq_char_sum F hd ha hg hord
  dsimp only at hcone_sum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1) → ZMod g))] at hcone_sum
  have hall_zero_val : (∑ z : Fin (n + 1) → F,
      if ∑ i : Fin (n + 1), z i = 0 then
        ∏ i : Fin (n + 1), termK ((0 : Fin (n + 1) → ZMod g) i) ((au i)⁻¹.val * z i)
      else 0) = (Fintype.card F : L) ^ n := by
    simp only [Pi.zero_apply, htermK_zero, Finset.prod_const_one]
    exact sum_hyperplane_all_zero_char F L n
  have hother_k : ∀ k : Fin (n + 1) → ZMod g, k ≠ 0 →
      (∑ z : Fin (n + 1) → F,
        if ∑ i : Fin (n + 1), z i = 0 then
          ∏ i : Fin (n + 1), termK (k i) ((au i)⁻¹.val * z i) else 0) =
      if (∀ i : Fin (n + 1), k i ≠ 0) ∧ ∑ i : Fin (n + 1), k i = 0 then
        -((Fintype.card F : L) - 1) *
          ((∏ i : Fin (n + 1), ((χ_g ^ ZMod.val (k i)) (a i))⁻¹) *
            finJacobiSum (fun i => χ_g ^ ZMod.val (k i))) else 0 := fun k hk_ne0 => by
    by_cases hall_nz : ∀ i : Fin (n + 1), k i ≠ 0
    · have hrew_jac : (∑ z : Fin (n + 1) → F,
          if ∑ i : Fin (n + 1), z i = 0 then
            ∏ i : Fin (n + 1), termK (k i) ((au i)⁻¹.val * z i) else 0) =
          (∏ i : Fin (n + 1), ((χ_g ^ ZMod.val (k i)) (a i))⁻¹) *
            finJacobiSumZero (fun i => χ_g ^ ZMod.val (k i)) := by
        unfold finJacobiSumZero finJacobiSumAt; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : ∑ i : Fin (n + 1), z i = 0
        · rw [ite_eq_left hz, ite_eq_left hz, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [show termK (k i) _ = (χ_g ^ ZMod.val (k i)) _ from
              ite_eq_right (fun h => hall_nz i h.left),
            map_mul, Units.val_inv_eq_inv_val, show (au i).val = a i from rfl,
            ← MulChar.inv_apply', MulChar.inv_apply_eq_inv']
        · rw [ite_eq_right hz, ite_eq_right hz, mul_zero]
      rw [hrew_jac]
      have hnt_vec : ∀ i : Fin (n + 1), χ_g ^ ZMod.val (k i) ≠ 1 := fun i => hchar_nt (hall_nz i)
      by_cases hsum0 : ∑ i : Fin (n + 1), k i = 0
      · rw [ite_eq_left ⟨hall_nz, hsum0⟩,
          finJacobiSumZero_eq_neg_pred_mul_finJacobiSum hnt_vec ((hprod_pow_eq k).mpr hsum0)]; ring
      · rw [ite_eq_right (fun h => hsum0 h.right),
          finJacobiSumZero_eq_zero_of_prod_ne_one (Nat.le_add_left 1 n) hnt_vec
            (mt (hprod_pow_eq k).mp hsum0), mul_zero]
    · rw [ite_eq_right (fun h => hall_nz h.left)]
      push Not at hall_nz; rcases hall_nz with ⟨i₀, hi₀⟩
      have hex_i₁ : ∃ i₁ : Fin (n + 1), k i₁ ≠ 0 := by
        by_contra! hall0; exact hk_ne0 (funext hall0)
      rcases hex_i₁ with ⟨i₁, hi₁⟩
      exact sum_hyperplane_mixed_char_eq_zero au hord hi₀ hi₁
  have herase_eq : (∑ k ∈ Finset.univ.erase (0 : Fin (n + 1) → ZMod g),
      ∑ z : Fin (n + 1) → F,
        if ∑ i : Fin (n + 1), z i = 0 then
          ∏ i : Fin (n + 1), termK (k i) ((au i)⁻¹.val * z i) else 0) =
      -((Fintype.card F : L) - 1) * ∑ e : WeilDiagAdmTuple n g,
        (∏ i : Fin (n + 1), ((χ_g ^ ZMod.val (e.val i)) (a i))⁻¹) *
          finJacobiSum (fun i => χ_g ^ ZMod.val (e.val i)) := by
    rw [Finset.sum_congr rfl fun k hk => hother_k k (Finset.ne_of_mem_erase hk),
      ← Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_filter.mp hk).right⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun e _ => ⟨e.val, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 =>
        e.prop.left 0 (congrFun h0 0), Finset.mem_univ _⟩, e.prop⟩, rfl⟩) (fun _ _ => rfl)
  rw [hall_zero_val, herase_eq] at hcone_sum
  have hhomog : ((Fintype.card F : L) - 1) * (projDiagCount F a d : L) + 1 =
      (affDiagConeCount F a d : L) := by
    have hnat := congrArg (Nat.cast : ℕ → L) (projDiagCount_mul_pred_card F a hd)
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub Fintype.card_pos,
      Nat.cast_one] at hnat
  have hqm1_ne0 : ((Fintype.card F : L) - 1) ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_sub Fintype.card_pos]
    exact Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  apply mul_left_cancel₀ hqm1_ne0
  linear_combination hhomog + hcone_sum - mul_geom_sum (Fintype.card F : L) n

end Cslib.NumberTheory.GaussJacobiAndWeil

end
