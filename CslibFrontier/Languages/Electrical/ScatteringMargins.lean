/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.HermitianLDL
public import CslibFrontier.Languages.Electrical.PolarEnclosure
import CslibFrontier.Tactic.LinarithCast

/-!
# Scattering checks with margins on enclosed data

When the entries of a scattering matrix `S` are known only through disks (`MA` and `DB`
Touchstone data, `Cslib.Electrical.maDisk` and `Cslib.Electrical.dbDisk`), a check on `S` is
decided on the centers `C` with a margin. If every entry has `‖S i j - C i j‖ ≤ r i j`, then for
every vector `v`,

`‖S v - C v‖ ≤ δ ‖v‖`, where `δ = Σ_{i,j} r i j` (`Cslib.Electrical.RatDisk.spread`).

So a gain bound `‖S v‖ ≤ g ‖v‖` (passivity for `g = 1`) holds when `δ ≤ g` and
`‖C v‖² ≤ (g - δ)² ‖v‖²` for all `v` (without `δ ≤ g` the squared condition says nothing: for one
port, `C = 0`, `δ = 2`, `g = 1` and `S = 2` satisfy it while `‖S v‖ = 2 ‖v‖`), and fails when
`0 ≤ g` and some exact rational `v` has `‖C v‖² > (g + δ)² ‖v‖²`. Otherwise the verdict is
`undecided` at this precision. The lower bound `g ‖v‖ ≤ ‖S v‖` (with the upper one,
losslessness within a tolerance) is symmetric. Reciprocity within `ε` is decided pair by pair on
`‖C i j - C j i‖` with the margin `r i j + r j i`.

## Exact checks on the centers

The center checks "`‖C v‖² ≤ c ‖v‖²` for all `v`" and "`c ‖v‖² ≤ ‖C v‖²` for all `v`" are taken
from a `Cslib.Electrical.GainOracle`: a pair of Boolean comparisons with soundness proofs, and
untrusted candidate witnesses. Every candidate is re-checked exactly here, so an oracle's
candidates need no proof. The interface proves soundness only: a `pass` and a `fail v` are
correct, but nothing here proves that an oracle decides every case. Two oracles are provided:

* `Cslib.Electrical.GainOracle.onePort`, for `1 × 1`;
* `Cslib.Electrical.GainOracle.twoPort`, for `2 × 2`, by the closed form: with
  `H = c 1 - Cᴴ C`, it accepts when `H₁₁ ≥ 0`, `H₂₂ ≥ 0` and `det H ≥ 0` (which is equivalent to
  `H ⪰ 0`, a fact used here only for the soundness direction). Its candidate is a basis vector,
  `(-H₁₂, H₁₁)`, or, when `H₁₁ = 0`, a multiple of `(-H₁₂, ·)`.

Any other sound semidefiniteness check over `ℚ(i)`, for example the `LDLᴴ` elimination
`Cslib.LinearAlgebra.hermVerdict`, gives an oracle for larger matrices. The verdicts are
`Cslib.LinearAlgebra.PointVerdict`s, and candidate vectors are read with
`Cslib.LinearAlgebra.gaussVec`.

## Main definitions

* `Cslib.Electrical.RatDisk.spread`, `Cslib.Electrical.GainOracle`.
* `Cslib.Electrical.gainLeMargin`, `Cslib.Electrical.gainGeMargin`.
* `Cslib.Electrical.reciprocityPair`, `Cslib.Electrical.PairReport`,
  `Cslib.Electrical.reciprocityReport`.

## Main results

* `Cslib.Electrical.norm_mulVec_le_of_gainLeMargin` and
  `Cslib.Electrical.lt_norm_mulVec_of_gainLeMargin`: a `pass` gives `‖S v‖ ≤ g ‖v‖` for all
  `v`; a `fail v` gives `g ‖v‖ < ‖S v‖` for the returned `v`.
* `Cslib.Electrical.le_norm_mulVec_of_gainGeMargin` and
  `Cslib.Electrical.norm_mulVec_lt_of_gainGeMargin`: the same for the lower bound.
* `Cslib.Electrical.norm_sub_le_of_reciprocityReport_eq_nil` and
  `Cslib.Electrical.lt_norm_sub_of_reciprocityPair`.
-/

public section

open Matrix Complex
open Cslib.LinearAlgebra (toComplex toComplex_star normSq_toComplex gaussVec PointVerdict)

namespace Cslib.Electrical

local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

/-! ### Perturbation over `ℂ` -/

section Complex

variable {n : Type*} [Fintype n]

private theorem norm_toLp_le_sum (x : n → ℂ) : ‖WithLp.toLp 2 x‖ ≤ ∑ i, ‖x i‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => norm_nonneg _, ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg (x i)

/-- `‖(S - C) v‖ ≤ (Σ r) ‖v‖` when `‖S i j - C i j‖ ≤ r i j`. -/
private theorem norm_sub_mulVec_le {S C : Matrix n n ℂ} {r : n → n → ℝ}
    (h : ∀ i j, ‖S i j - C i j‖ ≤ r i j) (v : n → ℂ) :
    ‖WithLp.toLp 2 ((S - C) *ᵥ v)‖ ≤ (∑ i, ∑ j, r i j) * ‖WithLp.toLp 2 v‖ := by
  refine (norm_toLp_le_sum _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (h i j) (PiLp.norm_apply_le (WithLp.toLp 2 v) j) (norm_nonneg _)
    ((norm_nonneg _).trans (h i j))

/-- The two triangle inequalities between `S v` and `C v`. -/
private theorem norm_mulVec_near {S C : Matrix n n ℂ} {r : n → n → ℝ}
    (h : ∀ i j, ‖S i j - C i j‖ ≤ r i j) (v : n → ℂ) :
    ‖WithLp.toLp 2 (S *ᵥ v)‖ ≤ ‖WithLp.toLp 2 (C *ᵥ v)‖ + (∑ i, ∑ j, r i j) * ‖WithLp.toLp 2 v‖ ∧
      ‖WithLp.toLp 2 (C *ᵥ v)‖ ≤
        ‖WithLp.toLp 2 (S *ᵥ v)‖ + (∑ i, ∑ j, r i j) * ‖WithLp.toLp 2 v‖ := by
  have hd := norm_sub_mulVec_le h v
  have e : WithLp.toLp 2 ((S - C) *ᵥ v) = WithLp.toLp 2 (S *ᵥ v) - WithLp.toLp 2 (C *ᵥ v) := by
    rw [sub_mulVec, WithLp.toLp_sub]
  rw [e] at hd
  have h1 := norm_sub_norm_le (WithLp.toLp 2 (S *ᵥ v)) (WithLp.toLp 2 (C *ᵥ v))
  have h2 := norm_sub_norm_le (WithLp.toLp 2 (C *ᵥ v)) (WithLp.toLp 2 (S *ᵥ v))
  rw [norm_sub_rev] at h2
  constructor <;> linarith

end Complex

/-! ### Gaussian-rational vectors -/

variable {n : ℕ}

/-- The squared norm `Σ |x i|²` of a Gaussian-rational vector. -/
@[expose] def gaussNormSq (x : Fin n → ℚi) : ℚ := ∑ i, QuadraticAlgebra.norm (x i)

private theorem cast_gaussNormSq (x : Fin n → ℚi) :
    ((gaussNormSq x : ℚ) : ℝ) = ‖WithLp.toLp 2 (⇑toComplex ∘ x)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, gaussNormSq]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← normSq_toComplex, ← Complex.sq_norm]
  rfl

private theorem map_mulVec_toComplex (C : Matrix (Fin n) (Fin n) ℚi) (x : Fin n → ℚi) :
    ⇑toComplex ∘ (C *ᵥ x) = C.map toComplex *ᵥ (⇑toComplex ∘ x) := by
  ext i
  exact RingHom.map_mulVec (toComplex : ℚi →+* ℂ) C x i

/-! ### Oracles for the centers -/

/-- An exact check of gain bounds on Gaussian-rational matrices: `le c C` certifies
`‖C v‖² ≤ c ‖v‖²` and `ge c C` certifies `c ‖v‖² ≤ ‖C v‖²`, for all complex `v`. The witness
functions propose vectors against those bounds; they are untrusted and re-checked. -/
structure GainOracle (n : ℕ) where
  /-- Certifies `‖C v‖² ≤ c ‖v‖²` for all `v`. -/
  le : ℚ → Matrix (Fin n) (Fin n) ℚi → Bool
  le_sound : ∀ c C, le c C = true → ∀ v : Fin n → ℂ,
    ‖WithLp.toLp 2 (C.map toComplex *ᵥ v)‖ ^ 2 ≤ c * ‖WithLp.toLp 2 v‖ ^ 2
  /-- Certifies `c ‖v‖² ≤ ‖C v‖²` for all `v`. -/
  ge : ℚ → Matrix (Fin n) (Fin n) ℚi → Bool
  ge_sound : ∀ c C, ge c C = true → ∀ v : Fin n → ℂ,
    c * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 (C.map toComplex *ᵥ v)‖ ^ 2
  /-- A proposed `v` with `c ‖v‖² < ‖C v‖²` (untrusted). -/
  witnessLe : ℚ → Matrix (Fin n) (Fin n) ℚi → List ℚi
  /-- A proposed `v` with `‖C v‖² < c ‖v‖²` (untrusted). -/
  witnessGe : ℚ → Matrix (Fin n) (Fin n) ℚi → List ℚi

/-- The `1 × 1` oracle: `‖C v‖² = |C₁₁|² ‖v‖²`. -/
@[expose] def GainOracle.onePort : GainOracle 1 where
  le c C := decide (QuadraticAlgebra.norm (C 0 0) ≤ c)
  le_sound c C h v := by
    have h' : ((QuadraticAlgebra.norm (C 0 0) : ℚ) : ℝ) ≤ c := by
      exact_mod_cast of_decide_eq_true h
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, mulVec, dotProduct, map_apply, norm_mul, mul_pow]
    rw [Complex.sq_norm (toComplex (C 0 0)), normSq_toComplex]
    exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)
  ge c C := decide (c ≤ QuadraticAlgebra.norm (C 0 0))
  ge_sound c C h v := by
    have h' : (c : ℝ) ≤ ((QuadraticAlgebra.norm (C 0 0) : ℚ) : ℝ) := by
      exact_mod_cast of_decide_eq_true h
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, mulVec, dotProduct, map_apply, norm_mul, mul_pow]
    rw [Complex.sq_norm (toComplex (C 0 0)), normSq_toComplex]
    exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)
  witnessLe _ _ := [1]
  witnessGe _ _ := [1]

/-- `α |x|² + β |y|² + 2 Re (x̄ w y) ≥ 0` when `α, β ≥ 0` and `|w|² ≤ α β`. -/
private theorem quad_nonneg {α β : ℝ} (x y w : ℂ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hw : ‖w‖ ^ 2 ≤ α * β) :
    0 ≤ α * ‖x‖ ^ 2 + β * ‖y‖ ^ 2 + 2 * (starRingEnd ℂ x * w * y).re := by
  have hre : -(‖x‖ * ‖w‖ * ‖y‖) ≤ (starRingEnd ℂ x * w * y).re := by
    have := Complex.abs_re_le_norm (starRingEnd ℂ x * w * y)
    rw [norm_mul, norm_mul, Complex.norm_conj] at this
    linarith [neg_abs_le (starRingEnd ℂ x * w * y).re]
  set P := ‖x‖
  set Q := ‖y‖
  set W := ‖w‖
  have hP : 0 ≤ P := norm_nonneg _
  have hQ : 0 ≤ Q := norm_nonneg _
  have hW : 0 ≤ W := norm_nonneg _
  have key : 2 * (P * W * Q) ≤ α * P ^ 2 + β * Q ^ 2 := by
    have h1 : (2 * (P * W * Q)) ^ 2 ≤ (α * P ^ 2 + β * Q ^ 2) ^ 2 := by
      have : W ^ 2 * (P ^ 2 * Q ^ 2) ≤ α * β * (P ^ 2 * Q ^ 2) :=
        mul_le_mul_of_nonneg_right hw (by positivity)
      nlinarith [sq_nonneg (α * P ^ 2 - β * Q ^ 2)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  linarith

/-- The squared norm of `C v` for a `2 × 2` matrix:
`a |x|² + b |y|² + 2 Re (x̄ w y)` with `a`, `b` the squared column norms and `w = c₁ᴴ c₂`. -/
private theorem sq_norm_mulVec_two (C : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    ‖WithLp.toLp 2 (C *ᵥ v)‖ ^ 2 =
      (‖C 0 0‖ ^ 2 + ‖C 1 0‖ ^ 2) * ‖v 0‖ ^ 2 + (‖C 0 1‖ ^ 2 + ‖C 1 1‖ ^ 2) * ‖v 1‖ ^ 2 +
        2 * (starRingEnd ℂ (v 0) * (starRingEnd ℂ (C 0 0) * C 0 1 +
          starRingEnd ℂ (C 1 0) * C 1 1) * v 1).re := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, mulVec, dotProduct, Complex.sq_norm, normSq_apply, add_re,
    add_im, mul_re, mul_im, conj_re, conj_im]
  ring

private theorem sq_norm_two (v : Fin 2 → ℂ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- The Gram matrix `Cᴴ C` of a `2 × 2` matrix: its diagonal entries (the squared column norms)
and its off-diagonal entry `c₁ᴴ c₂`. -/
structure ColumnGram where
  /-- `‖c₁‖²`. -/
  first : ℚ
  /-- `‖c₂‖²`. -/
  second : ℚ
  /-- `c₁ᴴ c₂`. -/
  cross : ℚi

/-- The `ColumnGram` of a `2 × 2` Gaussian-rational matrix. -/
@[expose] def columnGram (C : Matrix (Fin 2) (Fin 2) ℚi) : ColumnGram :=
  ⟨QuadraticAlgebra.norm (C 0 0) + QuadraticAlgebra.norm (C 1 0),
    QuadraticAlgebra.norm (C 0 1) + QuadraticAlgebra.norm (C 1 1),
    star (C 0 0) * C 0 1 + star (C 1 0) * C 1 1⟩

private theorem cast_columnGram (C : Matrix (Fin 2) (Fin 2) ℚi) :
    (((columnGram C).first : ℚ) : ℝ) = ‖toComplex (C 0 0)‖ ^ 2 + ‖toComplex (C 1 0)‖ ^ 2 ∧
      (((columnGram C).second : ℚ) : ℝ) = ‖toComplex (C 0 1)‖ ^ 2 + ‖toComplex (C 1 1)‖ ^ 2 ∧
      toComplex (columnGram C).cross = starRingEnd ℂ (toComplex (C 0 0)) * toComplex (C 0 1) +
        starRingEnd ℂ (toComplex (C 1 0)) * toComplex (C 1 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [columnGram]
    push_cast
    rw [Complex.sq_norm, Complex.sq_norm, normSq_toComplex, normSq_toComplex]
  · simp only [columnGram]
    push_cast
    rw [Complex.sq_norm, Complex.sq_norm, normSq_toComplex, normSq_toComplex]
  · simp only [columnGram, map_add, map_mul, toComplex_star]
    rfl

/-- A vector `v` with `vᴴ H v < 0` for the Hermitian `H = [[h₁₁, h₁₂], [h̄₁₂, h₂₂]]`, when one
exists in the closed form: a basis vector, `(-h₁₂, h₁₁)`, or (for `h₁₁ = 0`) a multiple of
`(-h₁₂, ·)`. Untrusted. -/
@[expose] def witness2 (h11 h22 : ℚ) (h12 : ℚi) : List ℚi :=
  if h11 < 0 then [1, 0]
  else if h22 < 0 then [0, 1]
  else if 0 < h11 then [-h12, ⟨h11, 0⟩]
  else [((h22 + 1) / (2 * QuadraticAlgebra.norm h12)) • -h12, 1]

private theorem twoPort_le_sound (c : ℚ) (C : Matrix (Fin 2) (Fin 2) ℚi)
    (h : decide (0 ≤ c - (columnGram C).first ∧ 0 ≤ c - (columnGram C).second ∧
      QuadraticAlgebra.norm (columnGram C).cross ≤
        (c - (columnGram C).first) * (c - (columnGram C).second)) = true)
    (v : Fin 2 → ℂ) :
    ‖WithLp.toLp 2 (C.map toComplex *ᵥ v)‖ ^ 2 ≤ c * ‖WithLp.toLp 2 v‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
  obtain ⟨e1, e2, e3⟩ := cast_columnGram C
  have h1' : (0 : ℝ) ≤ c - ((columnGram C).first : ℝ) := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ c - ((columnGram C).second : ℝ) := by exact_mod_cast h2
  have h3' : ‖-toComplex (columnGram C).cross‖ ^ 2 ≤
      (c - ((columnGram C).first : ℝ)) * (c - ((columnGram C).second : ℝ)) := by
    rw [norm_neg, Complex.sq_norm, normSq_toComplex]
    exact_mod_cast h3
  have q := quad_nonneg (v 0) (v 1) _ h1' h2' h3'
  rw [sq_norm_mulVec_two, sq_norm_two]
  simp only [map_apply]
  rw [e1, e2, e3] at q
  have : (starRingEnd ℂ (v 0) * -(starRingEnd ℂ (toComplex (C 0 0)) * toComplex (C 0 1) +
      starRingEnd ℂ (toComplex (C 1 0)) * toComplex (C 1 1)) * v 1).re =
      -(starRingEnd ℂ (v 0) * (starRingEnd ℂ (toComplex (C 0 0)) * toComplex (C 0 1) +
      starRingEnd ℂ (toComplex (C 1 0)) * toComplex (C 1 1)) * v 1).re := by
    rw [← neg_re]
    ring_nf
  rw [this] at q
  nlinarith

private theorem twoPort_ge_sound (c : ℚ) (C : Matrix (Fin 2) (Fin 2) ℚi)
    (h : decide (0 ≤ (columnGram C).first - c ∧ 0 ≤ (columnGram C).second - c ∧
      QuadraticAlgebra.norm (columnGram C).cross ≤
        ((columnGram C).first - c) * ((columnGram C).second - c)) = true)
    (v : Fin 2 → ℂ) :
    c * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 (C.map toComplex *ᵥ v)‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
  obtain ⟨e1, e2, e3⟩ := cast_columnGram C
  have h1' : (0 : ℝ) ≤ ((columnGram C).first : ℝ) - c := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ ((columnGram C).second : ℝ) - c := by exact_mod_cast h2
  have h3' : ‖toComplex (columnGram C).cross‖ ^ 2 ≤
      (((columnGram C).first : ℝ) - c) * (((columnGram C).second : ℝ) - c) := by
    rw [Complex.sq_norm, normSq_toComplex]
    exact_mod_cast h3
  have q := quad_nonneg (v 0) (v 1) _ h1' h2' h3'
  rw [sq_norm_mulVec_two, sq_norm_two]
  simp only [map_apply]
  rw [e1, e2, e3] at q
  nlinarith

/-- The `2 × 2` oracle, by the closed form for `c 1 - Cᴴ C ⪰ 0` and `Cᴴ C - c 1 ⪰ 0`. -/
@[expose] def GainOracle.twoPort : GainOracle 2 where
  le c C := decide (0 ≤ c - (columnGram C).first ∧ 0 ≤ c - (columnGram C).second ∧
    QuadraticAlgebra.norm (columnGram C).cross ≤
      (c - (columnGram C).first) * (c - (columnGram C).second))
  le_sound c C h v := by exact twoPort_le_sound c C h v
  ge c C := decide (0 ≤ (columnGram C).first - c ∧ 0 ≤ (columnGram C).second - c ∧
    QuadraticAlgebra.norm (columnGram C).cross ≤
      ((columnGram C).first - c) * ((columnGram C).second - c))
  ge_sound c C h v := by exact twoPort_ge_sound c C h v
  witnessLe c C :=
    witness2 (c - (columnGram C).first) (c - (columnGram C).second) (-(columnGram C).cross)
  witnessGe c C :=
    witness2 ((columnGram C).first - c) ((columnGram C).second - c) (columnGram C).cross

/-! ### Margin verdicts -/

/-- The sum `δ = Σ r i j` of the radii of a matrix of disks. -/
@[expose] def RatDisk.spread (E : Matrix (Fin n) (Fin n) RatDisk) : ℚ := ∑ i, ∑ j, (E i j).radius

/-- **Upper gain bound `‖S v‖ ≤ g ‖v‖` with margin** (passivity for `g = 1`). With
`δ = RatDisk.spread E` and centers `C`: `pass` if `δ ≤ g` and the oracle certifies
`‖C v‖² ≤ (g - δ)² ‖v‖²`; `fail v` if `0 ≤ g` and the oracle's `v` has
`(g + δ)² ‖v‖² < ‖C v‖²`, checked exactly; otherwise `undecided`. -/
@[expose] def gainLeMargin (O : GainOracle n) (g : ℚ) (E : Matrix (Fin n) (Fin n) RatDisk) :
    PointVerdict :=
  let δ := RatDisk.spread E
  let C := E.map RatDisk.center
  if δ ≤ g ∧ O.le ((g - δ) ^ 2) C = true then .pass
  else
    let v := O.witnessLe ((g + δ) ^ 2) C
    if 0 ≤ g ∧ (g + δ) ^ 2 * gaussNormSq (gaussVec (n := n) v) <
        gaussNormSq (C *ᵥ gaussVec v) then .fail v
    else .undecided

/-- **Lower gain bound `g ‖v‖ ≤ ‖S v‖` with margin.** `pass` if `0 ≤ g` and the oracle
certifies `(g + δ)² ‖v‖² ≤ ‖C v‖²`; `fail v` if `δ ≤ g` and the oracle's `v` has
`‖C v‖² < (g - δ)² ‖v‖²`, checked exactly; otherwise `undecided`. -/
@[expose] def gainGeMargin (O : GainOracle n) (g : ℚ) (E : Matrix (Fin n) (Fin n) RatDisk) :
    PointVerdict :=
  let δ := RatDisk.spread E
  let C := E.map RatDisk.center
  if 0 ≤ g ∧ O.ge ((g + δ) ^ 2) C = true then .pass
  else
    let v := O.witnessGe ((g - δ) ^ 2) C
    if δ ≤ g ∧ gaussNormSq (C *ᵥ gaussVec (n := n) v) <
        (g - δ) ^ 2 * gaussNormSq (gaussVec (n := n) v) then .fail v
    else .undecided

variable {S : Matrix (Fin n) (Fin n) ℂ} {E : Matrix (Fin n) (Fin n) RatDisk}

private theorem near_of_contains (hE : ∀ i j, (E i j).Contains (S i j)) (v : Fin n → ℂ) :
    ‖WithLp.toLp 2 (S *ᵥ v)‖ ≤ ‖WithLp.toLp 2 ((E.map RatDisk.center).map toComplex *ᵥ v)‖ +
        (RatDisk.spread E : ℝ) * ‖WithLp.toLp 2 v‖ ∧
      ‖WithLp.toLp 2 ((E.map RatDisk.center).map toComplex *ᵥ v)‖ ≤
        ‖WithLp.toLp 2 (S *ᵥ v)‖ + (RatDisk.spread E : ℝ) * ‖WithLp.toLp 2 v‖ := by
  have h := norm_mulVec_near (S := S) (C := (E.map RatDisk.center).map toComplex)
    (r := fun i j => ((E i j).radius : ℝ)) (fun i j => RatDisk.contains_iff.mp (hE i j)) v
  have e : ((RatDisk.spread E : ℚ) : ℝ) = ∑ i, ∑ j, ((E i j).radius : ℝ) := by
    rw [RatDisk.spread]
    push_cast
    rfl
  rw [e]
  exact h

private theorem spread_nonneg (hE : ∀ i j, (E i j).Contains (S i j)) :
    (0 : ℝ) ≤ RatDisk.spread E := by
  rw [RatDisk.spread]
  push_cast
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hE i j).radius_nonneg

private theorem rat_gauss_lt_norm_iff (c : ℚ) (C : Matrix (Fin n) (Fin n) ℚi) {v : List ℚi}
    (hc : 0 ≤ (c : ℝ)) :
    (c ^ 2 * gaussNormSq (gaussVec (n := n) v) < gaussNormSq (C *ᵥ gaussVec (n := n) v) ↔
      (c : ℝ) * ‖WithLp.toLp 2 (⇑toComplex ∘ gaussVec (n := n) v)‖ <
        ‖WithLp.toLp 2 (C.map toComplex *ᵥ (⇑toComplex ∘ gaussVec (n := n) v))‖) ∧
    (gaussNormSq (C *ᵥ gaussVec (n := n) v) < c ^ 2 * gaussNormSq (gaussVec (n := n) v) ↔
      ‖WithLp.toLp 2 (C.map toComplex *ᵥ (⇑toComplex ∘ gaussVec (n := n) v))‖ <
        (c : ℝ) * ‖WithLp.toLp 2 (⇑toComplex ∘ gaussVec (n := n) v)‖) := by
  simp only [← Rat.cast_lt (K := ℝ), Rat.cast_mul, Rat.cast_pow, cast_gaussNormSq,
    map_mulVec_toComplex, ← mul_pow]
  exact ⟨sq_lt_sq₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _),
    sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))⟩

/-- **`pass` on an upper gain bound**: `‖S v‖ ≤ g ‖v‖` for every `v`, for every `S` whose entries
lie in the disks. -/
theorem norm_mulVec_le_of_gainLeMargin {O : GainOracle n} {g : ℚ}
    (hE : ∀ i j, (E i j).Contains (S i j)) (h : gainLeMargin O g E = .pass) (v : Fin n → ℂ) :
    ‖WithLp.toLp 2 (S *ᵥ v)‖ ≤ g * ‖WithLp.toLp 2 v‖ := by
  dsimp only [gainLeMargin] at h
  split_ifs at h with h1 h2
  · obtain ⟨hδ, hO⟩ := h1
    have hC := O.le_sound _ _ hO v
    have hCv : ‖WithLp.toLp 2 ((E.map RatDisk.center).map toComplex *ᵥ v)‖ ≤
        (g - RatDisk.spread E) * ‖WithLp.toLp 2 v‖ := by
      refine (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (by cast_linarith only [hδ]) (norm_nonneg _))).1 ?_
      cast_nlinarith only [hC]
    have := (near_of_contains hE v).1
    nlinarith

/-- **`fail v` on an upper gain bound**: the returned `v` has `g ‖v‖ < ‖S v‖`, for every `S`
whose entries lie in the disks (so `S` is not passive for `g = 1`). -/
theorem lt_norm_mulVec_of_gainLeMargin {O : GainOracle n} {g : ℚ} {v : List ℚi}
    (hE : ∀ i j, (E i j).Contains (S i j)) (h : gainLeMargin O g E = .fail v) :
    g * ‖WithLp.toLp 2 (⇑toComplex ∘ gaussVec (n := n) v)‖ <
      ‖WithLp.toLp 2 (S *ᵥ (⇑toComplex ∘ gaussVec (n := n) v))‖ := by
  have hnear := (near_of_contains hE (⇑toComplex ∘ gaussVec (n := n) v)).2
  dsimp only [gainLeMargin] at h
  split_ifs at h with h1 h2
  cases h
  have hC := (rat_gauss_lt_norm_iff (g + RatDisk.spread E) (E.map RatDisk.center)
    (by cast_linarith only [h2.1, spread_nonneg hE])).1.mp h2.2
  cast_linarith only [hnear, hC]

/-- **`pass` on a lower gain bound**: `g ‖v‖ ≤ ‖S v‖` for every `v`. -/
theorem le_norm_mulVec_of_gainGeMargin {O : GainOracle n} {g : ℚ}
    (hE : ∀ i j, (E i j).Contains (S i j)) (h : gainGeMargin O g E = .pass) (v : Fin n → ℂ) :
    g * ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 (S *ᵥ v)‖ := by
  dsimp only [gainGeMargin] at h
  split_ifs at h with h1 h2
  · obtain ⟨hg, hO⟩ := h1
    have hC := O.ge_sound _ _ hO v
    have hδ := spread_nonneg hE
    have hCv : (g + RatDisk.spread E) * ‖WithLp.toLp 2 v‖ ≤
        ‖WithLp.toLp 2 ((E.map RatDisk.center).map toComplex *ᵥ v)‖ := by
      refine (sq_le_sq₀
        (mul_nonneg (by cast_linarith only [hg, hδ]) (norm_nonneg _)) (norm_nonneg _)).1 ?_
      cast_nlinarith only [hC]
    have := (near_of_contains hE v).2
    nlinarith

/-- **`fail v` on a lower gain bound**: the returned `v` has `‖S v‖ < g ‖v‖`. -/
theorem norm_mulVec_lt_of_gainGeMargin {O : GainOracle n} {g : ℚ} {v : List ℚi}
    (hE : ∀ i j, (E i j).Contains (S i j)) (h : gainGeMargin O g E = .fail v) :
    ‖WithLp.toLp 2 (S *ᵥ (⇑toComplex ∘ gaussVec (n := n) v))‖ <
      g * ‖WithLp.toLp 2 (⇑toComplex ∘ gaussVec (n := n) v)‖ := by
  have hnear := (near_of_contains hE (⇑toComplex ∘ gaussVec (n := n) v)).1
  dsimp only [gainGeMargin] at h
  split_ifs at h with h1 h2
  cases h
  have hC := (rat_gauss_lt_norm_iff (g - RatDisk.spread E) (E.map RatDisk.center)
    (by cast_linarith only [h2.1])).2.mp h2.2
  cast_linarith only [hnear, hC]

/-! ### Reciprocity with margin -/

/-- The verdict on one pair `(i, j)` for `‖S i j - S j i‖ ≤ ε`. -/
inductive PairVerdict where
  /-- `‖S i j - S j i‖ ≤ ε` for the exact data. -/
  | within
  /-- `‖S i j - S j i‖ > ε` for the exact data. -/
  | beyond
  /-- The enclosures are too wide to decide. -/
  | undecided

@[expose] section

deriving instance DecidableEq for PairVerdict

end

/-- **Reciprocity of one pair with margin**: with `d = ‖C i j - C j i‖` and
`ρ = r i j + r j i`, `within` if `d + ρ ≤ ε`, `beyond` if `0 ≤ ε` and `ε + ρ < d` (decided on
squares), otherwise `undecided`. -/
@[expose] def reciprocityPair (ε : ℚ) (E : Matrix (Fin n) (Fin n) RatDisk) (i j : Fin n) :
    PairVerdict :=
  let d := QuadraticAlgebra.norm ((E i j).center - (E j i).center)
  let ρ := (E i j).radius + (E j i).radius
  if ρ ≤ ε ∧ d ≤ (ε - ρ) ^ 2 then .within
  else if 0 ≤ ε ∧ (ε + ρ) ^ 2 < d then .beyond
  else .undecided

/-- An entry of a reciprocity report: a pair `i < j` and its verdict. -/
structure PairReport (n : ℕ) where
  /-- The row. -/
  i : Fin n
  /-- The column. -/
  j : Fin n
  /-- The verdict on `‖S i j - S j i‖ ≤ ε`. -/
  verdict : PairVerdict

@[expose] section

deriving instance DecidableEq for PairReport

end

/-- The pairs `i < j` whose reciprocity verdict is not `within`, with their verdicts. -/
@[expose] def reciprocityReport (ε : ℚ) (E : Matrix (Fin n) (Fin n) RatDisk) :
    List (PairReport n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter fun j => decide (i < j)).filterMap
    fun j => if reciprocityPair ε E i j = .within then none
      else some ⟨i, j, reciprocityPair ε E i j⟩

private theorem norm_center_sub (i j : Fin n) :
    ‖toComplex (E i j).center - toComplex (E j i).center‖ ^ 2 =
      ((QuadraticAlgebra.norm ((E i j).center - (E j i).center) : ℚ) : ℝ) := by
  rw [← map_sub, Complex.sq_norm, normSq_toComplex]

private theorem norm_pair_near {i j : Fin n} (hij : (E i j).Contains (S i j))
    (hji : (E j i).Contains (S j i)) :
    ‖S i j - S j i‖ ≤ ‖toComplex (E i j).center - toComplex (E j i).center‖ +
        ((E i j).radius + (E j i).radius : ℚ) ∧
      ‖toComplex (E i j).center - toComplex (E j i).center‖ ≤
        ‖S i j - S j i‖ + ((E i j).radius + (E j i).radius : ℚ) := by
  have h1 := hij
  have h2 := hji
  rw [RatDisk.contains_iff] at h1 h2
  have e1 : S i j - S j i = (toComplex (E i j).center - toComplex (E j i).center) +
      ((S i j - toComplex (E i j).center) - (S j i - toComplex (E j i).center)) := by ring
  have e2 : toComplex (E i j).center - toComplex (E j i).center = (S i j - S j i) -
      ((S i j - toComplex (E i j).center) - (S j i - toComplex (E j i).center)) := by ring
  have t := norm_sub_le (S i j - toComplex (E i j).center) (S j i - toComplex (E j i).center)
  push_cast
  constructor
  · rw [e1]
    have := norm_add_le (toComplex (E i j).center - toComplex (E j i).center)
      ((S i j - toComplex (E i j).center) - (S j i - toComplex (E j i).center))
    linarith
  · rw [e2]
    have := norm_sub_le (S i j - S j i)
      ((S i j - toComplex (E i j).center) - (S j i - toComplex (E j i).center))
    linarith

/-- **`within`**: `‖S i j - S j i‖ ≤ ε` for every `S` whose entries `(i, j)` and `(j, i)` lie in
their disks. -/
theorem norm_sub_le_of_reciprocityPair {ε : ℚ} {i j : Fin n} (hij : (E i j).Contains (S i j))
    (hji : (E j i).Contains (S j i)) (h : reciprocityPair ε E i j = .within) :
    ‖S i j - S j i‖ ≤ ε := by
  dsimp only [reciprocityPair] at h
  split_ifs at h with h1
  obtain ⟨hρ, hd⟩ := h1
  have hn := norm_center_sub (E := E) i j
  have hd' : ‖toComplex (E i j).center - toComplex (E j i).center‖ ≤
      ε - (((E i j).radius + (E j i).radius : ℚ) : ℝ) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by cast_linarith only [hρ])).1 ?_
    rw [hn]
    exact_mod_cast hd
  linarith [(norm_pair_near hij hji).1]

/-- **`beyond`**: `ε < ‖S i j - S j i‖` for every `S` whose entries `(i, j)` and `(j, i)` lie in
their disks. -/
theorem lt_norm_sub_of_reciprocityPair {ε : ℚ} {i j : Fin n} (hij : (E i j).Contains (S i j))
    (hji : (E j i).Contains (S j i)) (h : reciprocityPair ε E i j = .beyond) :
    (ε : ℝ) < ‖S i j - S j i‖ := by
  dsimp only [reciprocityPair] at h
  split_ifs at h with h1 h2
  obtain ⟨hε, hd⟩ := h2
  have hn := norm_center_sub (E := E) i j
  have hd' : (ε : ℝ) + (((E i j).radius + (E j i).radius : ℚ) : ℝ) <
      ‖toComplex (E i j).center - toComplex (E j i).center‖ := by
    refine (sq_lt_sq₀ (by cast_linarith only [hε, hij.radius_nonneg, hji.radius_nonneg])
      (norm_nonneg _)).1 ?_
    rw [hn]
    exact_mod_cast hd
  linarith [(norm_pair_near hij hji).2]

/-- **Reciprocity within `ε`**: if no pair is reported, `‖S i j - S j i‖ ≤ ε` for all `i, j`. -/
theorem norm_sub_le_of_reciprocityReport_eq_nil {ε : ℚ} (hε : 0 ≤ ε)
    (hE : ∀ i j, (E i j).Contains (S i j)) (h : reciprocityReport ε E = []) (i j : Fin n) :
    ‖S i j - S j i‖ ≤ ε := by
  have key : ∀ i j : Fin n, i < j → ‖S i j - S j i‖ ≤ ε := by
    intro i j hij
    refine norm_sub_le_of_reciprocityPair (hE i j) (hE j i) ?_
    by_contra hne
    have : (⟨i, j, reciprocityPair ε E i j⟩ : PairReport n) ∈ reciprocityReport ε E := by
      simp only [reciprocityReport, List.mem_flatMap, List.mem_filterMap, List.mem_filter,
        List.mem_finRange, decide_eq_true_eq, true_and]
      exact ⟨i, j, hij, by simp [hne]⟩
    rw [h] at this
    simp at this
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key i j hij
  · simpa using (show (0 : ℝ) ≤ ε by exact_mod_cast hε)
  · rw [← norm_neg, neg_sub]
    exact key j i hij

end Cslib.Electrical
