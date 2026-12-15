/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import CslibFrontier.Foundations.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith

/-!
# Mixed strategies

A *mixed strategy* over a finite set `ι` of pure strategies is a probability vector `x : ι → ℝ`
lying in the coordinate-weight image of Mathlib's `Convexity.StdSimplex ℝ ι` (Mathlib's replacement
for the deprecated `stdSimplex ℝ ι`): its entries are nonnegative and sum to `1`
(`Cslib.GameTheory.IsMixedStrategy`, `Cslib.GameTheory.isMixedStrategy_iff`). Mixed strategies are
kept as plain vectors so that they can be fed directly to `Matrix.mulVec`, to the polyhedral API in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Vertex`, and to continuous maps on `ι → ℝ`, while
inheriting convexity (`convex_setOf_isMixedStrategy`) and coordinate bounds directly from
`Convexity.StdSimplex ℝ ι`.

## Main definitions

* `Cslib.GameTheory.IsMixedStrategy`: a probability vector, defined as membership in the
  coordinate-weight image of `Convexity.StdSimplex ℝ ι`.
* `Cslib.GameTheory.IsMixedStrategy.toStdSimplex`: convert a mixed strategy vector back into a
  point of `Convexity.StdSimplex ℝ ι`.
* `Cslib.GameTheory.boolMixed`: binary mixed strategy with `false ↦ p`, `true ↦ 1 - p`
  (matching [Kearns2007], §7.2, p. 162, where action `0` is `false`).
* `Cslib.GameTheory.boolMixedTrue`: binary (Bernoulli) mixed strategy with `true ↦ p`,
  `false ↦ 1 - p`.

## Main results

* `Cslib.GameTheory.isMixedStrategy_iff`: characterization as `(∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1`.
* `Cslib.GameTheory.convex_setOf_isMixedStrategy`: convexity of the mixed-strategy simplex
  inherited from `Convexity.StdSimplex ℝ ι`.
* `Cslib.GameTheory.IsMixedStrategy.forall_dotProduct_le_iff`: a probability vector maximizes a
  linear function over the simplex iff its support consists of maximizers.
* `Cslib.GameTheory.IsMixedStrategy.dotProduct_le_of_forall_le`,
  `Cslib.GameTheory.IsMixedStrategy.dotProduct_eq_of_forall_pos`: averages under a mixed strategy.
* `Cslib.GameTheory.IsMixedStrategy.bool_apply_false`,
  `Cslib.GameTheory.IsMixedStrategy.bool_apply_true`,
  `Cslib.GameTheory.boolMixed_sum_eq_one`, `Cslib.GameTheory.boolMixedTrue_sum_eq_one`,
  `Cslib.GameTheory.isMixedStrategy_boolMixed_iff`,
  `Cslib.GameTheory.isMixedStrategy_boolMixedTrue_iff`,
  `Cslib.GameTheory.forall_pos_boolMixed_iff`, `Cslib.GameTheory.forall_pos_boolMixedTrue_iff`,
  `Cslib.GameTheory.eq_boolMixed_of_isMixedStrategy`,
  `Cslib.GameTheory.eq_boolMixedTrue_of_isMixedStrategy`: binary mixed strategy normalizations.
-/

public section

open Finset Matrix

namespace Cslib.GameTheory

variable {ι : Type*} [Fintype ι] {x w : ι → ℝ} {c : ℝ}

/-- A *mixed strategy* over a finite set `ι` of pure strategies: a probability vector in the
coordinate-weight image of Mathlib's `Convexity.StdSimplex ℝ ι`. -/
-- `[Fintype ι]` restricts the public domain to finite strategy sets, matching `isMixedStrategy_iff`
-- (`(∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1`) and preserving the established signature across `GameTheory/`.
@[nolint unusedArguments]
def IsMixedStrategy {ι : Type*} [Fintype ι] (x : ι → ℝ) : Prop :=
  x ∈ Set.range fun p : Convexity.StdSimplex ℝ ι => (p.weights : ι → ℝ)

/-- Mixed strategies are the weight vectors of the points of `Convexity.StdSimplex ℝ ι`. -/
theorem isMixedStrategy_iff_mem_range_weights :
    IsMixedStrategy x ↔ x ∈ Set.range fun p : Convexity.StdSimplex ℝ ι => (p.weights : ι → ℝ) := by
  unfold IsMixedStrategy
  rfl

/-- A vector `x : ι → ℝ` is a mixed strategy iff its coordinates are nonnegative and sum to `1`. -/
theorem isMixedStrategy_iff : IsMixedStrategy x ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  rw [isMixedStrategy_iff_mem_range_weights, Convexity.StdSimplex.range_toFun_comp_weights]
  simp

/-- Every coordinate of a mixed strategy is nonnegative. -/
theorem IsMixedStrategy.nonneg (hx : IsMixedStrategy x) (i : ι) : 0 ≤ x i := by
  obtain ⟨p, rfl⟩ := hx
  exact p.weights_nonneg i

/-- The coordinates of a mixed strategy sum to `1`. -/
theorem IsMixedStrategy.sum_eq_one (hx : IsMixedStrategy x) : ∑ i, x i = 1 := by
  obtain ⟨p, rfl⟩ := hx
  exact p.total_of_fintype

/-- Every coordinate of a mixed strategy is at most `1`. -/
theorem IsMixedStrategy.le_one (hx : IsMixedStrategy x) (i : ι) : x i ≤ 1 := by
  obtain ⟨p, rfl⟩ := hx
  exact p.weights_apply_le_one i

scoped grind_pattern IsMixedStrategy.sum_eq_one => IsMixedStrategy x

/-- The coordinate weights of any point of `Convexity.StdSimplex ℝ ι` form a mixed strategy. -/
@[simp] theorem isMixedStrategy_weights (p : Convexity.StdSimplex ℝ ι) :
    IsMixedStrategy (p.weights : ι → ℝ) :=
  ⟨p, rfl⟩

/-- Convert a mixed strategy vector into the corresponding point of `Convexity.StdSimplex ℝ ι`. -/
noncomputable def IsMixedStrategy.toStdSimplex (hx : IsMixedStrategy x) :
    Convexity.StdSimplex ℝ ι :=
  .ofFintype x hx.nonneg hx.sum_eq_one

/-- The weights of `hx.toStdSimplex` recover the coordinates of `x`. -/
@[simp, scoped grind =] theorem weights_toStdSimplex (hx : IsMixedStrategy x) (i : ι) :
    hx.toStdSimplex.weights i = x i := by
  rfl

/-- Converting the weights of a `Convexity.StdSimplex ℝ ι` point back recovers the point. -/
@[simp, scoped grind =] theorem toStdSimplex_weights (p : Convexity.StdSimplex ℝ ι) :
    (isMixedStrategy_weights p).toStdSimplex = p := by
  ext i
  rfl

/-- A mixed strategy plays some pure strategy with positive probability. -/
theorem IsMixedStrategy.exists_pos (hx : IsMixedStrategy x) : ∃ i, 0 < x i := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨i, hi⟩ := p.support_weights_nonempty
  exact ⟨i, (p.weights_nonneg i).lt_of_ne' (Finsupp.mem_support_iff.1 hi)⟩

/-- A mixed strategy is nonzero. -/
theorem IsMixedStrategy.ne_zero (hx : IsMixedStrategy x) : x ≠ 0 := by
  obtain ⟨p, rfl⟩ := hx
  exact fun h => p.weights_ne_zero (Finsupp.ext (congrFun h))

/-- Averaging a positive vector under a mixed strategy gives a positive number. -/
theorem IsMixedStrategy.dotProduct_pos (hx : IsMixedStrategy x) (hw : ∀ i, 0 < w i) :
    0 < x ⬝ᵥ w := by
  obtain ⟨i, hi⟩ := hx.exists_pos
  exact (sum_pos_iff_of_nonneg fun j _ => mul_nonneg (hx.nonneg j) (hw j).le).2
    ⟨i, mem_univ _, mul_pos hi (hw i)⟩

/-- Normalizing a nonzero nonnegative vector gives a mixed strategy. -/
theorem isMixedStrategy_inv_sum_smul (hx : ∀ i, 0 ≤ x i) (hx₀ : x ≠ 0) :
    IsMixedStrategy ((∑ i, x i)⁻¹ • x) := by
  have hpos : 0 < ∑ i, x i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx₀
    exact (sum_pos_iff_of_nonneg fun j _ => hx j).2 ⟨i, mem_univ _, (hx i).lt_of_ne' hi⟩
  refine isMixedStrategy_iff.2 ⟨fun i => smul_nonneg (inv_nonneg.2 hpos.le) (hx i), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
  exact inv_mul_cancel₀ hpos.ne'

/-- A mixed strategy is determined by the ray it spans. -/
theorem IsMixedStrategy.eq_of_smul_eq_smul {x' : ι → ℝ} {c' : ℝ} (hx : IsMixedStrategy x)
    (hx' : IsMixedStrategy x') (hc : c ≠ 0) (h : c • x = c' • x') : x = x' := by
  have hcc : c = c' := by
    have := congrArg (fun v : ι → ℝ => ∑ i, v i) h
    simpa only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hx.sum_eq_one, hx'.sum_eq_one, mul_one]
      using this
  subst hcc
  exact smul_right_injective _ hc h

/-- A pure strategy, as a mixed strategy. -/
@[simp] theorem isMixedStrategy_single [DecidableEq ι] (i : ι) :
    IsMixedStrategy (Pi.single i (1 : ℝ)) := by
  refine ⟨.single i, ?_⟩
  ext j
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

scoped grind_pattern isMixedStrategy_single => IsMixedStrategy (Pi.single i (1 : ℝ))

/-- Reindexing pure strategies along an equivalence preserves being a mixed strategy. -/
@[scoped grind =] theorem isMixedStrategy_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (x : ι → ℝ) : IsMixedStrategy (x ∘ e) ↔ IsMixedStrategy x := by
  simp only [isMixedStrategy_iff, Function.comp_apply, e.forall_congr_left,
    Equiv.apply_symm_apply, Fintype.sum_equiv e _ _ fun _ => rfl]

/-- The set of mixed strategies over `ι` is convex, inherited from the `ConvexSpace` structure on
`Convexity.StdSimplex ℝ ι`. -/
theorem convex_setOf_isMixedStrategy : Convex ℝ {x : ι → ℝ | IsMixedStrategy x} := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b ha hb hab
  refine ⟨Convexity.convexCombPair a b ha hb hab p q, ?_⟩
  ext i
  simp [Convexity.StdSimplex.weights_convexCombPair]

/-- Averaging a vector that equals `c` on the support of a mixed strategy gives `c`. -/
theorem IsMixedStrategy.dotProduct_eq_of_forall_pos (hx : IsMixedStrategy x)
    (h : ∀ i, 0 < x i → w i = c) : x ⬝ᵥ w = c := by
  calc x ⬝ᵥ w = ∑ i, x i * c := by
        refine sum_congr rfl fun i _ => ?_
        rcases (hx.nonneg i).lt_or_eq with hi | hi
        · rw [h i hi]
        · rw [← hi, zero_mul, zero_mul]
    _ = c := by rw [← sum_mul, hx.sum_eq_one, one_mul]

/-- Averaging a vector bounded by `c` under a mixed strategy gives at most `c`. -/
theorem IsMixedStrategy.dotProduct_le_of_forall_le (hx : IsMixedStrategy x) (h : ∀ i, w i ≤ c) :
    x ⬝ᵥ w ≤ c := by
  calc x ⬝ᵥ w = ∑ i, x i * w i := rfl
    _ ≤ ∑ i, x i * c := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hx.nonneg i)
    _ = c := by rw [← sum_mul, hx.sum_eq_one, one_mul]

/-- A mixed strategy maximizes the linear function `x ↦ x ⬝ᵥ w` over all mixed strategies iff every
pure strategy in its support maximizes `w`. -/
theorem IsMixedStrategy.forall_dotProduct_le_iff (hx : IsMixedStrategy x) :
    (∀ x', IsMixedStrategy x' → x' ⬝ᵥ w ≤ x ⬝ᵥ w) ↔ ∀ i, 0 < x i → ∀ i', w i' ≤ w i := by
  classical
  constructor
  · intro h i hi i'
    have hle (j : ι) : w j ≤ x ⬝ᵥ w := by
      simpa only [single_dotProduct, one_mul] using h _ (isMixedStrategy_single j)
    by_contra! hlt
    have hstrict := sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hx.nonneg j))
      ⟨i, mem_univ _, mul_lt_mul_of_pos_left (hlt.trans_le (hle i')) hi⟩
    exact (lt_irrefl (x ⬝ᵥ w))
      (by simpa only [dotProduct, ← sum_mul, hx.sum_eq_one, one_mul] using hstrict)
  · intro h x' hx'
    obtain ⟨i₀, hi₀⟩ := hx.exists_pos
    rw [hx.dotProduct_eq_of_forall_pos fun i hi => le_antisymm (h i₀ hi₀ i) (h i hi i₀)]
    exact hx'.dotProduct_le_of_forall_le (h i₀ hi₀)

/-! ### Binary mixed strategy parameterizations -/

/-- Parameterization of a binary mixed strategy by `p ∈ [0, 1]`: plays `false` (action `0` in
[Kearns2007], §7.2, p. 162) with probability `p` and `true` (action `1`) with probability `1 - p`.

Note the polarity: `boolMixed p false = p` and `boolMixed p true = 1 - p` (inverted from a
Bernoulli distribution on `Bool`). Use `boolMixedTrue` when parameterizing by the probability of
`true`; the two are related by `boolMixed_eq_boolMixedTrue`. -/
@[expose] def boolMixed (p : ℝ) : Bool → ℝ :=
  fun b => if b then 1 - p else p

/-- `boolMixed p` assigns probability `p` to `false`. -/
@[simp, scoped grind =] theorem boolMixed_false (p : ℝ) : boolMixed p false = p := rfl

/-- `boolMixed p` assigns probability `1 - p` to `true`. -/
@[simp, scoped grind =] theorem boolMixed_true (p : ℝ) : boolMixed p true = 1 - p := rfl

/-- The coordinates of `boolMixed p` sum to `1`. -/
@[scoped grind =] theorem boolMixed_sum_eq_one (p : ℝ) : ∑ b, boolMixed p b = 1 := by
  simp

/-- For a binary mixed strategy `x`, `x false = 1 - x true`. -/
theorem IsMixedStrategy.bool_apply_false {x : Bool → ℝ} (hx : IsMixedStrategy x) :
    x false = 1 - x true := by
  have hsum : x true + x false = 1 := by simpa only [Fintype.sum_bool] using hx.sum_eq_one
  linarith

/-- For a binary mixed strategy `x`, `x true = 1 - x false`. -/
theorem IsMixedStrategy.bool_apply_true {x : Bool → ℝ} (hx : IsMixedStrategy x) :
    x true = 1 - x false := by
  linarith [hx.bool_apply_false]

scoped grind_pattern IsMixedStrategy.bool_apply_false => IsMixedStrategy x

/-- `boolMixed p` is a mixed strategy iff `0 ≤ p ≤ 1`. -/
@[simp, scoped grind =] theorem isMixedStrategy_boolMixed_iff {p : ℝ} :
    IsMixedStrategy (boolMixed p) ↔ 0 ≤ p ∧ p ≤ 1 := by
  simp only [isMixedStrategy_iff, boolMixed_sum_eq_one, and_true, Bool.forall_bool,
    boolMixed_false, boolMixed_true, sub_nonneg]

/-- `boolMixed p` has strictly positive coordinates iff `0 < p < 1`. -/
theorem forall_pos_boolMixed_iff {p : ℝ} :
    (∀ b, 0 < boolMixed p b) ↔ 0 < p ∧ p < 1 := by
  simp only [Bool.forall_bool, boolMixed_false, boolMixed_true, sub_pos]

/-- Every binary mixed strategy equals `boolMixed (x false)`. -/
theorem eq_boolMixed_of_isMixedStrategy {x : Bool → ℝ} (hx : IsMixedStrategy x) :
    x = boolMixed (x false) := by
  funext b
  cases b
  · rfl
  · exact hx.bool_apply_true

/-- The parameterization `boolMixed` is injective. -/
theorem boolMixed_injective : Function.Injective boolMixed := fun _ _ h => by
  simpa using congrFun h false

/-- Binary (Bernoulli) mixed strategy parameterized by `p ∈ [0, 1]`: plays `true` with probability
`p` and `false` with probability `1 - p`.

Prefer this over `boolMixed` (which assigns `p` to `false`, following [Kearns2007], §7.2) when
parameterizing by the probability of `true`; the two are related by
`boolMixedTrue_eq_boolMixed`. -/
@[expose] def boolMixedTrue (p : ℝ) : Bool → ℝ :=
  fun b => if b then p else 1 - p

/-- `boolMixedTrue p` assigns probability `p` to `true`. -/
@[simp, scoped grind =] theorem boolMixedTrue_true (p : ℝ) : boolMixedTrue p true = p := rfl

/-- `boolMixedTrue p` assigns probability `1 - p` to `false`. -/
@[simp, scoped grind =] theorem boolMixedTrue_false (p : ℝ) : boolMixedTrue p false = 1 - p := rfl

/-- `boolMixedTrue p` equals `boolMixed (1 - p)`. -/
theorem boolMixedTrue_eq_boolMixed (p : ℝ) : boolMixedTrue p = boolMixed (1 - p) := by
  funext b
  cases b <;> simp [boolMixedTrue, boolMixed]

/-- `boolMixed p` equals `boolMixedTrue (1 - p)`. -/
theorem boolMixed_eq_boolMixedTrue (p : ℝ) : boolMixed p = boolMixedTrue (1 - p) := by
  funext b
  cases b <;> simp [boolMixedTrue, boolMixed]

/-- The coordinates of `boolMixedTrue p` sum to `1`. -/
@[scoped grind =] theorem boolMixedTrue_sum_eq_one (p : ℝ) :
    ∑ b, boolMixedTrue p b = 1 := by
  simp

/-- `boolMixedTrue p` is a mixed strategy iff `0 ≤ p ≤ 1`. -/
@[simp, scoped grind =] theorem isMixedStrategy_boolMixedTrue_iff {p : ℝ} :
    IsMixedStrategy (boolMixedTrue p) ↔ 0 ≤ p ∧ p ≤ 1 := by
  simp only [isMixedStrategy_iff, boolMixedTrue_sum_eq_one, and_true, Bool.forall_bool,
    boolMixedTrue_false, boolMixedTrue_true, sub_nonneg]
  exact and_comm

/-- `boolMixedTrue p` has strictly positive coordinates iff `0 < p < 1`. -/
theorem forall_pos_boolMixedTrue_iff {p : ℝ} :
    (∀ b, 0 < boolMixedTrue p b) ↔ 0 < p ∧ p < 1 := by
  simp only [Bool.forall_bool, boolMixedTrue_false, boolMixedTrue_true, sub_pos, and_comm]

/-- Every binary mixed strategy equals `boolMixedTrue (x true)`. -/
theorem eq_boolMixedTrue_of_isMixedStrategy {x : Bool → ℝ} (hx : IsMixedStrategy x) :
    x = boolMixedTrue (x true) := by
  funext b
  cases b
  · exact hx.bool_apply_false
  · rfl

/-- The parameterization `boolMixedTrue` is injective. -/
theorem boolMixedTrue_injective : Function.Injective boolMixedTrue := fun _ _ h => by
  simpa using congrFun h true

end Cslib.GameTheory
