/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Simplex.Minimax
public import CslibFrontier.GameTheory.Bimatrix.FNP
public import CslibFrontier.GameTheory.Bimatrix.ZeroSum
public import CslibFrontier.GameTheory.Strategic.ApproxNash
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate bimatrix Nash equilibria beyond `1 / 2` via zero-sum difference mixing

In a finite two-player bimatrix game `G : BimatrixGame M N` with payoffs normalized to `[0, 1]`
([TardosVazirani2007]), the two-step best-response output bound (`isApproxNash_half_dmp` in
`CslibFrontier.GameTheory.Strategic.ApproxNash`, after [DaskalakisMehtaPapadimitriou2006], full
WINE 2006 text paywalled / internal locator unverified; cf. [Papadimitriou2007], Section 2.6.6,
p. 45) achieves an additive `(1 / 2)` approximation on supports of sizes `(2, 1)`. Reaching
strictly smaller additive regret requires
departing from `(2, 1)` pure-column profiles and exploiting an equilibrium `(xStar, yStar)` of the
auxiliary zero-sum difference game `zeroSum (G.A - G.B)`.

This module develops explicit regret certificates, two-sided zero-sum difference mixing,
executable rational solvers, native `MultiTapeTM` polynomial-time algorithms, and matching `2 × 2`
and `3 × 3` tightness counterexamples:

* **Milestone constants and regret certificates** (`dmpGoldenBound`, `bbmApproxBound`,
  `bbmRatApproxBound`, `approxNash_milestone_chain`, `isApproxNash_iff_maxRegret_le`): establishes
  the strict hierarchy
  `0 < 1 / 2 - 1 / (3 * √6) < 73 / 200 < 3 / 8 < (3 - √5) / 2 < 1 / 2`
  and characterizes `G.IsApproxNash ε x y` by `G.maxRegret x y ≤ ε`.
* **Auxiliary zero-sum `(A - B)` regret transfer and parametric two-sided mixing**
  (`zeroSumDiff_regret_transfer`, `isApproxNash_mixPure_of_zeroSumDiff`): at any Nash equilibrium
  `(xStar, yStar)` of `G.zeroSumDiff = zeroSum (G.A - G.B)`, player 1's pure-deviation regret on row
  `i` is bounded by `(G.B *ᵥ yStar) i - G.payoff₂ xStar yStar`, and symmetrically for player 2.
  Mixing `mixPure α xStar i₁` against `mixPure δ yStar j₂` with adaptive weight
  `bbmAdaptiveDelta α g₁ d` yields a unified parametric `ε`-approximate Nash certificate increasing
  each player's support size by at most `1`.
* **Exact `(3 - √5) / 2` and `1 / 2 - 1 / (3 * √6)` (`< 3 / 8`) upper bounds**
  (`isApproxNash_dmpGolden_of_zeroSumDiff`, `exists_dmpGolden_isApproxNash`,
  `isApproxNash_bbm_of_zeroSumDiff`, `exists_bbm_isApproxNash`):
  - Pure-switch mixing (`α = 1`, [BosseByrkaMarkakis2010, Theorem 1], matching the additive
    guarantee of [DaskalakisMehtaPapadimitriou2007] via an auxiliary zero-sum difference game)
    achieves `dmpGoldenBound = (3 - √5) / 2 ≈ 0.38197`.
  - Linear-schedule two-sided mixing (`α = min 1 (1 - 3√6 / 2 + 8 g₁)`,
    [BosseByrkaMarkakis2010, Theorem 2]) achieves the exact algebraic constant
    `bbmApproxBound = 1 / 2 - 1 / (3 * √6) ≈ 0.36392 < 3 / 8 = 0.375`, proved via an exact quartic
    sum-of-squares factorization around the saddle point `g₁ = 1 / √6`.
* **Constructive rational `(73 / 200)` (`< 3 / 8`) solver and `MultiTapeTM` polynomial-time steps**
  (`isApproxNash_ratBound_of_zeroSumDiff`, `solveRationalApproxNash`,
  `isApproxNash_solveRationalApproxNash`, `dmpHalfCode_polytime`, `dmpHalfCode_isApproxNash`,
  `bbmRefineFromZeroSum_polytime`, `bbmRefineFromZeroSum_isApproxNash`):
  - A rational-arithmetic specialization of [BosseByrkaMarkakis2010, Algorithm 2] replacing the
    irrational `α`-schedule by `α ∈ {3 / 5, 1}` gives `ε = 73 / 200 = 0.365 < 3 / 8` in exact `ℚ`
    arithmetic; composing with Bland's simplex zero-sum solver
    `Cslib.Algorithms.Lean.Simplex.solveGame` ([MatousekGartner2007]) gives an unconditional finite
    rational solver.
  - On `MultiTapeTM`, `dmpHalfCode` computes a `(1 / 2)`-approximate `(2, 1)`-support Nash
    equilibrium unconditionally in polynomial time (`ComputableInPolyTime`,
    [DaskalakisMehtaPapadimitriou2006, Section 3, Theorem 1]), and `bbmRefineFromZeroSum` computes
    the `(73 / 200)` (`< 3 / 8`) BBM refinement from an auxiliary zero-sum equilibrium in polynomial
    time (polynomial-time LP solving on `MultiTapeTM` remains tracked in #7789).
* **Sharp `2 × 2` and `3 × 3` tightness witnesses** (`matchingPenniesBimatrix`,
  `not_isApproxNash_lt_half_dmpProfile_matchingPennies`,
  `not_isApproxNash_lt_third_of_pure_matchingPennies`, `dmpGoldenTightGame`,
  `not_isApproxNash_lt_dmpGoldenBound_pureSwitch`, `bbmTightGame`,
  `not_isApproxNash_lt_bbmApproxBound_bbmTightGame`, `isApproxNash_bbmApproxBound_bbmTightGame`):
  explicit matrix sharpness witnesses proving that DMP uniform-pair-vs-pure profiles cannot beat
  `1 / 2` (and arbitrary pure-column or pure-row profiles cannot beat `1 / 3`), pure-switch
  `(A - B)` mixing cannot beat `(3 - √5) / 2`, and two-sided `(A - B)` mixing cannot beat
  `1 / 2 - 1 / (3 * √6)` (attained with equality at `α = 1 - 1 / √6`, `δ = (1 - 1 / √6) / 2`).

## Main definitions

* `Cslib.GameTheory.BimatrixGame.dmpGoldenBound`: `(3 - √5) / 2 ≈ 0.38197`.
* `Cslib.GameTheory.BimatrixGame.bbmApproxBound`: `1 / 2 - 1 / (3 * √6) ≈ 0.36392`.
* `Cslib.GameTheory.BimatrixGame.bbmRatApproxBound`: rational bound `73 / 200 = 0.365 < 3 / 8`.
* `Cslib.GameTheory.BimatrixGame.rowRegret`, `colRegret`, `maxRegret`: pure-deviation regret
  certificates.
* `Cslib.GameTheory.BimatrixGame.zeroSumDiff`: auxiliary zero-sum game `zeroSum (G.A - G.B)`.
* `Cslib.GameTheory.BimatrixGame.mixPure`, `bbmAdaptiveDelta`: convex mixing with a pure strategy
  and adaptive BBM column weight.
* `Cslib.GameTheory.BimatrixGame.solveRationalApproxNash`: executable rational `(73 / 200)`-Nash
  solver composing `Simplex.solveGame` with two-branch rational BBM mixing.
* `Cslib.GameTheory.dmpHalfCode`, `Cslib.GameTheory.BimatrixZeroSumInput`,
  `Cslib.GameTheory.encBimatrixZeroSumInput`, `Cslib.GameTheory.bbmRefineFromZeroSum`: encoded
  polynomial-time algorithms on `MultiTapeTM`.
* `Cslib.GameTheory.BimatrixGame.matchingPenniesBimatrix`, `dmpGoldenTightGame`, `bbmTightGame`:
  explicit `2 × 2` and `3 × 3` tightness witnesses.

## Main results

* `Cslib.GameTheory.BimatrixGame.approxNash_milestone_chain`: strict chain
  `0 < bbmApproxBound < 73 / 200 < 3 / 8 < dmpGoldenBound < 1 / 2`.
* `Cslib.GameTheory.BimatrixGame.isApproxNash_iff_maxRegret_le`: exact regret characterization.
* `Cslib.GameTheory.BimatrixGame.zeroSumDiff_regret_transfer`: zero-sum `(A - B)` regret transfer.
* `Cslib.GameTheory.BimatrixGame.exists_dmpGolden_isApproxNash`: unconditional `(3 - √5) / 2`
  approximate Nash existence with support growth `≤ 1`.
* `Cslib.GameTheory.BimatrixGame.isApproxNash_bbm_of_zeroSumDiff`,
  `Cslib.GameTheory.BimatrixGame.exists_bbm_isApproxNash`: constructive and unconditional
  `1 / 2 - 1 / (3 * √6)` (`< 3 / 8`) approximate Nash equilibrium bounds.
* `Cslib.GameTheory.BimatrixGame.isApproxNash_solveRationalApproxNash`: soundness of the executable
  rational `(73 / 200)` (`< 3 / 8`) solver over `ℚ`.
* `Cslib.GameTheory.dmpHalfCode_polytime`, `Cslib.GameTheory.dmpHalfCode_isApproxNash`,
  `Cslib.GameTheory.bbmRefineFromZeroSum_polytime`,
  `Cslib.GameTheory.bbmRefineFromZeroSum_isApproxNash`: polynomial-time `MultiTapeTM` certificates
  and soundness.
* `Cslib.GameTheory.BimatrixGame.not_isApproxNash_lt_half_dmpProfile_matchingPennies`,
  `Cslib.GameTheory.BimatrixGame.not_isApproxNash_lt_third_of_pure_matchingPennies`,
  `Cslib.GameTheory.BimatrixGame.not_isApproxNash_lt_dmpGoldenBound_pureSwitch`,
  `Cslib.GameTheory.BimatrixGame.not_isApproxNash_lt_bbmApproxBound_bbmTightGame`,
  `Cslib.GameTheory.BimatrixGame.isApproxNash_bbmApproxBound_bbmTightGame`: sharp lower bounds and
  exact regret attainment on `2 × 2` and `3 × 3` matrix witnesses.

## References

* [H. Bosse, J. Byrka, and E. Markakis, *New algorithms for approximate Nash equilibria in bimatrix
  games*][BosseByrkaMarkakis2010]
* [C. Daskalakis, A. Mehta, and C. H. Papadimitriou, *A Note on Approximate Nash
  Equilibria*][DaskalakisMehtaPapadimitriou2006]
* [C. Daskalakis, A. Mehta, and C. H. Papadimitriou, *Progress in Approximate Nash
  Equilibria*][DaskalakisMehtaPapadimitriou2007]
* [J. Matoušek and B. Gärtner, *Understanding and Using Linear Programming*][MatousekGartner2007]
* [C. H. Papadimitriou, *The Complexity of Finding Nash Equilibria*][Papadimitriou2007]
* [É. Tardos and V. V. Vazirani, *Basic Solution Concepts and Computational
  Issues*][TardosVazirani2007]
-/

public section

namespace Cslib.GameTheory.BimatrixGame

open Finset Matrix

/-! ### Section 1: Milestone constants, regret certificates, and zero-sum `(A - B)` transfer -/

/-- Golden-conjugate approximation threshold `(3 - √5) / 2 ≈ 0.38197` achieved by pure-switch
refinement of an auxiliary zero-sum `(A - B)` equilibrium. -/
@[expose] noncomputable def dmpGoldenBound : ℝ :=
  (3 - Real.sqrt 5) / 2

/-- Exact Bosse–Byrka–Markakis approximation threshold `1 / 2 - 1 / (3 * √6) ≈ 0.36392` achieved by
two-sided refinement of an auxiliary zero-sum `(A - B)` equilibrium. -/
@[expose] noncomputable def bbmApproxBound : ℝ :=
  1 / 2 - 1 / (3 * Real.sqrt 6)

/-- Rational approximation threshold `73 / 200 = 0.365 < 3 / 8 = 0.375` achieved by two-branch
rational `(A - B)` refinement over `ℚ`. -/
@[expose] def bbmRatApproxBound : ℚ :=
  73 / 200

private lemma sqrt5_bounds : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 9 / 4 :=
  ⟨Real.lt_sqrt (by norm_num) |>.2 (by norm_num),
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

private lemma sqrt6_bounds :
    (244 / 100 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < 200 / 81 :=
  ⟨Real.lt_sqrt (by norm_num) |>.2 (by norm_num),
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

private lemma bbmApproxBound_eq_and_inv_sqrt6 :
    1 / Real.sqrt 6 = Real.sqrt 6 / 6 ∧ bbmApproxBound = 1 / 2 - Real.sqrt 6 / 18 := by
  have hs_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hinv : 1 / Real.sqrt 6 = Real.sqrt 6 / 6 := by
    field_simp [hs_pos.ne']
    linarith only [hs_sq]
  refine ⟨hinv, ?_⟩
  dsimp only [bbmApproxBound]
  rw [show 1 / (3 * Real.sqrt 6) = (1 / Real.sqrt 6) / 3 by ring, hinv]
  ring

private lemma rat_mem_Icc_cast {q : ℚ} (hq : q ∈ Set.Icc (0 : ℚ) 1) :
    (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Rat.cast_nonneg.2 hq.1, by exact_mod_cast hq.2⟩

/-- Strict chain of additive approximate Nash milestones:
`0 < 1 / 2 - 1 / (3 * √6) < 73 / 200 < 3 / 8 < (3 - √5) / 2 < 1 / 2`. -/
theorem approxNash_milestone_chain :
    0 < bbmApproxBound ∧
      bbmApproxBound < (bbmRatApproxBound : ℝ) ∧
      (bbmRatApproxBound : ℝ) < 3 / 8 ∧
      (3 / 8 : ℝ) < dmpGoldenBound ∧
      dmpGoldenBound < 1 / 2 := by
  obtain ⟨hs5_lo, hs5_hi⟩ := sqrt5_bounds
  obtain ⟨hs6_lo, hs6_hi⟩ := sqrt6_bounds
  have h3s6 : 0 < 3 * Real.sqrt 6 := by linarith
  dsimp only [bbmApproxBound, bbmRatApproxBound, dmpGoldenBound]
  refine ⟨?_, ?_, by norm_num, by linarith, by linarith⟩
  · have hdiv : 1 / (3 * Real.sqrt 6) < 1 / 2 := by
      rw [div_lt_div_iff₀ h3s6 (by norm_num)]
      linarith
    linarith
  · have hdiv : 27 / 200 < 1 / (3 * Real.sqrt 6) := by
      rw [div_lt_div_iff₀ (by norm_num) h3s6]
      linarith
    cast_linarith [hdiv]

section RegretAndZeroSumDiff

/-- The auxiliary zero-sum difference game `zeroSum (G.A - G.B)` in which player 1 maximizes
`G.A - G.B` and player 2 maximizes `G.B - G.A`. -/
@[expose] def zeroSumDiff {M N : Type*} (G : BimatrixGame M N) : BimatrixGame M N :=
  zeroSum (G.A - G.B)

@[simp]
theorem zeroSumDiff_swap {M N : Type*} (G : BimatrixGame M N) :
    G.swap.zeroSumDiff = G.zeroSumDiff.swap := by
  simp only [zeroSumDiff, swap_zeroSum, swap_A, swap_B, transpose_sub, neg_sub]

variable {M N : Type*} [Fintype M] [Fintype N]

/-- Player 1's maximum pure-deviation regret `max_i (A y)_i - xᵀ A y` in a nonempty game. -/
@[expose] noncomputable def rowRegret [Nonempty M] (G : BimatrixGame M N)
    (x : M → ℝ) (y : N → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => (G.A *ᵥ y) i) - G.payoff₁ x y

/-- Player 2's maximum pure-deviation regret `max_j (xᵀ B)_j - xᵀ B y` in a nonempty game. -/
@[expose] noncomputable def colRegret [Nonempty N] (G : BimatrixGame M N)
    (x : M → ℝ) (y : N → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun j => (x ᵥ* G.B) j) - G.payoff₂ x y

/-- Joint pure-deviation regret certificate `max (rowRegret G x y) (colRegret G x y)`. -/
@[expose] noncomputable def maxRegret [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (x : M → ℝ) (y : N → ℝ) : ℝ :=
  max (G.rowRegret x y) (G.colRegret x y)

/-- A pair `(x, y)` is an `ε`-approximate Nash equilibrium iff both are mixed strategies and
`G.maxRegret x y ≤ ε`. -/
theorem isApproxNash_iff_maxRegret_le [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    {ε : ℝ} {x : M → ℝ} {y : N → ℝ} :
    G.IsApproxNash ε x y ↔ IsMixedStrategy x ∧ IsMixedStrategy y ∧ G.maxRegret x y ≤ ε := by
  rw [isApproxNash_iff_pure, maxRegret, max_le_iff, rowRegret, colRegret, sub_le_iff_le_add',
    sub_le_iff_le_add', Finset.sup'_le_iff, Finset.sup'_le_iff]
  refine ⟨fun ⟨⟨hx, h₁⟩, ⟨hy, h₂⟩⟩ => ⟨hx, hy, fun i _ => h₁ i, fun j _ => h₂ j⟩,
    fun ⟨hx, hy, h₁, h₂⟩ => ⟨⟨hx, fun i => h₁ i (mem_univ i)⟩,
      ⟨hy, fun j => h₂ j (mem_univ j)⟩⟩⟩

@[simp]
theorem rowRegret_swap [Nonempty N] (G : BimatrixGame M N) (y : N → ℝ) (x : M → ℝ) :
    G.swap.rowRegret y x = G.colRegret x y := by
  simp only [rowRegret, colRegret, payoff₁_swap, swap_A, mulVec_transpose]

@[simp]
theorem colRegret_swap [Nonempty M] (G : BimatrixGame M N) (y : N → ℝ) (x : M → ℝ) :
    G.swap.colRegret y x = G.rowRegret x y := by
  rw [← rowRegret_swap, swap_swap]

@[simp]
theorem maxRegret_swap [Nonempty M] [Nonempty N] (G : BimatrixGame M N) (y : N → ℝ) (x : M → ℝ) :
    G.swap.maxRegret y x = G.maxRegret x y := by
  simp only [maxRegret, rowRegret_swap, colRegret_swap, max_comm]

@[simp]
theorem isApproxNash_swap (G : BimatrixGame M N) {ε : ℝ} {x : M → ℝ} {y : N → ℝ} :
    G.swap.IsApproxNash ε y x ↔ G.IsApproxNash ε x y := by
  simp only [isApproxNash_iff_pure, isMixedStrategy_iff, swap_A, swap_B, mulVec_transpose,
    vecMul_transpose, payoff₁_swap, payoff₂_swap, and_comm]

theorem isNash_zeroSumDiff_swap (G : BimatrixGame M N) {x : M → ℝ} {y : N → ℝ} :
    G.swap.zeroSumDiff.IsNash y x ↔ G.zeroSumDiff.IsNash x y := by
  rw [zeroSumDiff_swap, isNash_swap]

/-- **Regret transfer at a zero-sum `(A - B)` equilibrium**: if `(xStar, yStar)` is a Nash
equilibrium of `G.zeroSumDiff`, then player 1's gain from any pure row `i` is bounded by the
increase in player 2's payoff on row `i`, and symmetrically for player 2 on any pure column `j`. -/
theorem zeroSumDiff_regret_transfer {G : BimatrixGame M N} {xStar : M → ℝ} {yStar : N → ℝ}
    (hzs : G.zeroSumDiff.IsNash xStar yStar) :
    (∀ i : M, (G.A *ᵥ yStar) i - G.payoff₁ xStar yStar ≤
        (G.B *ᵥ yStar) i - G.payoff₂ xStar yStar) ∧
      (∀ j : N, (xStar ᵥ* G.B) j - G.payoff₂ xStar yStar ≤
        (xStar ᵥ* G.A) j - G.payoff₁ xStar yStar) := by
  obtain ⟨hx_opt, hy_opt⟩ := isNash_zeroSum_iff_lpOptimal_payoff₁.1 hzs
  have hpay_diff : (zeroSum (G.A - G.B)).payoff₁ xStar yStar =
      G.payoff₁ xStar yStar - G.payoff₂ xStar yStar := by
    rw [payoff₁_eq_dotProduct, G.payoff₁_eq_dotProduct, G.payoff₂_eq_dotProduct, zeroSum_A,
      sub_mulVec, dotProduct_sub, dotProduct_comm yStar, dotProduct_mulVec, dotProduct_mulVec]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hi := hy_opt.isMinimaxFeasible.mulVec_le i
    rw [hpay_diff, sub_mulVec, Pi.sub_apply] at hi
    linarith
  · have hj := hx_opt.isMaximinFeasible.le_vecMul j
    rw [hpay_diff, vecMul_sub, Pi.sub_apply] at hj
    linarith

end RegretAndZeroSumDiff

/-! ### Section 2: Parametric two-sided mixing and `(3 - √5) / 2` and `1 / 2 - 1 / (3 * √6)` -/

section ParametricMixing

/-- Convex combination `(1 - α) • z + α • Pi.single i 1` shifting probability mass `α` onto pure
strategy `i`. -/
@[expose] noncomputable def mixPure {ι : Type*} [DecidableEq ι]
    (α : ℝ) (z : ι → ℝ) (i : ι) : ι → ℝ :=
  (1 - α) • z + α • Pi.single i 1

@[simp]
theorem mixPure_apply {ι : Type*} [DecidableEq ι] (α : ℝ) (z : ι → ℝ) (i k : ι) :
    mixPure α z i k = (1 - α) * z k + α * (Pi.single i (1 : ℝ) : ι → ℝ) k := by
  simp [mixPure]

@[simp]
theorem mixPure_zero {ι : Type*} [DecidableEq ι] (z : ι → ℝ) (i : ι) :
    mixPure 0 z i = z := by
  ext k
  simp [mixPure]

@[simp]
theorem mixPure_one {ι : Type*} [DecidableEq ι] (z : ι → ℝ) (i : ι) :
    mixPure 1 z i = Pi.single i 1 := by
  ext k
  simp [mixPure]

/-- For `z` a mixed strategy and `α ∈ [0, 1]`, `mixPure α z i` is a mixed strategy. -/
theorem isMixedStrategy_mixPure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ℝ} (hz : IsMixedStrategy z) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    IsMixedStrategy (mixPure α z i) :=
  convex_setOf_isMixedStrategy hz (isMixedStrategy_single i) (sub_nonneg.2 hα.2) hα.1
    (sub_add_cancel 1 α)

/-- Mixing `z` with a single pure strategy `i` increases support cardinality by at most `1`. -/
theorem ncard_support_mixPure_le {ι : Type*} [Finite ι] [DecidableEq ι]
    (α : ℝ) (z : ι → ℝ) (i : ι) :
    (Function.support (mixPure α z i)).ncard ≤ (Function.support z).ncard + 1 := by
  have hsub : Function.support (mixPure α z i) ⊆ insert i (Function.support z) := by
    intro k hk
    rw [Function.mem_support, mixPure_apply] at hk
    by_cases hki : k = i
    · exact Set.mem_insert_iff.2 (Or.inl hki)
    · refine Set.mem_insert_iff.2 (Or.inr ?_)
      rw [Function.mem_support]
      intro hzk
      apply hk
      simp [hzk, hki]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le i _)

/-- Adaptive column-mixing weight `δ ∈ [0, 1]` equalizing the row and column regret upper bounds
in Bosse–Byrka–Markakis two-sided refinement. -/
@[expose] noncomputable def bbmAdaptiveDelta (α g₁ d : ℝ) : ℝ :=
  let t := (1 - α) * max 0 d
  let L₂ := t + α * (1 - g₁)
  let L₁₀ := (1 - α) * g₁
  if L₂ ≤ L₁₀ then 0 else (L₂ - L₁₀) / (1 + α - g₁)

private lemma payoff_nonneg_and_le_one {M N : Type*} [Fintype M] [Fintype N]
    {P : Matrix M N ℝ} (hP : ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1)
    {x : M → ℝ} {y : N → ℝ} (hx : IsMixedStrategy x) (hy : IsMixedStrategy y) :
    (∀ i, (P *ᵥ y) i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j, (x ᵥ* P) j ∈ Set.Icc (0 : ℝ) 1) ∧
      (x ⬝ᵥ (P *ᵥ y)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hrow : ∀ i, (P *ᵥ y) i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    refine ⟨?_, ?_⟩
    · exact sum_nonneg fun j _ => mul_nonneg (hP i j).1 (hy.nonneg j)
    · rw [mulVec, dotProduct_comm]
      exact hy.dotProduct_le_of_forall_le fun j => (hP i j).2
  have hcol : ∀ j, (x ᵥ* P) j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
    refine ⟨?_, ?_⟩
    · exact sum_nonneg fun i _ => mul_nonneg (hx.nonneg i) (hP i j).1
    · exact hx.dotProduct_le_of_forall_le fun i => (hP i j).2
  refine ⟨hrow, hcol, ?_, hx.dotProduct_le_of_forall_le fun i => (hrow i).2⟩
  exact sum_nonneg fun i _ => mul_nonneg (hx.nonneg i) (hrow i).1

/-- Payoff and vector-matrix product expansions for two-sided pure-strategy mixing
`(mixPure α xStar i₁, mixPure δ yStar j₂)`. -/
private lemma payoffs_mixPure {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (G : BimatrixGame M N)
    (xStar : M → ℝ) (yStar : N → ℝ) (i₁ : M) (j₂ : N) (α δ : ℝ) :
    let xHat := mixPure α xStar i₁
    let yHat := mixPure δ yStar j₂
    let g₁ := (G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar
    (∀ i : M, (G.A *ᵥ yHat) i = (1 - δ) * (G.A *ᵥ yStar) i + δ * G.A i j₂) ∧
      G.payoff₁ xHat yHat =
        (1 - δ) * (G.payoff₁ xStar yStar + α * g₁) +
          δ * ((1 - α) * (xStar ᵥ* G.A) j₂ + α * G.A i₁ j₂) ∧
      (∀ j : N, (xHat ᵥ* G.B) j = (1 - α) * (xStar ᵥ* G.B) j + α * G.B i₁ j) ∧
      G.payoff₂ xHat yHat =
        (1 - δ) * ((1 - α) * G.payoff₂ xStar yStar + α * (G.B *ᵥ yStar) i₁) +
          δ * (xHat ᵥ* G.B) j₂ := by
  intro xHat yHat g₁
  have hAyHat : ∀ i : M, (G.A *ᵥ yHat) i = (1 - δ) * (G.A *ᵥ yStar) i + δ * G.A i j₂ := fun i => by
    change G.A i ⬝ᵥ ((1 - δ) • yStar + δ • Pi.single j₂ 1) = _
    simp only [dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
    rfl
  have hxHatB : ∀ j : N, (xHat ᵥ* G.B) j = (1 - α) * (xStar ᵥ* G.B) j + α * G.B i₁ j := fun j => by
    simp only [xHat, mixPure, add_vecMul, smul_vecMul, single_vecMul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, one_mul, Matrix.row_apply]
  refine ⟨hAyHat, ?_, hxHatB, ?_⟩
  · rw [payoff₁_eq_dotProduct, show G.A *ᵥ yHat = _ from funext hAyHat]
    simp only [xHat, mixPure, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul,
      one_mul]
    have hlin : xStar ⬝ᵥ (fun i => (1 - δ) * (G.A *ᵥ yStar) i + δ * G.A i j₂) =
        (1 - δ) * G.payoff₁ xStar yStar + δ * (xStar ᵥ* G.A) j₂ := by
      sum_ring [dotProduct, vecMul, mul_add, G.payoff₁_eq_dotProduct]
    rw [hlin]
    dsimp only [g₁]
    ring
  · rw [payoff₂_eq_dotProduct]
    simp only [yHat, mixPure, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul,
      one_mul]
    congr 1
    sum_ring [hxHatB, dotProduct, mulVec, mul_add, G.payoff₂_eq_dotProduct]

/-- Scalar weight bounds for `bbmAdaptiveDelta`: proves `δ ∈ [0, 1]` and equalizes the row and
column regret upper bounds at or below `ε`. -/
private lemma bbmAdaptiveDelta_bounds {α g₁ d ε : ℝ}
    (h1α : 0 ≤ 1 - α) (hg₁_nn : 0 ≤ g₁) (hd_le : d ≤ g₁) (hε_lt_one : ε < 1)
    (hL₁₀ : (1 - α) * g₁ ≤ ε) (hden : 0 < 1 + α - g₁)
    (hquad :
      let t := (1 - α) * max 0 d
      (t + α * (1 - g₁)) * (1 - t) ≤ ε * (1 + α - g₁)) :
    let t := (1 - α) * max 0 d
    let L₂ := t + α * (1 - g₁)
    let L₁₀ := (1 - α) * g₁
    let L₁₁ := 1 - t
    let δ := bbmAdaptiveDelta α g₁ d
    δ ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - δ) * L₁₀ + δ * L₁₁ ≤ ε ∧ (1 - δ) * L₂ ≤ ε := by
  intro t L₂ L₁₀ L₁₁ δ
  have ht_le : t ≤ L₁₀ := mul_le_mul_of_nonneg_left (max_le hg₁_nn hd_le) h1α
  have hL₁₁_pos : 0 < L₁₁ := by
    dsimp only [L₁₁]
    linarith
  have hsum_eq : L₁₁ + L₂ - L₁₀ = 1 + α - g₁ := by
    dsimp only [L₁₁, L₂, L₁₀]
    ring
  dsimp only [δ, bbmAdaptiveDelta]
  change (if L₂ ≤ L₁₀ then (0 : ℝ) else (L₂ - L₁₀) / (1 + α - g₁)) ∈ Set.Icc 0 1 ∧
    (1 - (if L₂ ≤ L₁₀ then (0 : ℝ) else (L₂ - L₁₀) / (1 + α - g₁))) * L₁₀ +
      (if L₂ ≤ L₁₀ then (0 : ℝ) else (L₂ - L₁₀) / (1 + α - g₁)) * L₁₁ ≤ ε ∧
    (1 - (if L₂ ≤ L₁₀ then (0 : ℝ) else (L₂ - L₁₀) / (1 + α - g₁))) * L₂ ≤ ε
  split_ifs with hle
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    exact ⟨⟨le_rfl, zero_le_one⟩, hL₁₀, hle.trans hL₁₀⟩
  · have h1sub : 1 - (L₂ - L₁₀) / (1 + α - g₁) = L₁₁ / (1 + α - g₁) := by
      rw [one_sub_div hden.ne']
      congr 1
      linarith
    have hcomb₁ : (1 - (L₂ - L₁₀) / (1 + α - g₁)) * L₁₀ +
        (L₂ - L₁₀) / (1 + α - g₁) * L₁₁ = (L₂ * L₁₁) / (1 + α - g₁) := by
      rw [h1sub]
      field_simp [hden.ne']
      ring
    have hcomb₂ : (1 - (L₂ - L₁₀) / (1 + α - g₁)) * L₂ = (L₂ * L₁₁) / (1 + α - g₁) := by
      rw [h1sub]
      ring
    have hle_div : (L₂ * L₁₁) / (1 + α - g₁) ≤ ε := (div_le_iff₀ hden).2 hquad
    rw [hcomb₁, hcomb₂]
    exact ⟨⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩, hle_div, hle_div⟩

/-- **Master parametric BBM two-sided mixing lemma**: let `(xStar, yStar)` be a Nash equilibrium of
`G.zeroSumDiff` on a `[0, 1]`-normalized game `G`, let `i₁` maximize `G.A *ᵥ yStar` with regret
`g₁` dominating player 2's column regret, let `α ∈ [0, 1]`, and let `j₂` maximize
`(mixPure α xStar i₁) ᵥ* G.B`. Whenever `(1 - α) * g₁ ≤ ε`, `0 < 1 + α - g₁`, and
`(t + α * (1 - g₁)) * (1 - t) ≤ ε * (1 + α - g₁)` for `t = (1 - α) * max 0 d`, the profile
`(mixPure α xStar i₁, mixPure (bbmAdaptiveDelta α g₁ d) yStar j₂)` is an `ε`-approximate Nash
equilibrium of `G`. -/
theorem isApproxNash_mixPure_of_zeroSumDiff {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1)
    {xStar : M → ℝ} {yStar : N → ℝ} (hzs : G.zeroSumDiff.IsNash xStar yStar)
    {i₁ : M} (hi₁ : ∀ i : M, (G.A *ᵥ yStar) i ≤ (G.A *ᵥ yStar) i₁)
    (hg₂_le : ∀ j : N, (xStar ᵥ* G.B) j - G.payoff₂ xStar yStar ≤
      (G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {j₂ : N} (hj₂ : ∀ j : N, (mixPure α xStar i₁ ᵥ* G.B) j ≤ (mixPure α xStar i₁ ᵥ* G.B) j₂)
    {ε : ℝ} (hε_lt_one : ε < 1)
    (hL₁₀ : (1 - α) * ((G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar) ≤ ε)
    (hden : 0 < 1 + α - ((G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar))
    (hquad :
      let g₁ := (G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar
      let t := (1 - α) * max 0 ((xStar ᵥ* G.B) j₂ - G.payoff₂ xStar yStar)
      (t + α * (1 - g₁)) * (1 - t) ≤ ε * (1 + α - g₁)) :
    G.IsApproxNash ε (mixPure α xStar i₁)
      (mixPure (bbmAdaptiveDelta α ((G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar)
        ((xStar ᵥ* G.B) j₂ - G.payoff₂ xStar yStar)) yStar j₂) := by
  have hxStar : IsMixedStrategy xStar := (isNash_iff.1 hzs).1.isMixedStrategy
  have hyStar : IsMixedStrategy yStar := (isNash_iff.1 hzs).2.isMixedStrategy
  obtain ⟨_, hxA_bd, hu₁_dot_bd⟩ := payoff_nonneg_and_le_one hA hxStar hyStar
  obtain ⟨_, _, hu₂_dot_bd⟩ := payoff_nonneg_and_le_one hB hxStar hyStar
  obtain ⟨htrans₁, htrans₂⟩ := zeroSumDiff_regret_transfer hzs
  set u₁ : ℝ := G.payoff₁ xStar yStar
  set u₂ : ℝ := G.payoff₂ xStar yStar
  have hu₁_eq : u₁ = xStar ⬝ᵥ (G.A *ᵥ yStar) := G.payoff₁_eq_dotProduct xStar yStar
  have hu₂_bd : u₂ ∈ Set.Icc (0 : ℝ) 1 := by
    have hu₂_eq : u₂ = xStar ⬝ᵥ (G.B *ᵥ yStar) := by
      change G.payoff₂ xStar yStar = _
      rw [G.payoff₂_eq_dotProduct, dotProduct_comm, dotProduct_mulVec]
    exact hu₂_eq ▸ hu₂_dot_bd
  set g₁ : ℝ := (G.A *ᵥ yStar) i₁ - u₁
  set d : ℝ := (xStar ᵥ* G.B) j₂ - u₂
  set t : ℝ := (1 - α) * max 0 d
  set δ : ℝ := bbmAdaptiveDelta α g₁ d
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  have hg₁_nonneg : 0 ≤ g₁ := sub_nonneg.2 (hu₁_eq ▸ hxStar.dotProduct_le_of_forall_le hi₁)
  obtain ⟨hδ_mem, hbound₁, hbound₂⟩ :=
    bbmAdaptiveDelta_bounds h1α hg₁_nonneg (hg₂_le j₂) hε_lt_one hL₁₀ hden hquad
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.2 hδ_mem.2
  obtain ⟨hAyHat, hpay₁, hxHatB, hpay₂⟩ := payoffs_mixPure G xStar yStar i₁ j₂ α δ
  have hxA_j₂ : max 0 d ≤ (xStar ᵥ* G.A) j₂ :=
    max_le (hxA_bd j₂).1 (by linarith [htrans₂ j₂, (hu₁_eq ▸ hu₁_dot_bd).1])
  refine isApproxNash_iff_pure.2
    ⟨⟨isMixedStrategy_mixPure hxStar hα i₁, fun i => ?_⟩,
     ⟨isMixedStrategy_mixPure hyStar hδ_mem j₂, fun j => ?_⟩⟩
  · have hi_ub : (G.A *ᵥ mixPure δ yStar j₂) i ≤ (1 - δ) * (u₁ + g₁) + δ := by
      rw [hAyHat i]
      have hm1 := mul_le_mul_of_nonneg_left (show (G.A *ᵥ yStar) i ≤ u₁ + g₁ by
        dsimp only [g₁]
        linarith [hi₁ i]) h1δ
      have hm2 := mul_le_mul_of_nonneg_left (hA i j₂).2 hδ_mem.1
      linarith
    have hpay₁_lb : (1 - δ) * (u₁ + α * g₁) + δ * t ≤
        G.payoff₁ (mixPure α xStar i₁) (mixPure δ yStar j₂) := by
      rw [hpay₁]
      have hm1 := mul_le_mul_of_nonneg_left hxA_j₂ h1α
      have hm2 := mul_nonneg hα.1 (hA i₁ j₂).1
      have hm3 := mul_le_mul_of_nonneg_left
        (show t ≤ (1 - α) * (xStar ᵥ* G.A) j₂ + α * G.A i₁ j₂ by
          dsimp only [t]
          linarith) hδ_mem.1
      linarith
    linarith [hbound₁]
  · have hgap_le : (mixPure α xStar i₁ ᵥ* G.B) j₂ - ((1 - α) * u₂ + α * (G.B *ᵥ yStar) i₁) ≤
        t + α * (1 - g₁) := by
      rw [hxHatB j₂]
      have hm1 := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) d) h1α
      have hm2 := mul_le_mul_of_nonneg_left
        (show G.B i₁ j₂ - (G.B *ᵥ yStar) i₁ ≤ 1 - g₁ by
          linarith [(hB i₁ j₂).2, htrans₁ i₁, hu₂_bd.1]) hα.1
      dsimp only [t, d]
      linarith
    have hprod_le := mul_le_mul_of_nonneg_left hgap_le h1δ
    linarith [hj₂ j, hpay₂, hbound₂]

private lemma dmpGolden_sq_eq : dmpGoldenBound * (2 - dmpGoldenBound) = 1 - dmpGoldenBound := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp only [dmpGoldenBound]
  linear_combination -hs5 / 4

/-- Core scalar schedule check for pure-switch `(3 - √5) / 2`. -/
private lemma dmpGolden_schedule_bound {g₁ : ℝ} (hg_lo : dmpGoldenBound < g₁) :
    (0 + 1 * (1 - g₁)) * (1 - 0) ≤ dmpGoldenBound * (1 + 1 - g₁) := by
  have h1 : dmpGoldenBound < 1 := approxNash_milestone_chain.2.2.2.2.trans (by norm_num)
  have hid : dmpGoldenBound * (1 + 1 - g₁) - (0 + 1 * (1 - g₁)) * (1 - 0) =
      (1 - dmpGoldenBound) * (g₁ - dmpGoldenBound) +
        (dmpGoldenBound * (2 - dmpGoldenBound) - (1 - dmpGoldenBound)) := by ring
  linarith only [hid, mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 hg_lo.le), dmpGolden_sq_eq]

/-- Non-capped linear branch (`α = 1 - 3 * √6 / 2 + 8 * g₁ < 1`) of the Bosse–Byrka–Markakis
quartic sum-of-squares bound around `g₁ = 1 / √6`. -/
private lemma bbm_schedule_active_bound {g₁ : ℝ}
    (hg_lo : bbmApproxBound < g₁) (hcap : 1 - 3 * Real.sqrt 6 / 2 + 8 * g₁ < 1) :
    let α := 1 - 3 * Real.sqrt 6 / 2 + 8 * g₁
    0 ≤ α ∧ (1 - α) * g₁ ≤ bbmApproxBound ∧ 0 < 1 + α - g₁ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) ((1 - α) * g₁),
        (t + α * (1 - g₁)) * (1 - t) ≤ bbmApproxBound * (1 + α - g₁) := by
  set s : ℝ := Real.sqrt 6
  have hs_sq : s ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  obtain ⟨hs_lo, hs_hi⟩ := sqrt6_bounds
  have heps_eq : bbmApproxBound = 1 / 2 - s / 18 := bbmApproxBound_eq_and_inv_sqrt6.2
  set α : ℝ := 1 - 3 * s / 2 + 8 * g₁
  have hα_pos : 0 < α := by
    dsimp only [α, s] at *
    linarith [heps_eq]
  have hL₁₀_le : (1 - α) * g₁ ≤ bbmApproxBound := by
    rw [heps_eq]
    set v : ℝ := g₁ - (1 / 2 - s / 18)
    have hid : (1 / 2 - s / 18) - (1 - α) * g₁ =
        8 * v ^ 2 + (8 - 43 / 18 * s) * v + (85 / 27 - 5 / 4 * s) := by
      dsimp only [α, v]
      linear_combination (35 / 324) * hs_sq
    linarith only [hid, mul_pos (by linarith only [hs_hi] : 0 < 8 - 43 / 18 * s)
      (show 0 < v from (by linarith only [hg_lo, heps_eq] : 0 < g₁ - (1 / 2 - s / 18))),
      sq_nonneg v, hs_hi]
  have hden_pos : 0 < 1 + α - g₁ := by
    dsimp only [α, s] at *
    linarith [hα_pos]
  refine ⟨hα_pos.le, hL₁₀_le, hden_pos, fun t ht => ?_⟩
  set tmax : ℝ := (1 - α) * g₁
  have hmono : (t + α * (1 - g₁)) * (1 - t) ≤ (tmax + α * (1 - g₁)) * (1 - tmax) := by
    have hdiff : (tmax + α * (1 - g₁)) * (1 - tmax) - (t + α * (1 - g₁)) * (1 - t) =
        (tmax - t) * (1 - α * (1 - g₁) - tmax - t) := by ring
    have h1 : 1 - α * (1 - g₁) - 2 * tmax = (1 - 2 * g₁) + α * (3 * g₁ - 1) := by
      dsimp only [tmax]
      ring
    have h3g : 0 < 3 * g₁ - 1 := by
      dsimp only [s] at *
      linarith [heps_eq, hs_hi]
    have h12g : 0 < 1 - 2 * g₁ := by
      dsimp only [α, s] at *
      linarith [hcap, hs_hi]
    have hprod : 0 ≤ α * (3 * g₁ - 1) := mul_nonneg hα_pos.le h3g.le
    linarith only [hdiff, mul_nonneg (sub_nonneg.2 ht.2)
      (by linarith only [h1, h12g, hprod, ht.2] : 0 ≤ 1 - α * (1 - g₁) - tmax - t)]
  refine hmono.trans ?_
  set u : ℝ := g₁ - s / 6
  have hg_u : g₁ = s / 6 + u := by
    dsimp only [u]
    ring
  have hα_u : α = 1 - s / 6 + 8 * u := by
    dsimp only [α]
    rw [hg_u]
    ring
  have hsos : bbmApproxBound * (1 + α - g₁) - (tmax + α * (1 - g₁)) * (1 - tmax) =
      u ^ 2 * (128 * u ^ 2 + (-56 + 112 / 3 * s) * u + (19 - 11 / 2 * s)) := by
    dsimp only [tmax]
    rw [heps_eq, hα_u, hg_u]
    linear_combination ((22 * u ^ 2 + 7 * u) / 12 + (-1 - 14 * u) / 108 * s +
      1 / 648 * s ^ 2) * hs_sq
  have hcomp : 128 * u ^ 2 + (-56 + 112 / 3 * s) * u + (19 - 11 / 2 * s) =
      128 * (u + (-56 + 112 / 3 * s) / 256) ^ 2 +
        (19 - 11 / 2 * s - (-56 + 112 / 3 * s) ^ 2 / 512) := by ring
  have hconst_pos : 0 < 19 - 11 / 2 * s - (-56 + 112 / 3 * s) ^ 2 / 512 := by
    have hid : 19 - 11 / 2 * s - (-56 + 112 / 3 * s) ^ 2 / 512 = 8 / 3 * s - 83 / 24 := by
      linear_combination -(49 / 18) * hs_sq
    linarith only [hid, hs_lo]
  have hquad_nn : 0 ≤ 128 * u ^ 2 + (-56 + 112 / 3 * s) * u + (19 - 11 / 2 * s) := by
    rw [hcomp]
    positivity
  have hprod_nn : 0 ≤ u ^ 2 * (128 * u ^ 2 + (-56 + 112 / 3 * s) * u + (19 - 11 / 2 * s)) :=
    mul_nonneg (sq_nonneg u) hquad_nn
  linarith [hsos]

/-- Core scalar schedule check for Bosse–Byrka–Markakis `1 / 2 - 1 / (3 * √6)`. -/
private lemma bbm_schedule_bound {g₁ : ℝ}
    (hg_lo : bbmApproxBound < g₁) (hg_hi : g₁ ≤ 1) :
    let α := min 1 (1 - 3 * Real.sqrt 6 / 2 + 8 * g₁)
    α ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 - α) * g₁ ≤ bbmApproxBound ∧
      0 < 1 + α - g₁ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) ((1 - α) * g₁),
        (t + α * (1 - g₁)) * (1 - t) ≤ bbmApproxBound * (1 + α - g₁) := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt6_bounds
  have heps_eq := bbmApproxBound_eq_and_inv_sqrt6.2
  by_cases hcap : 1 ≤ 1 - 3 * Real.sqrt 6 / 2 + 8 * g₁
  · have hα_eq : min 1 (1 - 3 * Real.sqrt 6 / 2 + 8 * g₁) = 1 := min_eq_left hcap
    refine ⟨⟨hα_eq.symm ▸ zero_le_one, min_le_left _ _⟩, ?_, ?_, fun t ht => ?_⟩
    · rw [hα_eq, sub_self, zero_mul]
      exact approxNash_milestone_chain.1.le
    · rw [hα_eq]
      linarith
    · have ht0 : t = 0 := le_antisymm (by simpa [hα_eq] using ht.2) ht.1
      rw [ht0, hα_eq, heps_eq]
      have hid : (1 / 2 + Real.sqrt 6 / 18) * (3 * Real.sqrt 6 / 16) - Real.sqrt 6 / 9 =
          1 / 16 - 5 / 288 * Real.sqrt 6 := by
        linear_combination (1 / 96) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
      linarith only [mul_le_mul_of_nonneg_left (by linarith only [hcap] : 3 * Real.sqrt 6 / 16 ≤ g₁)
        (by linarith only [hs_lo] : 0 ≤ 1 / 2 + Real.sqrt 6 / 18), hid, hs_hi]
  · push Not at hcap
    have hα_eq : min 1 (1 - 3 * Real.sqrt 6 / 2 + 8 * g₁) = 1 - 3 * Real.sqrt 6 / 2 + 8 * g₁ :=
      min_eq_right hcap.le
    obtain ⟨hα_nn, hL₁₀, hden, hquad⟩ := bbm_schedule_active_bound hg_lo hcap
    simpa only [hα_eq] using ⟨⟨hα_nn, hcap.le⟩, hL₁₀, hden, hquad⟩

/-- Core scalar schedule check for the two-branch rational bound `73 / 200 = 0.365 < 3 / 8`. -/
private lemma ratBound_schedule_bound {g₁ : ℝ}
    (hg_lo : (bbmRatApproxBound : ℝ) < g₁) (hg_hi : g₁ ≤ 1) :
    let α : ℝ := if g₁ ≤ 9 / 20 then 3 / 5 else 1
    α ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 - α) * g₁ ≤ (bbmRatApproxBound : ℝ) ∧
      0 < 1 + α - g₁ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) ((1 - α) * g₁),
        (t + α * (1 - g₁)) * (1 - t) ≤ (bbmRatApproxBound : ℝ) * (1 + α - g₁) := by
  have hb : (bbmRatApproxBound : ℝ) = 73 / 200 := by norm_num [bbmRatApproxBound]
  by_cases hle : g₁ ≤ 9 / 20
  · simp only [hle, ↓reduceIte, hb]
    refine ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith, fun t ht => ?_⟩
    have hmono : (t + 3 / 5 * (1 - g₁)) * (1 - t) ≤
        ((1 - 3 / 5) * g₁ + 3 / 5 * (1 - g₁)) * (1 - (1 - 3 / 5) * g₁) := by
      have hdiff : ((1 - 3 / 5) * g₁ + 3 / 5 * (1 - g₁)) * (1 - (1 - 3 / 5) * g₁) -
          (t + 3 / 5 * (1 - g₁)) * (1 - t) =
          ((2 / 5) * g₁ - t) * (2 / 5 + 1 / 5 * g₁ - t) := by ring
      have ht_hi : t ≤ 2 / 5 * g₁ := by linarith [ht.2]
      linarith only [hdiff, mul_nonneg (sub_nonneg.2 ht_hi)
        (by linarith only [ht_hi, hle] : 0 ≤ 2 / 5 + 1 / 5 * g₁ - t)]
    refine hmono.trans ?_
    nlinarith only [hg_lo, hle, hb]
  · push Not at hle
    simp only [not_le.2 hle, ↓reduceIte, hb]
    refine ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by linarith, fun t ht => ?_⟩
    have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
    rw [ht0]
    linarith only [hle]

/-- Oriented helper when `colRegret ≤ rowRegret` and `ε < rowRegret`. -/
private theorem exists_mixPure_isApproxNash_of_col_le {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1)
    {xStar : M → ℝ} {yStar : N → ℝ} (hzs : G.zeroSumDiff.IsNash xStar yStar)
    (hle : G.colRegret xStar yStar ≤ G.rowRegret xStar yStar)
    {ε : ℝ} (hε_lt_one : ε < 1) (hgt : ε < G.rowRegret xStar yStar) (αFn : ℝ → ℝ)
    (hsched : ∀ {g₁ : ℝ}, ε < g₁ → g₁ ≤ 1 →
      αFn g₁ ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - αFn g₁) * g₁ ≤ ε ∧
        0 < 1 + αFn g₁ - g₁ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ((1 - αFn g₁) * g₁),
          (t + αFn g₁ * (1 - g₁)) * (1 - t) ≤ ε * (1 + αFn g₁ - g₁)) :
    ∃ (x : M → ℝ) (y : N → ℝ),
      (Function.support x).ncard ≤ (Function.support xStar).ncard + 1 ∧
        (Function.support y).ncard ≤ (Function.support yStar).ncard + 1 ∧
        G.IsApproxNash ε x y := by
  classical
  have hxS : IsMixedStrategy xStar := (isNash_iff.1 hzs).1.isMixedStrategy
  have hyS : IsMixedStrategy yStar := (isNash_iff.1 hzs).2.isMixedStrategy
  obtain ⟨i₁, -, hi₁⟩ := univ.exists_max_image (fun i => (G.A *ᵥ yStar) i) univ_nonempty
  have hsup_eq : univ.sup' univ_nonempty (fun i => (G.A *ᵥ yStar) i) = (G.A *ᵥ yStar) i₁ :=
    le_antisymm (Finset.sup'_le _ _ fun i _ => hi₁ i (mem_univ i))
      (Finset.le_sup' (fun i => (G.A *ᵥ yStar) i) (mem_univ i₁))
  have hrow_eq : G.rowRegret xStar yStar = (G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar := by
    rw [rowRegret, hsup_eq]
  set g₁ : ℝ := (G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar
  have hg₁_gt : ε < g₁ := hrow_eq ▸ hgt
  obtain ⟨hAy_bd, _, hu₁_dot_bd⟩ := payoff_nonneg_and_le_one hA hxS hyS
  have hu₁_nn : 0 ≤ G.payoff₁ xStar yStar := G.payoff₁_eq_dotProduct xStar yStar ▸ hu₁_dot_bd.1
  have hg₁_le_one : g₁ ≤ 1 := by
    dsimp only [g₁]
    linarith [(hAy_bd i₁).2, hu₁_nn]
  obtain ⟨hα_mem, hL₁₀, hden, hquad_all⟩ := hsched hg₁_gt hg₁_le_one
  obtain ⟨j₂, -, hj₂⟩ :=
    univ.exists_max_image (fun j => (mixPure (αFn g₁) xStar i₁ ᵥ* G.B) j) univ_nonempty
  have hg₂_le : ∀ j : N, (xStar ᵥ* G.B) j - G.payoff₂ xStar yStar ≤ g₁ := fun j => by
    have hj_sup : (xStar ᵥ* G.B) j ≤ univ.sup' univ_nonempty (fun j' => (xStar ᵥ* G.B) j') :=
      Finset.le_sup' (fun j' => (xStar ᵥ* G.B) j') (mem_univ j)
    have hcol_def : G.colRegret xStar yStar =
        univ.sup' univ_nonempty (fun j' => (xStar ᵥ* G.B) j') - G.payoff₂ xStar yStar := rfl
    linarith [hle, hrow_eq, hcol_def]
  set d : ℝ := (xStar ᵥ* G.B) j₂ - G.payoff₂ xStar yStar
  have hg₁_nn : 0 ≤ g₁ := by
    dsimp only [g₁]
    rw [G.payoff₁_eq_dotProduct]
    exact sub_nonneg.2 (hxS.dotProduct_le_of_forall_le fun i => hi₁ i (mem_univ i))
  have ht_mem : (1 - αFn g₁) * max 0 d ∈ Set.Icc (0 : ℝ) ((1 - αFn g₁) * g₁) :=
    ⟨mul_nonneg (sub_nonneg.2 hα_mem.2) (le_max_left 0 d),
      mul_le_mul_of_nonneg_left (max_le hg₁_nn (hg₂_le j₂)) (sub_nonneg.2 hα_mem.2)⟩
  exact ⟨mixPure (αFn g₁) xStar i₁, mixPure (bbmAdaptiveDelta (αFn g₁) g₁ d) yStar j₂,
    ncard_support_mixPure_le _ _ _, ncard_support_mixPure_le _ _ _,
    G.isApproxNash_mixPure_of_zeroSumDiff hA hB hzs (fun i => hi₁ i (mem_univ i)) hg₂_le
      hα_mem (fun j => hj₂ j (mem_univ j)) hε_lt_one hL₁₀ hden (hquad_all _ ht_mem)⟩

/-- Unified helper lifting any valid scalar `α`-schedule to arbitrary `[0, 1]`-normalized games via
player symmetry `G.swap`. -/
private theorem exists_mixPure_isApproxNash_of_schedule {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1)
    {xStar : M → ℝ} {yStar : N → ℝ} (hzs : G.zeroSumDiff.IsNash xStar yStar)
    {ε : ℝ} (hε_lt_one : ε < 1) (αFn : ℝ → ℝ)
    (hsched : ∀ {g₁ : ℝ}, ε < g₁ → g₁ ≤ 1 →
      αFn g₁ ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - αFn g₁) * g₁ ≤ ε ∧
        0 < 1 + αFn g₁ - g₁ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ((1 - αFn g₁) * g₁),
          (t + αFn g₁ * (1 - g₁)) * (1 - t) ≤ ε * (1 + αFn g₁ - g₁)) :
    ∃ (x : M → ℝ) (y : N → ℝ),
      (Function.support x).ncard ≤ (Function.support xStar).ncard + 1 ∧
        (Function.support y).ncard ≤ (Function.support yStar).ncard + 1 ∧
        G.IsApproxNash ε x y := by
  have hxStar : IsMixedStrategy xStar := (isNash_iff.1 hzs).1.isMixedStrategy
  have hyStar : IsMixedStrategy yStar := (isNash_iff.1 hzs).2.isMixedStrategy
  by_cases hreg_le : G.maxRegret xStar yStar ≤ ε
  · exact ⟨xStar, yStar, Nat.le_succ _, Nat.le_succ _,
      (G.isApproxNash_iff_maxRegret_le).2 ⟨hxStar, hyStar, hreg_le⟩⟩
  push Not at hreg_le
  by_cases hcmp : G.colRegret xStar yStar ≤ G.rowRegret xStar yStar
  · have hgt : ε < G.rowRegret xStar yStar := by
      rwa [maxRegret, max_eq_left hcmp] at hreg_le
    exact exists_mixPure_isApproxNash_of_col_le G hA hB hzs hcmp hε_lt_one hgt αFn hsched
  · push Not at hcmp
    have hgt : ε < G.swap.rowRegret yStar xStar := by
      rw [rowRegret_swap]
      rwa [maxRegret, max_eq_right hcmp.le] at hreg_le
    have hcmp' : G.swap.colRegret yStar xStar ≤ G.swap.rowRegret yStar xStar := by
      simp only [colRegret_swap, rowRegret_swap]
      exact hcmp.le
    obtain ⟨y, x, hy_supp, hx_supp, hswap_nash⟩ :=
      exists_mixPure_isApproxNash_of_col_le G.swap
        (fun j i => by simpa only [swap_A, transpose_apply] using hB i j)
        (fun j i => by simpa only [swap_B, transpose_apply] using hA i j)
        ((isNash_zeroSumDiff_swap G).2 hzs) hcmp' hε_lt_one hgt αFn hsched
    exact ⟨x, y, hx_supp, hy_supp, (isApproxNash_swap G).1 hswap_nash⟩

/-- **Pure-switch `(3 - √5) / 2` zero-sum refinement theorem** ([BosseByrkaMarkakis2010,
Theorem 1], matching the additive bound of [DaskalakisMehtaPapadimitriou2007]): from any Nash
equilibrium `(xStar, yStar)` of `G.zeroSumDiff` on a `[0, 1]`-normalized nonempty bimatrix game,
pure-switch mixing yields a `((3 - √5) / 2)`-approximate Nash equilibrium adding at most one pure
strategy to each player's support. -/
theorem isApproxNash_dmpGolden_of_zeroSumDiff {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1)
    {xStar : M → ℝ} {yStar : N → ℝ} (hzs : G.zeroSumDiff.IsNash xStar yStar) :
    ∃ (x : M → ℝ) (y : N → ℝ),
      (Function.support x).ncard ≤ (Function.support xStar).ncard + 1 ∧
        (Function.support y).ncard ≤ (Function.support yStar).ncard + 1 ∧
        G.IsApproxNash dmpGoldenBound x y := by
  have hdmp_pos : 0 < dmpGoldenBound := by linarith [approxNash_milestone_chain]
  have hdmp_lt_one : dmpGoldenBound < 1 := by linarith [approxNash_milestone_chain]
  refine exists_mixPure_isApproxNash_of_schedule G hA hB hzs hdmp_lt_one (fun _ => 1)
    fun {g₁} hg_lo hg_hi => ⟨⟨zero_le_one, le_rfl⟩, by simp [hdmp_pos.le], by linarith,
      fun t ht => ?_⟩
  have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
  rw [ht0]
  exact dmpGolden_schedule_bound hg_lo

/-- **Unconditional `(3 - √5) / 2`-approximate Nash existence** ([BosseByrkaMarkakis2010,
Theorem 1]; [DaskalakisMehtaPapadimitriou2007]) with support growth `≤ 1` over an auxiliary
zero-sum equilibrium. -/
theorem exists_dmpGolden_isApproxNash {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (xStar : M → ℝ) (yStar : N → ℝ) (x : M → ℝ) (y : N → ℝ),
      G.zeroSumDiff.IsNash xStar yStar ∧
        (Function.support x).ncard ≤ (Function.support xStar).ncard + 1 ∧
        (Function.support y).ncard ≤ (Function.support yStar).ncard + 1 ∧
        G.IsApproxNash dmpGoldenBound x y := by
  obtain ⟨xStar, yStar, _, hx_opt, hy_opt⟩ :=
    exists_isMaximinOptimal_and_isMinimaxOptimal (G.A - G.B)
  have hzs : G.zeroSumDiff.IsNash xStar yStar := isNash_zeroSum_of_lpOptimal hx_opt hy_opt
  obtain ⟨x, y, hx_s, hy_s, hnash⟩ := G.isApproxNash_dmpGolden_of_zeroSumDiff hA hB hzs
  exact ⟨xStar, yStar, x, y, hzs, hx_s, hy_s, hnash⟩

/-- **Bosse–Byrka–Markakis `1 / 2 - 1 / (3 * √6)` (`< 3 / 8`) zero-sum refinement theorem**
([BosseByrkaMarkakis2010, Theorem 2]): from any Nash equilibrium `(xStar, yStar)` of `G.zeroSumDiff`
on a `[0, 1]`-normalized nonempty bimatrix game, two-sided mixing produces a
`bbmApproxBound`-approximate Nash equilibrium (strictly beating `3 / 8 = 0.375` and
`(3 - √5) / 2 ≈ 0.38197`) while adding at most one pure strategy to each player's support. -/
theorem isApproxNash_bbm_of_zeroSumDiff {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1)
    {xStar : M → ℝ} {yStar : N → ℝ} (hzs : G.zeroSumDiff.IsNash xStar yStar) :
    ∃ (x : M → ℝ) (y : N → ℝ),
      (Function.support x).ncard ≤ (Function.support xStar).ncard + 1 ∧
        (Function.support y).ncard ≤ (Function.support yStar).ncard + 1 ∧
        G.IsApproxNash bbmApproxBound x y := by
  have hlt_one : bbmApproxBound < 1 := by linarith [approxNash_milestone_chain]
  exact exists_mixPure_isApproxNash_of_schedule G hA hB hzs hlt_one
    (fun g₁ => min 1 (1 - 3 * Real.sqrt 6 / 2 + 8 * g₁))
    fun hg_lo hg_hi => bbm_schedule_bound hg_lo hg_hi

/-- **Unconditional Bosse–Byrka–Markakis `1 / 2 - 1 / (3 * √6)` (`< 3 / 8`) approximate Nash
existence** ([BosseByrkaMarkakis2010, Theorem 2]): every nonempty finite `[0, 1]`-normalized
bimatrix game admits a `(1 / 2 - 1 / (3 * √6))`-approximate Nash equilibrium obtained by adding at
most one pure strategy to each support of an auxiliary zero-sum `(A - B)` equilibrium. -/
theorem exists_bbm_isApproxNash {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (xStar : M → ℝ) (yStar : N → ℝ) (x : M → ℝ) (y : N → ℝ),
      G.zeroSumDiff.IsNash xStar yStar ∧
        (Function.support x).ncard ≤ (Function.support xStar).ncard + 1 ∧
        (Function.support y).ncard ≤ (Function.support yStar).ncard + 1 ∧
        G.IsApproxNash bbmApproxBound x y := by
  obtain ⟨xStar, yStar, _, hx_opt, hy_opt⟩ :=
    exists_isMaximinOptimal_and_isMinimaxOptimal (G.A - G.B)
  have hzs : G.zeroSumDiff.IsNash xStar yStar := isNash_zeroSum_of_lpOptimal hx_opt hy_opt
  obtain ⟨x, y, hx_s, hy_s, hnash⟩ := G.isApproxNash_bbm_of_zeroSumDiff hA hB hzs
  exact ⟨xStar, yStar, x, y, hzs, hx_s, hy_s, hnash⟩

/-- **Rational `(73 / 200)` (`< 3 / 8`) zero-sum refinement theorem** (rational-arithmetic variant
of [BosseByrkaMarkakis2010, Algorithm 2]): using only the two-constant rational schedule
`α ∈ {3 / 5, 1}`, any Nash equilibrium `(xStar, yStar)` of `G.zeroSumDiff` refines to a
`(73 / 200)`-approximate (and hence `(3 / 8)`-approximate) Nash equilibrium. -/
theorem isApproxNash_ratBound_of_zeroSumDiff {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1)
    {xStar : M → ℝ} {yStar : N → ℝ} (hzs : G.zeroSumDiff.IsNash xStar yStar) :
    ∃ (x : M → ℝ) (y : N → ℝ),
      (Function.support x).ncard ≤ (Function.support xStar).ncard + 1 ∧
        (Function.support y).ncard ≤ (Function.support yStar).ncard + 1 ∧
        G.IsApproxNash (bbmRatApproxBound : ℝ) x y := by
  have hlt_one : (bbmRatApproxBound : ℝ) < 1 := by norm_num [bbmRatApproxBound]
  exact exists_mixPure_isApproxNash_of_schedule G hA hB hzs hlt_one
    (fun g₁ => if g₁ ≤ 9 / 20 then 3 / 5 else 1)
    fun hg_lo hg_hi => ratBound_schedule_bound hg_lo hg_hi

end ParametricMixing

/-! ### Section 3: Executable rational `(73 / 200)` (`< 3 / 8`) solver via `Simplex.solveGame` -/

section RationalSimplexSolver

/-- Select the smallest index in `Fin m` maximizing `f : Fin m → ℚ`. -/
@[expose] def argmaxFinRat {m : ℕ} [NeZero m] (f : Fin m → ℚ) : Fin m :=
  let idx := ((List.range m).find? fun k =>
    (List.range m).all fun k' =>
      if hk : k < m then
        if hk' : k' < m then decide (f ⟨k', hk'⟩ ≤ f ⟨k, hk⟩) else true
      else false).getD 0
  if h : idx < m then ⟨idx, h⟩ else ⟨0, NeZero.pos m⟩

/-- Generic argmax specification for scanning `List.range m` for the first maximizer of
`f : ℕ → ℚ`. -/
private lemma find?_argmax_nat_spec {m : ℕ} (hm : 0 < m) (f : ℕ → ℚ) :
    let idx := ((List.range m).find? fun k =>
      (List.range m).all fun k' => decide (f k' ≤ f k)).getD 0
    idx < m ∧ ∀ k < m, f k ≤ f idx := by
  let pred : ℕ → Bool := fun k => (List.range m).all fun k' => decide (f k' ≤ f k)
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := univ.exists_max_image (fun i : Fin m => f i.val) hne
  have hi₀_true : pred i₀.val = true := by
    simp only [pred, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro k' hk'
    exact hi₀ ⟨k', hk'⟩ (mem_univ _)
  obtain ⟨k, hfind⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨i₀.val, List.mem_range.2 i₀.isLt, hi₀_true⟩)
  have hk_lt : k < m := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
  have hk_pred : pred k = true := List.find?_some hfind
  dsimp only
  change ((List.range m).find? pred).getD 0 < m ∧
    ∀ j < m, f j ≤ f (((List.range m).find? pred).getD 0)
  rw [hfind, Option.getD_some]
  refine ⟨hk_lt, fun j hj => ?_⟩
  have hall := (List.all_eq_true.1 hk_pred) j (List.mem_range.2 hj)
  exact of_decide_eq_true hall

private lemma argmaxFinRat_spec {m : ℕ} [NeZero m] (f : Fin m → ℚ) (i : Fin m) :
    f i ≤ f (argmaxFinRat f) := by
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, NeZero.pos m⟩, mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := univ.exists_max_image f hne
  let pred : ℕ → Bool := fun k =>
    (List.range m).all fun k' =>
      if hk : k < m then
        if hk' : k' < m then decide (f ⟨k', hk'⟩ ≤ f ⟨k, hk⟩) else true
      else false
  have hi₀_true : pred i₀.val = true := by
    simp only [pred, List.all_eq_true, List.mem_range]
    intro k' hk'
    simp only [i₀.isLt, hk', ↓reduceDIte, decide_eq_true_eq]
    exact hi₀ ⟨k', hk'⟩ (mem_univ _)
  have hex : ∃ x ∈ List.range m, pred x = true :=
    ⟨i₀.val, List.mem_range.2 i₀.isLt, hi₀_true⟩
  obtain ⟨k, hfind_eq⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
  have hk_mem : k < m := List.mem_range.1 (List.mem_of_find?_eq_some hfind_eq)
  have hk_pred : pred k = true := List.find?_some hfind_eq
  have harg : argmaxFinRat f = ⟨k, hk_mem⟩ := by
    dsimp only [argmaxFinRat]
    change (if h : ((List.range m).find? pred).getD 0 < m then
      (⟨((List.range m).find? pred).getD 0, h⟩ : Fin m) else ⟨0, NeZero.pos m⟩) = ⟨k, hk_mem⟩
    simp only [hfind_eq, Option.getD_some, hk_mem, ↓reduceDIte]
  rw [harg]
  have hall := (List.all_eq_true.1 hk_pred) i.val (List.mem_range.2 i.isLt)
  simpa only [hk_mem, i.isLt, ↓reduceDIte, decide_eq_true_eq] using hall

/-- Rational convex combination `(1 - α) • z + α • e_i` on `Fin m → ℚ`. -/
@[expose] def mixPureRat {m : ℕ} (α : ℚ) (z : Fin m → ℚ) (i : Fin m) : Fin m → ℚ :=
  fun k => (1 - α) * z k + if k = i then α else 0

private lemma cast_mixPureRat {m : ℕ} (α : ℚ) (z : Fin m → ℚ) (i : Fin m) :
    (fun k => (mixPureRat α z i k : ℝ)) = mixPure (α : ℝ) (fun k => (z k : ℝ)) i := by
  ext k
  simp only [mixPureRat, mixPure_apply, Pi.single_apply]
  split_ifs with h <;> push_cast <;> ring

/-- Rational adaptive column weight `δ ∈ [0, 1]` matching `bbmAdaptiveDelta`. -/
@[expose] def bbmAdaptiveDeltaRat (α g₁ d : ℚ) : ℚ :=
  let t := (1 - α) * max 0 d
  let L₂ := t + α * (1 - g₁)
  let L₁₀ := (1 - α) * g₁
  if L₂ ≤ L₁₀ then 0 else (L₂ - L₁₀) / (1 + α - g₁)

private lemma cast_bbmAdaptiveDeltaRat (α g₁ d : ℚ) :
    (bbmAdaptiveDeltaRat α g₁ d : ℝ) = bbmAdaptiveDelta (α : ℝ) (g₁ : ℝ) (d : ℝ) := by
  dsimp only [bbmAdaptiveDeltaRat, bbmAdaptiveDelta]
  have hmax : ((max (0 : ℚ) d : ℚ) : ℝ) = max (0 : ℝ) (d : ℝ) := by
    by_cases h : (0 : ℚ) ≤ d
    · rw [max_eq_right h, max_eq_right (Rat.cast_nonneg.2 h)]
    · push Not at h
      rw [max_eq_left h.le, max_eq_left (by exact_mod_cast h.le), Rat.cast_zero]
  by_cases hle : (1 - α) * max 0 d + α * (1 - g₁) ≤ (1 - α) * g₁
  · have hleR : (1 - (α : ℝ)) * max 0 (d : ℝ) + (α : ℝ) * (1 - (g₁ : ℝ)) ≤
        (1 - (α : ℝ)) * (g₁ : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).2 hle
      push_cast [hmax] at this
      exact this
    simp only [hle, hleR, ↓reduceIte, Rat.cast_zero]
  · have hleR : ¬ ((1 - (α : ℝ)) * max 0 (d : ℝ) + (α : ℝ) * (1 - (g₁ : ℝ)) ≤
        (1 - (α : ℝ)) * (g₁ : ℝ)) := by
      intro hc
      apply hle
      have : (((1 - α) * max 0 d + α * (1 - g₁) : ℚ) : ℝ) ≤ (((1 - α) * g₁ : ℚ) : ℝ) := by
        push_cast [hmax]
        exact hc
      exact (Rat.cast_le (K := ℝ)).1 this
    simp only [hle, hleR, ↓reduceIte]
    push_cast [hmax]
    rfl

/-- Oriented rational BBM refinement when player 1's pure-deviation regret dominates player 2's. -/
@[expose] def bbmRefineOrientedRat {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ) (xStar : Fin m → ℚ) (yStar : Fin n → ℚ) :
    (Fin m → ℚ) × (Fin n → ℚ) :=
  let Ay : Fin m → ℚ := A *ᵥ yStar
  let u₁ : ℚ := xStar ⬝ᵥ Ay
  let u₂ : ℚ := xStar ⬝ᵥ (B *ᵥ yStar)
  let i₁ : Fin m := argmaxFinRat Ay
  let g₁ : ℚ := Ay i₁ - u₁
  if g₁ ≤ bbmRatApproxBound then (xStar, yStar)
  else
    let α : ℚ := if g₁ ≤ 9 / 20 then 3 / 5 else 1
    let xHat : Fin m → ℚ := mixPureRat α xStar i₁
    let j₂ : Fin n := argmaxFinRat (xHat ᵥ* B)
    let d : ℚ := (xStar ᵥ* B) j₂ - u₂
    let δ : ℚ := bbmAdaptiveDeltaRat α g₁ d
    (xHat, mixPureRat δ yStar j₂)

/-- Two-sided rational BBM refinement handling both orientations (`g₂ ≤ g₁` and `g₁ < g₂`). -/
@[expose] def bbmRefineRat {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ) (xStar : Fin m → ℚ) (yStar : Fin n → ℚ) :
    (Fin m → ℚ) × (Fin n → ℚ) :=
  let Ay : Fin m → ℚ := A *ᵥ yStar
  let xB : Fin n → ℚ := xStar ᵥ* B
  let g₁ : ℚ := Ay (argmaxFinRat Ay) - xStar ⬝ᵥ Ay
  let g₂ : ℚ := xB (argmaxFinRat xB) - xStar ⬝ᵥ (B *ᵥ yStar)
  if g₂ ≤ g₁ then bbmRefineOrientedRat A B xStar yStar
  else
    let p := bbmRefineOrientedRat Bᵀ Aᵀ yStar xStar
    (p.2, p.1)

/-- Executable rational solver for `(73 / 200)`-approximate (`< 3 / 8`) bimatrix Nash equilibria:
solves the auxiliary zero-sum difference game `B - A` exactly over `ℚ` using Bland's simplex method
(`Cslib.Algorithms.Lean.Simplex.solveGame`) and applies `bbmRefineRat`. This establishes an
unconditional finite rational algorithm; polynomial-time linear programming on `MultiTapeTM` is
tracked separately in #7789. -/
@[expose] def solveRationalApproxNash {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ) : (Fin m → ℚ) × (Fin n → ℚ) :=
  let sol := Cslib.Algorithms.Lean.Simplex.solveGame (fun i j => B i j - A i j)
  bbmRefineRat A B sol.row sol.col

private lemma solveGame_diff_isNash {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ) :
    let sol := Cslib.Algorithms.Lean.Simplex.solveGame (fun i j => B i j - A i j)
    let G : BimatrixGame (Fin m) (Fin n) := ⟨A.map Rat.cast, B.map Rat.cast⟩
    G.zeroSumDiff.IsNash (fun i => (sol.row i : ℝ)) (fun j => (sol.col j : ℝ)) := by
  set sol := Cslib.Algorithms.Lean.Simplex.solveGame (fun i j => B i j - A i j)
  obtain ⟨hx0, hx1, hrow_le, hy0, hy1, hcol_ge⟩ :=
    Cslib.Algorithms.Lean.Simplex.solveGame_spec (fun i j => B i j - A i j)
  set G : BimatrixGame (Fin m) (Fin n) := ⟨A.map Rat.cast, B.map Rat.cast⟩
  set xR : Fin m → ℝ := fun i => (sol.row i : ℝ)
  set yR : Fin n → ℝ := fun j => (sol.col j : ℝ)
  have hxR : IsMixedStrategy xR := isMixedStrategy_iff.2
    ⟨fun i => Rat.cast_nonneg.2 (hx0 i), by
      change ∑ i : Fin m, (sol.row i : ℝ) = 1
      rw [← Rat.cast_sum, hx1, Rat.cast_one]⟩
  have hyR : IsMixedStrategy yR := isMixedStrategy_iff.2
    ⟨fun j => Rat.cast_nonneg.2 (hy0 j), by
      change ∑ j : Fin n, (sol.col j : ℝ) = 1
      rw [← Rat.cast_sum, hy1, Rat.cast_one]⟩
  have hmaximin : IsMaximinFeasible (G.A - G.B) xR (-(sol.value : ℝ)) := by
    refine ⟨hxR, fun j => ?_⟩
    have heq : (xR ᵥ* (G.A - G.B)) j =
        -(∑ i : Fin m, (sol.row i : ℝ) * ((B i j : ℝ) - (A i j : ℝ))) := by
      change (∑ i : Fin m, (sol.row i : ℝ) * ((A i j : ℝ) - (B i j : ℝ))) = _
      sum_ring [mul_sub]
    cast_linarith [hrow_le j]
  have hminimax : IsMinimaxFeasible (G.A - G.B) yR (-(sol.value : ℝ)) := by
    refine ⟨hyR, fun i => ?_⟩
    have heq : ((G.A - G.B) *ᵥ yR) i =
        -(∑ j : Fin n, (sol.col j : ℝ) * ((B i j : ℝ) - (A i j : ℝ))) := by
      change (∑ j : Fin n, ((A i j : ℝ) - (B i j : ℝ)) * (sol.col j : ℝ)) = _
      sum_ring [sub_mul, mul_sub]
    cast_linarith [hcol_ge i]
  obtain ⟨hx_opt, hy_opt⟩ := isMaximinOptimal_and_isMinimaxOptimal_of_feasible hmaximin hminimax
  exact isNash_zeroSum_of_lpOptimal hx_opt hy_opt

/-- Active mixing branch (`bbmRatApproxBound < g₁Q`) of `bbmRefineOrientedRat_spec`. -/
private lemma bbmRefineOrientedRat_active_spec {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ) {xStar : Fin m → ℚ} {yStar : Fin n → ℚ}
    (hAR : ∀ i j, (A.map (Rat.cast : ℚ → ℝ)) i j ∈ Set.Icc (0 : ℝ) 1)
    (hBR : ∀ i j, (B.map (Rat.cast : ℚ → ℝ)) i j ∈ Set.Icc (0 : ℝ) 1)
    (hzs : (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).zeroSumDiff.IsNash
      (fun i => (xStar i : ℝ)) (fun j => (yStar j : ℝ)))
    (hi₁_max : ∀ i : Fin m,
      ((A.map (Rat.cast : ℚ → ℝ)) *ᵥ fun j => (yStar j : ℝ)) i ≤
        ((A.map (Rat.cast : ℚ → ℝ)) *ᵥ fun j => (yStar j : ℝ)) (argmaxFinRat (A *ᵥ yStar)))
    (hg₁_cast : (((A *ᵥ yStar) (argmaxFinRat (A *ᵥ yStar)) - xStar ⬝ᵥ (A *ᵥ yStar) : ℚ) : ℝ) =
      ((A.map (Rat.cast : ℚ → ℝ)) *ᵥ fun j => (yStar j : ℝ)) (argmaxFinRat (A *ᵥ yStar)) -
        (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).payoff₁
          (fun i => (xStar i : ℝ)) (fun j => (yStar j : ℝ)))
    (hg₂_le_R : ∀ j : Fin n,
      ((fun i => (xStar i : ℝ)) ᵥ* B.map Rat.cast) j -
        (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).payoff₂
          (fun i => (xStar i : ℝ)) (fun j => (yStar j : ℝ)) ≤
        (((A *ᵥ yStar) (argmaxFinRat (A *ᵥ yStar)) - xStar ⬝ᵥ (A *ᵥ yStar) : ℚ) : ℝ))
    (hxB_cast : ∀ j, ((fun i => (xStar i : ℝ)) ᵥ* B.map Rat.cast) j = ((xStar ᵥ* B) j : ℝ))
    (hu₂_cast : (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).payoff₂
      (fun i => (xStar i : ℝ)) (fun j => (yStar j : ℝ)) = ((xStar ⬝ᵥ (B *ᵥ yStar) : ℚ) : ℝ))
    (hle : bbmRatApproxBound < (A *ᵥ yStar) (argmaxFinRat (A *ᵥ yStar)) - xStar ⬝ᵥ (A *ᵥ yStar)) :
    let i₁ := argmaxFinRat (A *ᵥ yStar)
    let g₁ := (A *ᵥ yStar) i₁ - xStar ⬝ᵥ (A *ᵥ yStar)
    let α : ℚ := if g₁ ≤ 9 / 20 then 3 / 5 else 1
    let xHat := mixPureRat α xStar i₁
    let j₂ := argmaxFinRat (xHat ᵥ* B)
    let δ := bbmAdaptiveDeltaRat α g₁ ((xStar ᵥ* B) j₂ - xStar ⬝ᵥ (B *ᵥ yStar))
    (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).IsApproxNash
      (bbmRatApproxBound : ℝ) (fun i => (xHat i : ℝ)) (fun j => (mixPureRat δ yStar j₂ j : ℝ)) := by
  set G : BimatrixGame (Fin m) (Fin n) := ⟨A.map Rat.cast, B.map Rat.cast⟩
  set xR : Fin m → ℝ := fun i => (xStar i : ℝ)
  set yR : Fin n → ℝ := fun j => (yStar j : ℝ)
  set i₁ : Fin m := argmaxFinRat (A *ᵥ yStar)
  set g₁Q : ℚ := (A *ᵥ yStar) i₁ - xStar ⬝ᵥ (A *ᵥ yStar)
  have hxR : IsMixedStrategy xR := (isNash_iff.1 hzs).1.isMixedStrategy
  have hyR : IsMixedStrategy yR := (isNash_iff.1 hzs).2.isMixedStrategy
  have hgtR : (bbmRatApproxBound : ℝ) < (G.A *ᵥ yR) i₁ - G.payoff₁ xR yR :=
    hg₁_cast ▸ (Rat.cast_lt (K := ℝ)).2 hle
  set αQ : ℚ := if g₁Q ≤ 9 / 20 then 3 / 5 else 1
  have hα_cast :
      (αQ : ℝ) = if (G.A *ᵥ yR) i₁ - G.payoff₁ xR yR ≤ 9 / 20 then 3 / 5 else 1 := by
    rw [← hg₁_cast]
    dsimp only [αQ]
    by_cases h9 : g₁Q ≤ 9 / 20
    · have h9R : (g₁Q : ℝ) ≤ 9 / 20 := by simpa using (Rat.cast_le (K := ℝ)).2 h9
      simp [h9, h9R]
    · have hltR : (9 / 20 : ℝ) < (g₁Q : ℝ) := by
        simpa using (Rat.cast_lt (K := ℝ)).2 (not_le.1 h9)
      simp [h9, not_le.2 hltR]
  set xHatQ : Fin m → ℚ := mixPureRat αQ xStar i₁
  set j₂ : Fin n := argmaxFinRat (xHatQ ᵥ* B)
  set dQ : ℚ := (xStar ᵥ* B) j₂ - xStar ⬝ᵥ (B *ᵥ yStar)
  set δQ : ℚ := bbmAdaptiveDeltaRat αQ g₁Q dQ
  have hxHat_cast : (fun i => (xHatQ i : ℝ)) = mixPure (αQ : ℝ) xR i₁ :=
    cast_mixPureRat αQ xStar i₁
  have hj₂_max : ∀ j : Fin n, (mixPure (αQ : ℝ) xR i₁ ᵥ* G.B) j ≤
      (mixPure (αQ : ℝ) xR i₁ ᵥ* G.B) j₂ := fun j => by
    rw [← hxHat_cast]
    have hcast_vec : ∀ k, ((fun i => (xHatQ i : ℝ)) ᵥ* G.B) k = ((xHatQ ᵥ* B) k : ℝ) :=
      fun k => by simp [vecMul, dotProduct, G]
    rw [hcast_vec j, hcast_vec j₂]
    exact (Rat.cast_le (K := ℝ)).2 (argmaxFinRat_spec (xHatQ ᵥ* B) j)
  have hd_cast : (dQ : ℝ) = (xR ᵥ* G.B) j₂ - G.payoff₂ xR yR := by
    dsimp only [dQ]
    rw [hxB_cast j₂, hu₂_cast]
    push_cast
    rfl
  have hδ_cast : (δQ : ℝ) =
      bbmAdaptiveDelta (αQ : ℝ) ((G.A *ᵥ yR) i₁ - G.payoff₁ xR yR)
        ((xR ᵥ* G.B) j₂ - G.payoff₂ xR yR) := by
    rw [← hg₁_cast, ← hd_cast]
    exact cast_bbmAdaptiveDeltaRat αQ g₁Q dQ
  obtain ⟨hAy_bd, _, hu₁_dot_bd⟩ := payoff_nonneg_and_le_one hAR hxR hyR
  have hg₁_le_one : (G.A *ᵥ yR) i₁ - G.payoff₁ xR yR ≤ 1 := by
    have hu₁_nn : 0 ≤ G.payoff₁ xR yR := G.payoff₁_eq_dotProduct xR yR ▸ hu₁_dot_bd.1
    linarith [(hAy_bd i₁).2, hu₁_nn]
  obtain ⟨hα_mem, hL₁₀, hden, hquad_all⟩ := ratBound_schedule_bound hgtR hg₁_le_one
  rw [← hα_cast] at hα_mem hL₁₀ hden hquad_all
  have hg₁_nn : 0 ≤ (G.A *ᵥ yR) i₁ - G.payoff₁ xR yR :=
    sub_nonneg.2 (G.payoff₁_eq_dotProduct xR yR ▸ hxR.dotProduct_le_of_forall_le hi₁_max)
  have ht_mem : (1 - (αQ : ℝ)) * max 0 ((xR ᵥ* G.B) j₂ - G.payoff₂ xR yR) ∈
      Set.Icc (0 : ℝ) ((1 - (αQ : ℝ)) * ((G.A *ᵥ yR) i₁ - G.payoff₁ xR yR)) :=
    ⟨mul_nonneg (sub_nonneg.2 hα_mem.2) (le_max_left _ _),
      mul_le_mul_of_nonneg_left (max_le hg₁_nn (hg₁_cast ▸ hg₂_le_R j₂))
        (sub_nonneg.2 hα_mem.2)⟩
  dsimp only
  rw [hxHat_cast, cast_mixPureRat δQ yStar j₂, hδ_cast]
  exact G.isApproxNash_mixPure_of_zeroSumDiff hAR hBR hzs hi₁_max (hg₁_cast ▸ hg₂_le_R)
    hα_mem hj₂_max (by norm_num [bbmRatApproxBound]) hL₁₀ hden (hquad_all _ ht_mem)

private lemma bbmRefineOrientedRat_spec {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ)
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℚ) 1)
    (hB : ∀ i j, B i j ∈ Set.Icc (0 : ℚ) 1)
    {xStar : Fin m → ℚ} {yStar : Fin n → ℚ}
    (hzs : (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).zeroSumDiff.IsNash
      (fun i => (xStar i : ℝ)) (fun j => (yStar j : ℝ)))
    (hg₂_le :
      let Ay := A *ᵥ yStar
      let xB := xStar ᵥ* B
      xB (argmaxFinRat xB) - xStar ⬝ᵥ (B *ᵥ yStar) ≤ Ay (argmaxFinRat Ay) - xStar ⬝ᵥ Ay) :
    let p := bbmRefineOrientedRat A B xStar yStar
    (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).IsApproxNash
      (bbmRatApproxBound : ℝ) (fun i => (p.1 i : ℝ)) (fun j => (p.2 j : ℝ)) := by
  set G : BimatrixGame (Fin m) (Fin n) := ⟨A.map Rat.cast, B.map Rat.cast⟩
  set xR : Fin m → ℝ := fun i => (xStar i : ℝ)
  set yR : Fin n → ℝ := fun j => (yStar j : ℝ)
  have hAR : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1 := fun i j => rat_mem_Icc_cast (hA i j)
  have hBR : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1 := fun i j => rat_mem_Icc_cast (hB i j)
  have hxR : IsMixedStrategy xR := (isNash_iff.1 hzs).1.isMixedStrategy
  have hyR : IsMixedStrategy yR := (isNash_iff.1 hzs).2.isMixedStrategy
  have hAy_cast : ∀ i, (G.A *ᵥ yR) i = ((A *ᵥ yStar) i : ℝ) := fun i => by
    simp [mulVec, dotProduct, G, yR]
  have hxB_cast : ∀ j, (xR ᵥ* G.B) j = ((xStar ᵥ* B) j : ℝ) := fun j => by
    simp [vecMul, dotProduct, G, xR]
  have hu₁_cast : G.payoff₁ xR yR = ((xStar ⬝ᵥ (A *ᵥ yStar) : ℚ) : ℝ) := by
    rw [G.payoff₁_eq_dotProduct]
    change (∑ i, (xStar i : ℝ) * (G.A *ᵥ yR) i) = _
    simp only [hAy_cast, dotProduct, Rat.cast_sum, Rat.cast_mul]
  have hu₂_cast : G.payoff₂ xR yR = ((xStar ⬝ᵥ (B *ᵥ yStar) : ℚ) : ℝ) := by
    have hBy_cast : ∀ i, (G.B *ᵥ yR) i = ((B *ᵥ yStar) i : ℝ) := fun i => by
      simp [mulVec, dotProduct, G, yR]
    rw [G.payoff₂_eq_dotProduct, dotProduct_comm, ← dotProduct_mulVec]
    change (∑ i, (xStar i : ℝ) * (G.B *ᵥ yR) i) = _
    simp only [hBy_cast, dotProduct, Rat.cast_sum, Rat.cast_mul]
  set i₁ : Fin m := argmaxFinRat (A *ᵥ yStar)
  set j₁ : Fin n := argmaxFinRat (xStar ᵥ* B)
  have hi₁_max : ∀ i : Fin m, (G.A *ᵥ yR) i ≤ (G.A *ᵥ yR) i₁ := fun i => by
    rw [hAy_cast i, hAy_cast i₁]
    exact (Rat.cast_le (K := ℝ)).2 (argmaxFinRat_spec (A *ᵥ yStar) i)
  set g₁Q : ℚ := (A *ᵥ yStar) i₁ - xStar ⬝ᵥ (A *ᵥ yStar)
  have hg₁_cast : (g₁Q : ℝ) = (G.A *ᵥ yR) i₁ - G.payoff₁ xR yR := by
    dsimp only [g₁Q]
    rw [hAy_cast i₁, hu₁_cast]
    push_cast
    rfl
  have hg₂_le_R : ∀ j : Fin n, (xR ᵥ* G.B) j - G.payoff₂ xR yR ≤ (g₁Q : ℝ) := fun j => by
    have hj_le : (xStar ᵥ* B) j ≤ (xStar ᵥ* B) j₁ := argmaxFinRat_spec (xStar ᵥ* B) j
    have hq : (xStar ᵥ* B) j - xStar ⬝ᵥ (B *ᵥ yStar) ≤ g₁Q := by linarith [hg₂_le]
    have hR := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at hR
    rw [hxB_cast j, hu₂_cast]
    exact hR
  dsimp only [bbmRefineOrientedRat]
  by_cases hle : (A *ᵥ yStar) i₁ - xStar ⬝ᵥ (A *ᵥ yStar) ≤ bbmRatApproxBound
  · simp only [show (A *ᵥ yStar) (argmaxFinRat (A *ᵥ yStar)) - xStar ⬝ᵥ (A *ᵥ yStar) ≤
        bbmRatApproxBound from hle, ↓reduceIte]
    refine isApproxNash_iff_pure.2 ⟨⟨hxR, fun i => ?_⟩, ⟨hyR, fun j => ?_⟩⟩
    · cast_linarith [show g₁Q ≤ bbmRatApproxBound from hle, hi₁_max i, hg₁_cast]
    · cast_linarith [show g₁Q ≤ bbmRatApproxBound from hle, hg₂_le_R j, hg₁_cast]
  · simp only [show ¬ ((A *ᵥ yStar) (argmaxFinRat (A *ᵥ yStar)) - xStar ⬝ᵥ (A *ᵥ yStar) ≤
        bbmRatApproxBound) from hle, ↓reduceIte]
    exact bbmRefineOrientedRat_active_spec A B hAR hBR hzs hi₁_max hg₁_cast hg₂_le_R hxB_cast
      hu₂_cast (not_le.1 hle)

/-- **Soundness of `bbmRefineRat`**: given any rational Nash equilibrium `(xStar, yStar)` of
`G.zeroSumDiff` on a `[0, 1]`-normalized rational bimatrix game, `bbmRefineRat A B xStar yStar`
outputs rational mixed strategies forming a `(73 / 200)`-approximate (`< 3 / 8`) equilibrium. -/
theorem isApproxNash_bbmRefineRat {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ)
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℚ) 1)
    (hB : ∀ i j, B i j ∈ Set.Icc (0 : ℚ) 1)
    {xStar : Fin m → ℚ} {yStar : Fin n → ℚ}
    (hzs : (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).zeroSumDiff.IsNash
      (fun i => (xStar i : ℝ)) (fun j => (yStar j : ℝ))) :
    let p := bbmRefineRat A B xStar yStar
    (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).IsApproxNash
      (bbmRatApproxBound : ℝ) (fun i => (p.1 i : ℝ)) (fun j => (p.2 j : ℝ)) := by
  dsimp only [bbmRefineRat]
  set Ay : Fin m → ℚ := A *ᵥ yStar
  set xB : Fin n → ℚ := xStar ᵥ* B
  set g₁ : ℚ := Ay (argmaxFinRat Ay) - xStar ⬝ᵥ Ay
  set g₂ : ℚ := xB (argmaxFinRat xB) - xStar ⬝ᵥ (B *ᵥ yStar)
  by_cases hcmp : g₂ ≤ g₁
  · simp only [hcmp, ↓reduceIte]
    exact bbmRefineOrientedRat_spec A B hA hB hzs hcmp
  · simp only [hcmp, ↓reduceIte]
    push Not at hcmp
    have hswap_map : (⟨Bᵀ.map Rat.cast, Aᵀ.map Rat.cast⟩ : BimatrixGame (Fin n) (Fin m)) =
        (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).swap := by
      rw [swap_mk]
      congr 1
    have hzs_swap : (⟨Bᵀ.map Rat.cast, Aᵀ.map Rat.cast⟩ :
        BimatrixGame (Fin n) (Fin m)).zeroSumDiff.IsNash
        (fun j => (yStar j : ℝ)) (fun i => (xStar i : ℝ)) := by
      rw [hswap_map, isNash_zeroSumDiff_swap]
      exact hzs
    have hbilin₁ : yStar ⬝ᵥ (Bᵀ *ᵥ xStar) = xStar ⬝ᵥ (B *ᵥ yStar) := by
      rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
    have hbilin₂ : yStar ⬝ᵥ (Aᵀ *ᵥ xStar) = xStar ⬝ᵥ (A *ᵥ yStar) := by
      rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
    have hcmp_swap :
        let By := Bᵀ *ᵥ xStar
        let yA := yStar ᵥ* Aᵀ
        yA (argmaxFinRat yA) - yStar ⬝ᵥ (Aᵀ *ᵥ xStar) ≤
          By (argmaxFinRat By) - yStar ⬝ᵥ (Bᵀ *ᵥ xStar) := by
      dsimp only
      rw [hbilin₁, hbilin₂, mulVec_transpose, vecMul_transpose]
      exact hcmp.le
    have hres := bbmRefineOrientedRat_spec Bᵀ Aᵀ (fun j i => hB i j) (fun j i => hA i j)
      hzs_swap hcmp_swap
    rw [hswap_map, isApproxNash_swap] at hres
    exact hres

/-- **Soundness of `solveRationalApproxNash`**: for every nonempty `[0, 1]`-normalized rational
bimatrix game `(A, B)`, the executable solver `solveRationalApproxNash A B` produces a rational
strategy pair forming a `(73 / 200)`-approximate (`0.365 < 3 / 8 = 0.375`) Nash equilibrium. -/
theorem isApproxNash_solveRationalApproxNash {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ)
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℚ) 1)
    (hB : ∀ i j, B i j ∈ Set.Icc (0 : ℚ) 1) :
    let p := solveRationalApproxNash A B
    (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).IsApproxNash
      (bbmRatApproxBound : ℝ) (fun i => (p.1 i : ℝ)) (fun j => (p.2 j : ℝ)) :=
  isApproxNash_bbmRefineRat A B hA hB (solveGame_diff_isNash A B)

end RationalSimplexSolver

/-! ### Section 4: Sharp `2 × 2` and `3 × 3` tightness witnesses and exact regret gaps -/

section TightnessWitnesses

/-- `[0, 1]`-normalized `2 × 2` Matching Pennies game (`A = !![1, 0; 0, 1]`,
`B = !![0, 1; 1, 0]`). -/
@[expose] def matchingPenniesBimatrix : BimatrixGame (Fin 2) (Fin 2) :=
  ⟨!![1, 0; 0, 1], !![0, 1; 1, 0]⟩

theorem matchingPenniesBimatrix_mem_Icc :
    (∀ i j, matchingPenniesBimatrix.A i j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i j, matchingPenniesBimatrix.B i j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [matchingPenniesBimatrix]

/-- **Sharp `1 / 2` barrier for DMP `(2, 1)`-support profiles**: in `matchingPenniesBimatrix`, no
profile of the DMP form `((1 / 2) • e_{i₀} + (1 / 2) • e_{i₁}, e_{j₀})` achieves `ε < 1 / 2`. -/
theorem not_isApproxNash_lt_half_dmpProfile_matchingPennies
    (i₀ i₁ j₀ : Fin 2) {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ matchingPenniesBimatrix.IsApproxNash ε
        ((1 / 2 : ℝ) • Pi.single i₀ 1 + (1 / 2 : ℝ) • Pi.single i₁ 1)
        (Pi.single j₀ 1) := by
  intro hnash
  obtain ⟨⟨_, hbr₁⟩, ⟨_, hbr₂⟩⟩ := isApproxNash_iff_pure.1 hnash
  have h10 := hbr₁ 0
  have h11 := hbr₁ 1
  have h20 := hbr₂ 0
  have h21 := hbr₂ 1
  rw [payoff₁_eq_dotProduct] at h10 h11
  rw [payoff₂_eq_dotProduct] at h20 h21
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j₀ <;>
    (simp only [matchingPenniesBimatrix, mulVec, vecMul, dotProduct, Fin.sum_univ_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.isValue] at h10 h11 h20 h21
     norm_num at h10 h11 h20 h21
     linarith)

/-- **Sharp `1 / 3` barrier when either player plays a pure strategy** against arbitrary mixed
weights on `matchingPenniesBimatrix`. -/
theorem not_isApproxNash_lt_third_of_pure_matchingPennies
    {x y : Fin 2 → ℝ}
    (hpure : (∃ i₀ : Fin 2, x = Pi.single i₀ 1) ∨ ∃ j₀ : Fin 2, y = Pi.single j₀ 1)
    {ε : ℝ} (hε : ε < 1 / 3) :
    ¬ matchingPenniesBimatrix.IsApproxNash ε x y := by
  intro hnash
  obtain ⟨⟨hx, hbr₁⟩, ⟨hy, hbr₂⟩⟩ := isApproxNash_iff_pure.1 hnash
  have hxsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.sum_eq_one
  have hysum : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy.sum_eq_one
  have hAy0 : (matchingPenniesBimatrix.A *ᵥ y) 0 = y 0 := by
    simp [matchingPenniesBimatrix, mulVec, dotProduct, Fin.sum_univ_two]
  have hAy1 : (matchingPenniesBimatrix.A *ᵥ y) 1 = y 1 := by
    simp [matchingPenniesBimatrix, mulVec, dotProduct, Fin.sum_univ_two]
  have hxB0 : (x ᵥ* matchingPenniesBimatrix.B) 0 = x 1 := by
    simp [matchingPenniesBimatrix, vecMul, dotProduct, Fin.sum_univ_two]
  have hxB1 : (x ᵥ* matchingPenniesBimatrix.B) 1 = x 0 := by
    simp [matchingPenniesBimatrix, vecMul, dotProduct, Fin.sum_univ_two]
  have hp1 : matchingPenniesBimatrix.payoff₁ x y = x 0 * y 0 + x 1 * y 1 := by
    rw [payoff₁_eq_dotProduct, dotProduct, Fin.sum_univ_two, hAy0, hAy1]
  have hp2 : matchingPenniesBimatrix.payoff₂ x y = x 1 * y 0 + x 0 * y 1 := by
    rw [payoff₂_eq_dotProduct, dotProduct, Fin.sum_univ_two, hxB0, hxB1]
    ring
  have h10 : y 0 ≤ x 0 * y 0 + x 1 * y 1 + ε := by simpa only [hAy0, hp1] using hbr₁ 0
  have h11 : y 1 ≤ x 0 * y 0 + x 1 * y 1 + ε := by simpa only [hAy1, hp1] using hbr₁ 1
  have h20 : x 1 ≤ x 1 * y 0 + x 0 * y 1 + ε := by simpa only [hxB0, hp2] using hbr₂ 0
  have h21 : x 0 ≤ x 1 * y 0 + x 0 * y 1 + ε := by simpa only [hxB1, hp2] using hbr₂ 1
  rcases hpure with ⟨i₀, rfl⟩ | ⟨j₀, rfl⟩
  · fin_cases i₀ <;>
      (simp only [Pi.single_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue] at h10 h11 h20 h21
       norm_num at h10 h11 h20 h21
       linarith)
  · fin_cases j₀ <;>
      (simp only [Pi.single_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue] at h10 h11 h20 h21
       norm_num at h10 h11 h20 h21
       linarith)

/-- Parametric `3 × 3` zero-sum-tightness game family parameterized by `g ∈ [0, 1]`:
`A = !![0, g, 0; g, 0, 0; g, 1, 0]`, `B = !![0, g, 0; g, 1, 0; g, 0, 0]`. -/
@[expose] noncomputable def zeroSumTightFamily (g : ℝ) : BimatrixGame (Fin 3) (Fin 3) :=
  ⟨!![0, g, 0; g, 0, 0; g, 1, 0], !![0, g, 0; g, 1, 0; g, 0, 0]⟩

/-- Explicit `3 × 3` `[0, 1]`-normalized tightness witness for `(3 - √5) / 2` pure-switch mixing. -/
@[expose] noncomputable def dmpGoldenTightGame : BimatrixGame (Fin 3) (Fin 3) :=
  zeroSumTightFamily dmpGoldenBound

/-- Explicit `3 × 3` `[0, 1]`-normalized tightness witness for `1 / 2 - 1 / (3 * √6)` BBM mixing. -/
@[expose] noncomputable def bbmTightGame : BimatrixGame (Fin 3) (Fin 3) :=
  zeroSumTightFamily (1 / Real.sqrt 6)

private lemma zeroSumTightFamily_props {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i j, (zeroSumTightFamily g).A i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i j, (zeroSumTightFamily g).B i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (zeroSumTightFamily g).zeroSumDiff.IsNash (Pi.single 0 1) (Pi.single 0 1) ∧
      (zeroSumTightFamily g).IsPureBestResponse₁ (Pi.single 0 1) 1 := by
  refine ⟨fun i j => ?_, fun i j => ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [zeroSumTightFamily, hg.1, hg.2]
  · fin_cases i <;> fin_cases j <;> simp [zeroSumTightFamily, hg.1, hg.2]
  · obtain ⟨hx_opt, hy_opt⟩ := isMaximinOptimal_and_isMinimaxOptimal_of_feasible
      (⟨isMixedStrategy_single 0, fun j => by
          fin_cases j <;> simp [zeroSumTightFamily, vecMul, dotProduct, Fin.sum_univ_three]⟩ :
        IsMaximinFeasible ((zeroSumTightFamily g).A - (zeroSumTightFamily g).B) (Pi.single 0 1) 0)
      (⟨isMixedStrategy_single 0, fun i => by
          fin_cases i <;> simp [zeroSumTightFamily, mulVec, dotProduct, Fin.sum_univ_three]⟩ :
        IsMinimaxFeasible ((zeroSumTightFamily g).A - (zeroSumTightFamily g).B) (Pi.single 0 1) 0)
    exact isNash_zeroSum_of_lpOptimal hx_opt hy_opt
  · rw [isPureBestResponse₁_iff]
    intro i'
    fin_cases i' <;> simp [zeroSumTightFamily, mulVec, dotProduct, Fin.sum_univ_three, hg.1]

private lemma zeroSumTightFamily_payoffs (g α δ : ℝ) :
    let G := zeroSumTightFamily g
    let x : Fin 3 → ℝ := mixPure α (Pi.single (0 : Fin 3) 1) (1 : Fin 3)
    let y : Fin 3 → ℝ := mixPure δ (Pi.single (0 : Fin 3) 1) (1 : Fin 3)
    (G.A *ᵥ y) 0 = δ * g ∧
      (G.A *ᵥ y) 1 = (1 - δ) * g ∧
      (G.A *ᵥ y) 2 = (1 - δ) * g + δ ∧
      (x ᵥ* G.B) 0 = α * g ∧
      (x ᵥ* G.B) 1 = (1 - α) * g + α ∧
      (x ᵥ* G.B) 2 = 0 ∧
      G.payoff₁ x y = (1 - α) * (δ * g) + α * ((1 - δ) * g) ∧
      G.payoff₂ x y = (1 - δ) * (α * g) + δ * ((1 - α) * g + α) := by
  dsimp only
  set G := zeroSumTightFamily g
  set x : Fin 3 → ℝ := mixPure α (Pi.single (0 : Fin 3) 1) (1 : Fin 3)
  set y : Fin 3 → ℝ := mixPure δ (Pi.single (0 : Fin 3) 1) (1 : Fin 3)
  have hx0 : x 0 = 1 - α := by simp [x, mixPure]
  have hx1 : x 1 = α := by simp [x, mixPure]
  have hx2 : x 2 = 0 := by simp [x, mixPure]
  have hy0 : y 0 = 1 - δ := by simp [y, mixPure]
  have hy1 : y 1 = δ := by simp [y, mixPure]
  have hy2 : y 2 = 0 := by simp [y, mixPure]
  have hAy0 : (G.A *ᵥ y) 0 = δ * g := by
    simp [G, zeroSumTightFamily, mulVec, dotProduct, Fin.sum_univ_three, hy1]
    ring
  have hAy1 : (G.A *ᵥ y) 1 = (1 - δ) * g := by
    simp [G, zeroSumTightFamily, mulVec, dotProduct, Fin.sum_univ_three, hy0]
    ring
  have hAy2 : (G.A *ᵥ y) 2 = (1 - δ) * g + δ := by
    simp [G, zeroSumTightFamily, mulVec, dotProduct, Fin.sum_univ_three, hy0, hy1]
    ring
  have hxB0 : (x ᵥ* G.B) 0 = α * g := by
    simp [G, zeroSumTightFamily, vecMul, dotProduct, Fin.sum_univ_three, hx1, hx2]
  have hxB1 : (x ᵥ* G.B) 1 = (1 - α) * g + α := by
    simp [G, zeroSumTightFamily, vecMul, dotProduct, Fin.sum_univ_three, hx0, hx1]
  have hxB2 : (x ᵥ* G.B) 2 = 0 := by
    simp [G, zeroSumTightFamily, vecMul, dotProduct, Fin.sum_univ_three]
  have hp1 : G.payoff₁ x y = (1 - α) * (δ * g) + α * ((1 - δ) * g) := by
    rw [payoff₁_eq_dotProduct, dotProduct, Fin.sum_univ_three, hx0, hx1, hx2, hAy0, hAy1, hAy2]
    ring
  have hp2 : G.payoff₂ x y = (1 - δ) * (α * g) + δ * ((1 - α) * g + α) := by
    rw [payoff₂_eq_dotProduct, dotProduct, Fin.sum_univ_three, hy0, hy1, hy2, hxB0, hxB1, hxB2]
    ring
  exact ⟨hAy0, hAy1, hAy2, hxB0, hxB1, hxB2, hp1, hp2⟩

private lemma zeroSumTightFamily_regrets (g α δ : ℝ) :
    let G := zeroSumTightFamily g
    let x : Fin 3 → ℝ := mixPure α (Pi.single (0 : Fin 3) 1) (1 : Fin 3)
    let y : Fin 3 → ℝ := mixPure δ (Pi.single (0 : Fin 3) 1) (1 : Fin 3)
    (G.A *ᵥ y) 2 - G.payoff₁ x y = (1 - δ) * (1 - α) * g + δ * (1 - (1 - α) * g) ∧
      (x ᵥ* G.B) 1 - G.payoff₂ x y = (1 - δ) * ((1 - α) * g + α * (1 - g)) := by
  obtain ⟨_, _, hAy2, _, hxB1, _, hp1, hp2⟩ := zeroSumTightFamily_payoffs g α δ
  dsimp only
  rw [hAy2, hp1, hxB1, hp2]
  exact ⟨by ring, by ring⟩

/-- `dmpGoldenTightGame` has payoffs in `[0, 1]` and `(e_0, e_0)` is an exact Nash equilibrium of
`dmpGoldenTightGame.zeroSumDiff` with pure best response `1`. -/
theorem dmpGoldenTightGame_zeroSumDiff_isNash :
    (∀ i j, dmpGoldenTightGame.A i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i j, dmpGoldenTightGame.B i j ∈ Set.Icc (0 : ℝ) 1) ∧
      dmpGoldenTightGame.zeroSumDiff.IsNash (Pi.single 0 1) (Pi.single 0 1) ∧
      dmpGoldenTightGame.IsPureBestResponse₁ (Pi.single 0 1) 1 := by
  have hmem : dmpGoldenBound ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [approxNash_milestone_chain], by linarith [approxNash_milestone_chain]⟩
  exact zeroSumTightFamily_props hmem

/-- **Sharp tightness of `(3 - √5) / 2` for pure-switch `(A - B)` mixing**: in `dmpGoldenTightGame`,
for every `ε < dmpGoldenBound`, neither the zero-sum equilibrium `(e_0, e_0)` (`α = 0, δ = 0`) nor
any pure-switch profile `(e_1, mixPure δ e_0 1)` (`α = 1`, arbitrary `δ : ℝ`) is an
`ε`-approximate Nash equilibrium. -/
theorem not_isApproxNash_lt_dmpGoldenBound_pureSwitch
    {ε : ℝ} (hε : ε < dmpGoldenBound) :
    ¬ dmpGoldenTightGame.IsApproxNash ε (Pi.single 0 1) (Pi.single 0 1) ∧
      ∀ δ : ℝ,
        ¬ dmpGoldenTightGame.IsApproxNash ε (Pi.single 1 1) (mixPure δ (Pi.single 0 1) 1) := by
  have hdmp_pos : 0 < dmpGoldenBound := by linarith [approxNash_milestone_chain]
  have hdmp_lt_one : dmpGoldenBound < 1 := by linarith [approxNash_milestone_chain]
  refine ⟨fun hn₀ => ?_, fun δ hn₁ => ?_⟩
  · obtain ⟨⟨_, hbr₁⟩, -⟩ := isApproxNash_iff_pure.1 hn₀
    obtain ⟨hr₁, -⟩ := zeroSumTightFamily_regrets dmpGoldenBound 0 0
    simp only [mixPure_zero] at hr₁
    dsimp only [dmpGoldenTightGame] at hbr₁
    linarith [hbr₁ 2, hr₁]
  · obtain ⟨⟨_, hbr₁⟩, ⟨_, hbr₂⟩⟩ := isApproxNash_iff_pure.1 hn₁
    obtain ⟨hr₁, hr₂⟩ := zeroSumTightFamily_regrets dmpGoldenBound 1 δ
    simp only [mixPure_one] at hr₁ hr₂
    dsimp only [dmpGoldenTightGame] at hbr₁ hbr₂
    have hle1 : δ ≤ ε := by linarith [hbr₁ 2, hr₁]
    have hle2 : (1 - δ) * (1 - dmpGoldenBound) ≤ ε := by linarith [hbr₂ 1, hr₂]
    linarith only [mul_le_mul_of_nonneg_right hle1 (sub_nonneg.2 hdmp_lt_one.le), hle2,
      mul_lt_mul_of_pos_right hε (by linarith only [hdmp_lt_one] : 0 < 2 - dmpGoldenBound),
      dmpGolden_sq_eq]

/-- `bbmTightGame` has payoffs in `[0, 1]`, `(e_0, e_0)` is an exact Nash equilibrium of
`bbmTightGame.zeroSumDiff`, `1` is a pure best response of player 1 to `e_0`, and `1` is a pure best
response of player 2 to `mixPure α e_0 1` for every `α ∈ [0, 1]`. -/
theorem bbmTightGame_zeroSumDiff_isNash :
    (∀ i j, bbmTightGame.A i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i j, bbmTightGame.B i j ∈ Set.Icc (0 : ℝ) 1) ∧
      bbmTightGame.zeroSumDiff.IsNash (Pi.single 0 1) (Pi.single 0 1) ∧
      bbmTightGame.IsPureBestResponse₁ (Pi.single 0 1) 1 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        bbmTightGame.IsPureBestResponse₂ (mixPure α (Pi.single 0 1) 1) 1 := by
  obtain ⟨hs6_lo, hs6_hi⟩ := sqrt6_bounds
  have hg_pos : 0 < 1 / Real.sqrt 6 := by positivity
  have hg_lt_one : 1 / Real.sqrt 6 < 1 := (div_lt_one (by linarith)).2 (by linarith)
  obtain ⟨hA, hB, hzs, hbr₁⟩ := zeroSumTightFamily_props ⟨hg_pos.le, hg_lt_one.le⟩
  refine ⟨hA, hB, hzs, hbr₁, fun α hα => isPureBestResponse₂_iff.2 fun j => ?_⟩
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  obtain ⟨_, _, _, hxB0, hxB1, hxB2, _, _⟩ := zeroSumTightFamily_payoffs (1 / Real.sqrt 6) α 0
  dsimp only [bbmTightGame]
  fin_cases j
  · change (_ ᵥ* _) 0 ≤ _
    rw [hxB0, hxB1]
    nlinarith only [hα.1, hg_pos, hg_lt_one, h1α]
  · exact le_rfl
  · change (_ ᵥ* _) 2 ≤ _
    rw [hxB2, hxB1]
    nlinarith only [hα.1, hg_pos, h1α]

/-- **Sharp tightness of `1 / 2 - 1 / (3 * √6)` for two-sided BBM `(A - B)` mixing**: in
`bbmTightGame`, for every `α ∈ [0, 1]`, every `δ : ℝ`, and every `ε < bbmApproxBound`, the
profile `(mixPure α e_0 1, mixPure δ e_0 1)` is NOT an `ε`-approximate Nash equilibrium. -/
theorem not_isApproxNash_lt_bbmApproxBound_bbmTightGame
    {α δ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : ε < bbmApproxBound) :
    ¬ bbmTightGame.IsApproxNash ε (mixPure α (Pi.single 0 1) 1)
        (mixPure δ (Pi.single 0 1) 1) := by
  intro hnash
  obtain ⟨⟨_, hbr₁⟩, ⟨_, hbr₂⟩⟩ := isApproxNash_iff_pure.1 hnash
  have hs_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  obtain ⟨hs_lo, hs_hi⟩ := sqrt6_bounds
  obtain ⟨hg_eq, heps_eq⟩ := bbmApproxBound_eq_and_inv_sqrt6
  set g : ℝ := 1 / Real.sqrt 6
  obtain ⟨hr₁, hr₂⟩ := zeroSumTightFamily_regrets g α δ
  dsimp only [bbmTightGame, g] at hbr₁ hbr₂ hr₁ hr₂
  have hle₁ : (1 - δ) * (1 - α) * g + δ * (1 - (1 - α) * g) ≤ ε := by
    dsimp only [g]
    linarith [hbr₁ 2, hr₁]
  have hle₂ : (1 - δ) * ((1 - α) * g + α * (1 - g)) ≤ ε := by
    dsimp only [g]
    linarith [hbr₂ 1, hr₂]
  set w₁ : ℝ := (1 - α) * g + α * (1 - g)
  set w₂ : ℝ := 1 - 2 * (1 - α) * g
  have hw₁_pos : 0 < w₁ := by
    dsimp only [w₁]
    rw [hg_eq]
    nlinarith only [hα.1, hα.2, hs_lo, hs_hi]
  have hw₂_pos : 0 < w₂ := by
    dsimp only [w₂]
    rw [hg_eq]
    linarith only [mul_le_mul_of_nonneg_right (by linarith only [hα.1] : 1 - α ≤ 1)
      (by linarith only [hs_lo] : 0 ≤ Real.sqrt 6 / 6), hs_hi]
  have hcomb_eq : w₁ * ((1 - δ) * (1 - α) * g + δ * (1 - (1 - α) * g)) +
      w₂ * ((1 - δ) * ((1 - α) * g + α * (1 - g))) = w₁ * (1 - (1 - α) * g) := by
    dsimp only [w₁, w₂]
    ring
  have hw_sum : w₁ + w₂ = 1 + α - g := by
    dsimp only [w₁, w₂]
    ring
  have hcomb_le : w₁ * (1 - (1 - α) * g) ≤ ε * (1 + α - g) := by
    have hm1 := mul_le_mul_of_nonneg_left hle₁ hw₁_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hle₂ hw₂_pos.le
    linarith [hcomb_eq, hw_sum]
  have hsq_id : w₁ * (1 - (1 - α) * g) - bbmApproxBound * (1 + α - g) =
      (g - 1 / 3) * (α - (1 - g)) ^ 2 := by
    dsimp only [w₁]
    rw [heps_eq, hg_eq]
    linear_combination ((-2 * α ^ 2 + α + 1) / 36 - Real.sqrt 6 / 216) * hs_sq
  have hg_gt_third : 0 < g - 1 / 3 := by
    rw [hg_eq]
    linarith [hs_lo]
  have hge : bbmApproxBound * (1 + α - g) ≤ w₁ * (1 - (1 - α) * g) := by
    have hnn : 0 ≤ (g - 1 / 3) * (α - (1 - g)) ^ 2 := mul_nonneg hg_gt_third.le (sq_nonneg _)
    linarith [hsq_id]
  have hden_pos : 0 < 1 + α - g := by linarith [hw₁_pos, hw₂_pos, hw_sum]
  exact (mul_lt_mul_of_pos_right hε hden_pos).not_ge (hge.trans hcomb_le)

/-- **Exact attainment on `bbmTightGame`**: at `αStar = 1 - 1 / √6` and `δStar = (1 - 1 / √6) / 2`,
the BBM profile `(mixPure αStar e_0 1, mixPure δStar e_0 1)` IS a `bbmApproxBound`-approximate Nash
equilibrium of `bbmTightGame`, with `bbmTightGame.maxRegret = bbmApproxBound`. -/
theorem isApproxNash_bbmApproxBound_bbmTightGame :
    let αStar := 1 - 1 / Real.sqrt 6
    let δStar := (1 - 1 / Real.sqrt 6) / 2
    let x := mixPure αStar (Pi.single 0 1) 1
    let y := mixPure δStar (Pi.single 0 1) 1
    bbmTightGame.IsApproxNash bbmApproxBound x y ∧
      bbmTightGame.maxRegret x y = bbmApproxBound := by
  have hs_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  obtain ⟨hs_lo, hs_hi⟩ := sqrt6_bounds
  obtain ⟨hg_eq, heps_eq⟩ := bbmApproxBound_eq_and_inv_sqrt6
  set g : ℝ := 1 / Real.sqrt 6
  set αStar : ℝ := 1 - g
  set δStar : ℝ := (1 - g) / 2
  set x : Fin 3 → ℝ := mixPure αStar (Pi.single (0 : Fin 3) 1) (1 : Fin 3)
  set y : Fin 3 → ℝ := mixPure δStar (Pi.single (0 : Fin 3) 1) (1 : Fin 3)
  have hg_mem : 0 ≤ g ∧ g ≤ 1 := ⟨by linarith [hg_eq], by linarith [hg_eq]⟩
  have hα_mem : αStar ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hg_mem.2, sub_le_self 1 hg_mem.1⟩
  have hδ_mem : δStar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hg_mem.2) zero_le_two,
      (div_le_one zero_lt_two).2 (by linarith only [hg_mem.1])⟩
  have hx : IsMixedStrategy x := isMixedStrategy_mixPure (isMixedStrategy_single 0) hα_mem 1
  have hy : IsMixedStrategy y := isMixedStrategy_mixPure (isMixedStrategy_single 0) hδ_mem 1
  obtain ⟨hAy0, hAy1, hAy2, hxB0, hxB1, hxB2, _, _⟩ := zeroSumTightFamily_payoffs g αStar δStar
  obtain ⟨hr1, hr2⟩ := zeroSumTightFamily_regrets g αStar δStar
  have hr1_eq : ((zeroSumTightFamily g).A *ᵥ y) 2 - (zeroSumTightFamily g).payoff₁ x y =
      bbmApproxBound := by
    rw [hr1, heps_eq, show αStar = 1 - g from rfl, show δStar = (1 - g) / 2 from rfl, hg_eq]
    linear_combination (Real.sqrt 6 / 216) * hs_sq
  have hr2_eq : (x ᵥ* (zeroSumTightFamily g).B) 1 - (zeroSumTightFamily g).payoff₂ x y =
      bbmApproxBound := by
    rw [hr2, heps_eq, show αStar = 1 - g from rfl, show δStar = (1 - g) / 2 from rfl, hg_eq]
    linear_combination (Real.sqrt 6 / 216) * hs_sq
  have hnash : bbmTightGame.IsApproxNash bbmApproxBound x y := by
    refine isApproxNash_iff_pure.2 ⟨⟨hx, fun i => ?_⟩, ⟨hy, fun j => ?_⟩⟩
    · change ((zeroSumTightFamily g).A *ᵥ y) i ≤ (zeroSumTightFamily g).payoff₁ x y + bbmApproxBound
      fin_cases i
      · change (_ *ᵥ _) 0 ≤ _
        rw [hAy0]
        linarith only [hr1_eq, hAy2, mul_le_mul_of_nonneg_left hg_mem.2 hδ_mem.1,
          mul_nonneg (sub_nonneg.2 hδ_mem.2) hg_mem.1]
      · change (_ *ᵥ _) 1 ≤ _
        rw [hAy1]
        linarith only [hr1_eq, hAy2, hδ_mem.1]
      · change (_ *ᵥ _) 2 ≤ _
        linarith only [hr1_eq]
    · change (x ᵥ* (zeroSumTightFamily g).B) j ≤ (zeroSumTightFamily g).payoff₂ x y + bbmApproxBound
      fin_cases j
      · change (_ ᵥ* _) 0 ≤ _
        rw [hxB0]
        linarith only [hr2_eq, hxB1, mul_le_mul_of_nonneg_left hg_mem.2 hα_mem.1,
          mul_nonneg (sub_nonneg.2 hα_mem.2) hg_mem.1]
      · change (_ ᵥ* _) 1 ≤ _
        linarith only [hr2_eq]
      · change (_ ᵥ* _) 2 ≤ _
        rw [hxB2]
        linarith only [hr2_eq, hxB1, hα_mem.1, mul_nonneg (sub_nonneg.2 hα_mem.2) hg_mem.1]
  obtain ⟨_, _, hreg⟩ := bbmTightGame.isApproxNash_iff_maxRegret_le.1 hnash
  refine ⟨hnash, le_antisymm hreg ?_⟩
  by_contra! hlt
  exact not_isApproxNash_lt_bbmApproxBound_bbmTightGame hα_mem hlt
    (bbmTightGame.isApproxNash_iff_maxRegret_le.2 ⟨hx, hy, le_rfl⟩)

end TightnessWitnesses

end Cslib.GameTheory.BimatrixGame

/-! ### Section 5: Canonical `MultiTapeTM` polynomial-time algorithms (`ComputableInPolyTime`) -/

namespace Cslib.GameTheory

open Cslib.GameTheory.BimatrixCode Cslib.GameTheory.BimatrixGame Mathlib.Tactic.Matrix Matrix
open Turing.MultiTapeTM ComputableInPolyTime

private lemma all_congr_mem {α : Type*} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- Input pairing a rational bimatrix game `code` with a rational strategy pair `zeroSumEq` for the
auxiliary zero-sum difference game `code.toGame.zeroSumDiff`. -/
@[ext]
structure BimatrixZeroSumInput where
  /-- Rational bimatrix game instance. -/
  code : BimatrixCode
  /-- Candidate rational mixed strategy pair for `code.toGame.zeroSumDiff`. -/
  zeroSumEq : StrategyPair
deriving DecidableEq, Repr

/-- Canonical binary encoding of `BimatrixZeroSumInput` via `encBimatrix` and `encWitness`. -/
enc_structure encBimatrixZeroSumInput : BimatrixZeroSumInput where
  code : encBimatrix,
  zeroSumEq : encWitness

private def bestColZeroRow (c : BimatrixCode) : ℕ :=
  ((List.range c.cols).find? fun j =>
    (List.range c.cols).all fun j' =>
      decide ((c.matB.headD []).getD j' 0 ≤ (c.matB.headD []).getD j 0)).getD 0

private def bestRowAtCol (c : BimatrixCode) (j₀ : ℕ) : ℕ :=
  ((List.range c.rows).find? fun i =>
    (List.range c.rows).all fun i' =>
      decide ((c.matA.getD i' []).getD j₀ 0 ≤ (c.matA.getD i []).getD j₀ 0)).getD 0

/-- Unconditional `MultiTapeTM` polynomial-time Daskalakis–Mehta–Papadimitriou `(1 / 2)`-approximate
Nash solver on `BimatrixCode` ([DaskalakisMehtaPapadimitriou2006, Section 3, Theorem 1]): computes
pure best response `j₀` to row `0`, pure best response `i₁` to column `j₀`, and returns
`((1/2) e_0 + (1/2) e_{i₁}, e_{j₀})`. -/
def dmpHalfCode (c : BimatrixCode) : StrategyPair :=
  if c.wellFormedB then
    let j₀ := bestColZeroRow c
    let i₁ := bestRowAtCol c j₀
    { x := (List.range c.rows).map fun i =>
        (if i = 0 then (1 / 2 : ℚ) else 0) + (if i = i₁ then (1 / 2 : ℚ) else 0)
      y := (List.range c.cols).map fun j => if j = j₀ then (1 : ℚ) else 0 }
  else { x := [], y := [] }

@[local fun_prop]
private theorem bestColZeroRow_polytime :
    ComputableInPolyTime bestColZeroRow encBimatrix encUnary := by
  polytime [bestColZeroRow]

@[local fun_prop]
private theorem bestRowAtCol_polytime :
    ComputableInPolyTime (fun p : BimatrixCode × ℕ => bestRowAtCol p.1 p.2)
      (encProd encBimatrix encUnary) encUnary := by
  polytime [bestRowAtCol]

/-- **`dmpHalfCode` is computable in polynomial time on a multi-tape Turing machine.** -/
@[fun_prop]
theorem dmpHalfCode_polytime :
    ComputableInPolyTime dmpHalfCode encBimatrix encWitness := by
  polytime [dmpHalfCode]

/-- **Soundness of `dmpHalfCode`** ([DaskalakisMehtaPapadimitriou2006, Section 3, Theorem 1]): on
any well-formed `[0, 1]`-normalized `BimatrixCode`, `dmpHalfCode c` outputs a `(1 / 2)`-approximate
Nash equilibrium of `c.toGame` with supports of sizes at most `2` and `1`. -/
theorem dmpHalfCode_isApproxNash {c : BimatrixCode} (hc : c.WellFormed)
    (hA : ∀ i j, c.toMatA i j ∈ Set.Icc (0 : ℚ) 1)
    (hB : ∀ i j, c.toMatB i j ∈ Set.Icc (0 : ℚ) 1) :
    let s := dmpHalfCode c
    c.toGame.IsApproxNash (1 / 2) (strategyVec s.x) (strategyVec s.y) ∧
      (Function.support (strategyVec (n := c.rows) s.x)).ncard ≤ 2 ∧
      (Function.support (strategyVec (n := c.cols) s.y)).ncard = 1 := by
  have hwfB : c.wellFormedB = true := (wellFormed_iff_wellFormedB c).1 hc
  obtain ⟨hrows, hcols, hlenB, _, _⟩ := hc
  have hheadB : c.matB.headD [] = c.matB.getD 0 [] := by
    cases hb : c.matB with
    | nil =>
      simp only [hb, List.length_nil] at hlenB
      omega
    | cons _ _ => rfl
  obtain ⟨hj₀_lt, hj₀_nat_max⟩ :=
    find?_argmax_nat_spec hcols fun j => (c.matB.headD []).getD j 0
  set j₀ : Fin c.cols := ⟨bestColZeroRow c, hj₀_lt⟩
  obtain ⟨hi₁_lt, hi₁_nat_max⟩ :=
    find?_argmax_nat_spec hrows fun i => (c.matA.getD i []).getD j₀.val 0
  set i₀ : Fin c.rows := ⟨0, hrows⟩
  set i₁ : Fin c.rows := ⟨bestRowAtCol c j₀.val, hi₁_lt⟩
  have hx_eq : strategyVec (n := c.rows) (dmpHalfCode c).x =
      (1 / 2 : ℝ) • Pi.single i₀ 1 + (1 / 2 : ℝ) • Pi.single i₁ 1 := by
    ext i
    simp only [dmpHalfCode, hwfB, ↓reduceIte, strategyVec_apply]
    rw [List.getD_map_range _ 0 i.isLt]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff]
    dsimp only [i₀, i₁, j₀]
    split_ifs <;> push_cast <;> norm_num
  have hy_eq : strategyVec (n := c.cols) (dmpHalfCode c).y = Pi.single j₀ 1 := by
    ext j
    simp only [dmpHalfCode, hwfB, ↓reduceIte, strategyVec_apply]
    rw [List.getD_map_range _ 0 j.isLt]
    simp only [Pi.single_apply, Fin.ext_iff]
    dsimp only [j₀]
    by_cases hj : j.val = bestColZeroRow c <;>
      simp only [hj, ↓reduceIte] <;> push_cast <;> norm_num
  have hj₀R : ∀ j, c.toGame.B i₀ j ≤ c.toGame.B i₀ j₀ := fun j =>
    (Rat.cast_le (K := ℝ)).2 (by
      simpa only [toMatB, i₀, j₀, bestColZeroRow, hheadB] using hj₀_nat_max j.val j.isLt)
  have hi₁R : ∀ i, c.toGame.A i j₀ ≤ c.toGame.A i₁ j₀ := fun i =>
    (Rat.cast_le (K := ℝ)).2 (by
      simpa only [toMatA, i₁, j₀, bestRowAtCol] using hi₁_nat_max i.val i.isLt)
  refine ⟨?_, ?_, ?_⟩
  · rw [hx_eq, hy_eq]
    exact c.toGame.isApproxNash_half_dmp (fun i j => rat_mem_Icc_cast (hA i j))
      (fun i j => rat_mem_Icc_cast (hB i j)) i₀ hj₀R hi₁R
  · rw [hx_eq]
    have hsub : Function.support ((1 / 2 : ℝ) • Pi.single i₀ (1 : ℝ) +
        (1 / 2 : ℝ) • Pi.single i₁ (1 : ℝ)) ⊆ ({i₀, i₁} : Set (Fin c.rows)) := by
      intro i hi
      rw [Function.mem_support] at hi
      by_contra hni
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hni
      exact hi (by simp [hni.1, hni.2])
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le i₀ {i₁}).trans (by simp))
  · rw [hy_eq]
    have hsupp : Function.support (Pi.single j₀ (1 : ℝ)) = ({j₀} : Set (Fin c.cols)) := by
      ext j
      simp only [Function.mem_support, Set.mem_singleton_iff, Pi.single_apply, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not]
    rw [hsupp, Set.ncard_singleton]

/-! #### Denominator-cleared polynomial-time BBM refinement on `MultiTapeTM` -/

private def prodDenList (l : List ℚ) : ℤ :=
  (l.map fun q => (q.den : ℤ)).prod

private lemma prodDenList_pos (l : List ℚ) : 0 < prodDenList l :=
  List.prod_pos <| List.forall_mem_map.2 fun q _ => Int.natCast_pos.2 q.den_pos

private lemma den_dvd_prodDenList {l : List ℚ} {q : ℚ} (hq : q ∈ l) :
    (q.den : ℤ) ∣ prodDenList l :=
  List.dvd_prod (List.mem_map_of_mem (f := fun r : ℚ => (r.den : ℤ)) hq)

/-- Exact denominator-cleared dot product of length-`k` rational lists, avoiding denominator
growth across summands. -/
private def ratListDot (k : ℕ) (u v : List ℚ) : ℚ :=
  let Du := prodDenList u
  let Dv := prodDenList v
  Rat.divInt (ListMatrix.dotProduct k (u.map (scaledEntry Du)) (v.map (scaledEntry Dv))) (Du * Dv)

private lemma ratListDot_eq_sum {k : ℕ} {u v : List ℚ} (hu : u.length = k) (hv : v.length = k) :
    ratListDot k u v = ∑ i : Fin k, u.getD i.val 0 * v.getD i.val 0 := by
  set Du := prodDenList u
  set Dv := prodDenList v
  have hDu_ne : (Du : ℚ) ≠ 0 := Int.cast_ne_zero.2 (prodDenList_pos u).ne'
  have hDv_ne : (Dv : ℚ) ≠ 0 := Int.cast_ne_zero.2 (prodDenList_pos v).ne'
  dsimp only [ratListDot]
  rw [Rat.divInt_eq_div, Int.cast_mul, ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range]
  push_cast
  have hsum_eq :
      (∑ i : Fin k, (((u.map (scaledEntry Du)).getD i.val 0 : ℤ) : ℚ) *
          (((v.map (scaledEntry Dv)).getD i.val 0 : ℤ) : ℚ)) =
        ((Du : ℚ) * (Dv : ℚ)) * ∑ i : Fin k, u.getD i.val 0 * v.getD i.val 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiu : i.val < u.length := hu ▸ i.isLt
    have hiv : i.val < v.length := hv ▸ i.isLt
    rw [List.getD_map_of_lt _ u 0 0 hiu, List.getD_map_of_lt _ v 0 0 hiv,
      scaledEntry_cast (den_dvd_prodDenList (List.getD_mem 0 hiu)),
      scaledEntry_cast (den_dvd_prodDenList (List.getD_mem 0 hiv))]
    ring
  rw [hsum_eq]
  exact mul_div_cancel_left₀ _ (mul_ne_zero hDu_ne hDv_ne)

private def matMulVecList (m n : ℕ) (M : List (List ℚ)) (v : List ℚ) : List ℚ :=
  (List.range m).map fun i => ratListDot n ((M.getD i []).take n) (v.take n)

private def vecMulMatList (m n : ℕ) (u : List ℚ) (M : List (List ℚ)) : List ℚ :=
  (List.range n).map fun j =>
    ratListDot m (u.take m) ((List.range m).map fun i => (M.getD i []).getD j 0)

private def argmaxListRat (m : ℕ) (l : List ℚ) : ℕ :=
  ((List.range m).find? fun k =>
    (List.range m).all fun k' => decide (l.getD k' 0 ≤ l.getD k 0)).getD 0

private def mixPureListRat (m : ℕ) (α : ℚ) (z : List ℚ) (idx : ℕ) : List ℚ :=
  (List.range m).map fun k => (1 - α) * z.getD k 0 + if k = idx then α else 0

private def bbmRefineOrientedList (m n : ℕ) (matA matB : List (List ℚ))
    (xL yL : List ℚ) : StrategyPair :=
  let Ay := matMulVecList m n matA yL
  let By := matMulVecList m n matB yL
  let u₁ := ratListDot m (xL.take m) Ay
  let u₂ := ratListDot m (xL.take m) By
  let i₁ := argmaxListRat m Ay
  let g₁ := Ay.getD i₁ 0 - u₁
  if g₁ ≤ bbmRatApproxBound then ⟨xL.take m, yL.take n⟩
  else
    let α : ℚ := if g₁ ≤ 9 / 20 then 3 / 5 else 1
    let xHat := mixPureListRat m α xL i₁
    let xHatB := vecMulMatList m n xHat matB
    let j₂ := argmaxListRat n xHatB
    let xStarB := vecMulMatList m n xL matB
    let d := xStarB.getD j₂ 0 - u₂
    let δ := bbmAdaptiveDeltaRat α g₁ d
    ⟨xHat, mixPureListRat n δ yL j₂⟩

private def transposeRatList (m n : ℕ) (M : List (List ℚ)) : List (List ℚ) :=
  (List.range n).map fun j => (List.range m).map fun i => (M.getD i []).getD j 0

/-- Polynomial-time `MultiTapeTM` Bosse–Byrka–Markakis refinement map: given a well-formed
`BimatrixCode` and a rational strategy pair for its auxiliary zero-sum difference game, computes the
refined rational strategy pair achieving `(73 / 200)` (`< 3 / 8`) additive approximation. -/
def bbmRefineFromZeroSum (inp : BimatrixZeroSumInput) : StrategyPair :=
  let c := inp.code
  if c.wellFormedB && decide (inp.zeroSumEq.x.length = c.rows) &&
      decide (inp.zeroSumEq.y.length = c.cols) then
    let m := c.rows
    let n := c.cols
    let xL := inp.zeroSumEq.x
    let yL := inp.zeroSumEq.y
    let Ay := matMulVecList m n c.matA yL
    let xB := vecMulMatList m n xL c.matB
    let By := matMulVecList m n c.matB yL
    let g₁ := Ay.getD (argmaxListRat m Ay) 0 - ratListDot m (xL.take m) Ay
    let g₂ := xB.getD (argmaxListRat n xB) 0 - ratListDot m (xL.take m) By
    if g₂ ≤ g₁ then bbmRefineOrientedList m n c.matA c.matB xL yL
    else
      let p := bbmRefineOrientedList n m
        (transposeRatList m n c.matB) (transposeRatList m n c.matA) yL xL
      ⟨p.y, p.x⟩
  else ⟨[], []⟩

@[local fun_prop]
private theorem prodDenList_polytime {α : Type} {encIn : α ↪ List Bool}
    {l : α → List ℚ} (hl : ComputableInPolyTime l encIn (encList encRat)) :
    ComputableInPolyTime (fun x => prodDenList (l x)) encIn encIntBin := by
  unfold prodDenList
  fun_prop

@[local fun_prop]
private theorem ratListDot_polytime {α : Type} {encIn : α ↪ List Bool}
    {k : α → ℕ} {u v : α → List ℚ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hu : ComputableInPolyTime u encIn (encList encRat))
    (hv : ComputableInPolyTime v encIn (encList encRat)) :
    ComputableInPolyTime (fun x => ratListDot (k x) (u x) (v x)) encIn encRat := by
  polytime [ratListDot]

@[local fun_prop]
private theorem matMulVecList_polytime {α : Type} {encIn : α ↪ List Bool}
    {m n : α → ℕ} {M : α → List (List ℚ)} {v : α → List ℚ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hM : ComputableInPolyTime M encIn (encList (encList encRat)))
    (hv : ComputableInPolyTime v encIn (encList encRat)) :
    ComputableInPolyTime (fun x => matMulVecList (m x) (n x) (M x) (v x)) encIn
      (encList encRat) := by
  polytime [matMulVecList]

@[local fun_prop]
private theorem vecMulMatList_polytime {α : Type} {encIn : α ↪ List Bool}
    {m n : α → ℕ} {u : α → List ℚ} {M : α → List (List ℚ)}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hu : ComputableInPolyTime u encIn (encList encRat))
    (hM : ComputableInPolyTime M encIn (encList (encList encRat))) :
    ComputableInPolyTime (fun x => vecMulMatList (m x) (n x) (u x) (M x)) encIn
      (encList encRat) := by
  polytime [vecMulMatList]

@[local fun_prop]
private theorem argmaxListRat_polytime {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {l : α → List ℚ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hl : ComputableInPolyTime l encIn (encList encRat)) :
    ComputableInPolyTime (fun x => argmaxListRat (m x) (l x)) encIn encUnary := by
  polytime [argmaxListRat]

@[local fun_prop]
private theorem mixPureListRat_polytime {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {w : α → ℚ} {z : α → List ℚ} {idx : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hw : ComputableInPolyTime w encIn encRat)
    (hz : ComputableInPolyTime z encIn (encList encRat))
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => mixPureListRat (m x) (w x) (z x) (idx x)) encIn
      (encList encRat) := by
  polytime [mixPureListRat]

@[local fun_prop]
private theorem transposeRatList_polytime {α : Type} {encIn : α ↪ List Bool}
    {m n : α → ℕ} {M : α → List (List ℚ)}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hM : ComputableInPolyTime M encIn (encList (encList encRat))) :
    ComputableInPolyTime (fun x => transposeRatList (m x) (n x) (M x)) encIn
      (encList (encList encRat)) := by
  polytime [transposeRatList]

@[local fun_prop]
private theorem bbmRefineOrientedList_polytime {α : Type} {encIn : α ↪ List Bool}
    {m n : α → ℕ} {matA matB : α → List (List ℚ)} {xL yL : α → List ℚ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hA : ComputableInPolyTime matA encIn (encList (encList encRat)))
    (hB : ComputableInPolyTime matB encIn (encList (encList encRat)))
    (hxL : ComputableInPolyTime xL encIn (encList encRat))
    (hyL : ComputableInPolyTime yL encIn (encList encRat)) :
    ComputableInPolyTime
      (fun x => bbmRefineOrientedList (m x) (n x) (matA x) (matB x) (xL x) (yL x))
      encIn encWitness := by
  simp only [bbmRefineOrientedList, bbmAdaptiveDeltaRat, max_def]
  fun_prop

/-- **`bbmRefineFromZeroSum` is computable in polynomial time on a multi-tape Turing machine.** -/
@[fun_prop]
theorem bbmRefineFromZeroSum_polytime :
    ComputableInPolyTime bbmRefineFromZeroSum encBimatrixZeroSumInput encWitness := by
  have hwf : ComputableInPolyTime (fun inp : BimatrixZeroSumInput => inp.code.wellFormedB)
      encBimatrixZeroSumInput encBool := wellFormedB_polytime.comp (by polytime)
  have hrows : ComputableInPolyTime (fun inp : BimatrixZeroSumInput => inp.code.rows)
      encBimatrixZeroSumInput encUnary := codeRows_polytime.comp (by polytime)
  have hcols : ComputableInPolyTime (fun inp : BimatrixZeroSumInput => inp.code.cols)
      encBimatrixZeroSumInput encUnary := codeCols_polytime.comp (by polytime)
  have hguard : ComputableInPolyTime (fun inp : BimatrixZeroSumInput =>
      inp.code.wellFormedB && decide (inp.zeroSumEq.x.length = inp.code.rows) &&
        decide (inp.zeroSumEq.y.length = inp.code.cols)) encBimatrixZeroSumInput encBool :=
    bool_and' (bool_and' hwf (decide_eq' (by polytime) hrows)) (decide_eq' (by polytime) hcols)
  exact (hguard.ite' (by fun_prop) (const (⟨[], []⟩ : StrategyPair))).of_enc_eq fun _ => rfl

private lemma matMulVecList_getD {m n : ℕ} {M : List (List ℚ)} {v : List ℚ}
    (hrows : ∀ r ∈ M, r.length = n) (hMlen : M.length = m) (hv : v.length = n) (i : Fin m) :
    (matMulVecList m n M v).getD i.val 0 =
      ((Matrix.of fun (a : Fin m) (b : Fin n) => (M.getD a.val []).getD b.val 0) *ᵥ
        fun b : Fin n => v.getD b.val 0) i := by
  have hiM : i.val < M.length := hMlen ▸ i.isLt
  have hrlen : (M.getD i.val []).length = n := hrows _ (List.getD_mem [] hiM)
  rw [matMulVecList, List.getD_map_range _ 0 i.isLt, List.take_of_length_le hrlen.le,
    List.take_of_length_le hv.le, ratListDot_eq_sum hrlen hv]
  rfl

private lemma vecMulMatList_getD {m n : ℕ} {u : List ℚ} {M : List (List ℚ)}
    (hu : u.length = m) (j : Fin n) :
    (vecMulMatList m n u M).getD j.val 0 =
      ((fun a : Fin m => u.getD a.val 0) ᵥ*
        Matrix.of fun (a : Fin m) (b : Fin n) => (M.getD a.val []).getD b.val 0) j := by
  rw [vecMulMatList, List.getD_map_range _ 0 j.isLt, List.take_of_length_le hu.le,
    ratListDot_eq_sum hu (by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_map_range _ 0 i.isLt]
  rfl

private lemma argmaxListRat_eq_argmaxFinRat {m : ℕ} [NeZero m] (l : List ℚ) :
    argmaxListRat m l = (argmaxFinRat (fun i : Fin m => l.getD i.val 0)).val := by
  let predL : ℕ → Bool := fun k =>
    (List.range m).all fun k' => decide (l.getD k' 0 ≤ l.getD k 0)
  let predF : ℕ → Bool := fun k =>
    (List.range m).all fun k' =>
      if hk : k < m then
        if hk' : k' < m then decide (l.getD k' 0 ≤ l.getD k 0) else true
      else false
  have hfind_congr : (List.range m).find? predL = (List.range m).find? predF := by
    refine List.find?_congr rfl fun k hk => ?_
    have hk_lt : k < m := List.mem_range.1 hk
    simp only [predL, predF, hk_lt, ↓reduceDIte]
    refine all_congr_mem fun k' hk' => ?_
    simp [List.mem_range.1 hk']
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_max_image (fun i : Fin m => l.getD i.val 0) hne
  have hex : ∃ x ∈ List.range m, predF x = true := ⟨i₀.val, List.mem_range.2 i₀.isLt, by
    simp only [predF, List.all_eq_true, List.mem_range, i₀.isLt, ↓reduceDIte]
    intro k' hk'
    simp only [hk', ↓reduceDIte, decide_eq_true_eq]
    exact hi₀ ⟨k', hk'⟩ (Finset.mem_univ _)⟩
  obtain ⟨k, hfindF⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
  have hk_lt : k < m := List.mem_range.1 (List.mem_of_find?_eq_some hfindF)
  dsimp only [argmaxListRat, argmaxFinRat]
  change ((List.range m).find? predL).getD 0 =
    (if h : ((List.range m).find? predF).getD 0 < m then
      (⟨((List.range m).find? predF).getD 0, h⟩ : Fin m) else ⟨0, NeZero.pos m⟩).val
  rw [hfind_congr, hfindF]
  simp [hk_lt]

private lemma bbmRefineOrientedList_eq_rat {m n : ℕ} [NeZero m] [NeZero n]
    {matA matB : List (List ℚ)} {xL yL : List ℚ}
    (hAlen : matA.length = m) (hBlen : matB.length = m)
    (hArows : ∀ r ∈ matA, r.length = n) (hBrows : ∀ r ∈ matB, r.length = n)
    (hx : xL.length = m) (hy : yL.length = n) :
    let A : Matrix (Fin m) (Fin n) ℚ := fun i j => (matA.getD i.val []).getD j.val 0
    let B : Matrix (Fin m) (Fin n) ℚ := fun i j => (matB.getD i.val []).getD j.val 0
    let xS : Fin m → ℚ := fun i => xL.getD i.val 0
    let yS : Fin n → ℚ := fun j => yL.getD j.val 0
    let out := bbmRefineOrientedList m n matA matB xL yL
    let p := bbmRefineOrientedRat A B xS yS
    out.x.length = m ∧ out.y.length = n ∧
      (∀ i : Fin m, out.x.getD i.val 0 = p.1 i) ∧
      (∀ j : Fin n, out.y.getD j.val 0 = p.2 j) := by
  intro A B xS yS out p
  have hAy_len : (matMulVecList m n matA yL).length = m := by simp [matMulVecList]
  have hBy_len : (matMulVecList m n matB yL).length = m := by simp [matMulVecList]
  have hAy_eq : (fun i : Fin m => (matMulVecList m n matA yL).getD i.val 0) = A *ᵥ yS :=
    funext (matMulVecList_getD hArows hAlen hy)
  have hBy_eq : (fun i : Fin m => (matMulVecList m n matB yL).getD i.val 0) = B *ᵥ yS :=
    funext (matMulVecList_getD hBrows hBlen hy)
  have hu₁_eq : ratListDot m (xL.take m) (matMulVecList m n matA yL) = xS ⬝ᵥ (A *ᵥ yS) := by
    rw [List.take_of_length_le hx.le, ratListDot_eq_sum hx hAy_len, ← hAy_eq]
    rfl
  have hu₂_eq : ratListDot m (xL.take m) (matMulVecList m n matB yL) = xS ⬝ᵥ (B *ᵥ yS) := by
    rw [List.take_of_length_le hx.le, ratListDot_eq_sum hx hBy_len, ← hBy_eq]
    rfl
  have hi₁_eq : argmaxListRat m (matMulVecList m n matA yL) = (argmaxFinRat (A *ᵥ yS)).val := by
    rw [argmaxListRat_eq_argmaxFinRat, hAy_eq]
  have hg₁_eq : (matMulVecList m n matA yL).getD
      (argmaxListRat m (matMulVecList m n matA yL)) 0 -
      ratListDot m (xL.take m) (matMulVecList m n matA yL) =
      (A *ᵥ yS) (argmaxFinRat (A *ᵥ yS)) - xS ⬝ᵥ (A *ᵥ yS) := by
    rw [hi₁_eq, hu₁_eq]
    exact congrArg (· - _) (congrFun hAy_eq (argmaxFinRat (A *ᵥ yS)))
  dsimp only [out, p, bbmRefineOrientedList, bbmRefineOrientedRat]
  rw [hg₁_eq]
  set g₁ := (A *ᵥ yS) (argmaxFinRat (A *ᵥ yS)) - xS ⬝ᵥ (A *ᵥ yS)
  by_cases hle : g₁ ≤ bbmRatApproxBound
  · simp only [hle, ↓reduceIte, List.take_of_length_le hx.le, List.take_of_length_le hy.le]
    exact ⟨hx, hy, fun _ => rfl, fun _ => rfl⟩
  · simp only [hle, ↓reduceIte]
    set α : ℚ := if g₁ ≤ 9 / 20 then 3 / 5 else 1
    set i₁ : Fin m := argmaxFinRat (A *ᵥ yS)
    have hxHat_len : (mixPureListRat m α xL i₁.val).length = m := by simp [mixPureListRat]
    have hxHat_eq : ∀ i : Fin m, (mixPureListRat m α xL i₁.val).getD i.val 0 =
        mixPureRat α xS i₁ i := fun i => by
      rw [mixPureListRat, List.getD_map_range _ 0 i.isLt, mixPureRat]
      simp only [Fin.ext_iff]
      rfl
    have hxHat_fun : (fun i : Fin m => (mixPureListRat m α xL i₁.val).getD i.val 0) =
        mixPureRat α xS i₁ := funext hxHat_eq
    have hxHatB_len : (vecMulMatList m n (mixPureListRat m α xL i₁.val) matB).length = n := by
      simp [vecMulMatList]
    have hxHatB_eq : (fun j : Fin n =>
        (vecMulMatList m n (mixPureListRat m α xL i₁.val) matB).getD j.val 0) =
        mixPureRat α xS i₁ ᵥ* B := by
      ext j
      rw [vecMulMatList_getD hxHat_len j, hxHat_fun]
      rfl
    have hj₂_eq : argmaxListRat n (vecMulMatList m n (mixPureListRat m α xL i₁.val) matB) =
        (argmaxFinRat (mixPureRat α xS i₁ ᵥ* B)).val := by
      rw [argmaxListRat_eq_argmaxFinRat, hxHatB_eq]
    set j₂ : Fin n := argmaxFinRat (mixPureRat α xS i₁ ᵥ* B)
    have hd_eq : (vecMulMatList m n xL matB).getD j₂.val 0 -
        ratListDot m (xL.take m) (matMulVecList m n matB yL) = (xS ᵥ* B) j₂ - xS ⬝ᵥ (B *ᵥ yS) := by
      rw [vecMulMatList_getD hx j₂, hu₂_eq]
      rfl
    rw [hi₁_eq, hj₂_eq, hd_eq]
    refine ⟨hxHat_len, by simp [mixPureListRat], hxHat_eq, fun j => ?_⟩
    rw [mixPureListRat, List.getD_map_range _ 0 j.isLt, mixPureRat]
    simp only [Fin.ext_iff]
    rfl

private lemma transposeRatList_spec (m n : ℕ) (M : List (List ℚ)) :
    (transposeRatList m n M).length = n ∧
      (∀ r ∈ transposeRatList m n M, r.length = m) ∧
      (fun (j : Fin n) (i : Fin m) =>
        ((transposeRatList m n M).getD j.val []).getD i.val 0) =
        (Matrix.of fun (i : Fin m) (j : Fin n) => (M.getD i.val []).getD j.val 0)ᵀ := by
  refine ⟨by simp [transposeRatList], fun r hr => ?_, ?_⟩
  · rcases List.mem_map.1 hr with ⟨_, _, rfl⟩
    simp
  · ext j i
    simp only [transposeRatList, transpose_apply, of_apply]
    rw [List.getD_map_range _ [] j.isLt, List.getD_map_range _ 0 i.isLt]

private lemma bbmRefineFromZeroSum_swapped_spec {c : BimatrixCode} [NeZero c.rows] [NeZero c.cols]
    {xL yL : List ℚ} (hxlen : xL.length = c.rows) (hylen : yL.length = c.cols)
    (hmain :
      let xS : Fin c.rows → ℚ := fun i => xL.getD i.val 0
      let yS : Fin c.cols → ℚ := fun j => yL.getD j.val 0
      let p := bbmRefineOrientedRat c.toMatBᵀ c.toMatAᵀ yS xS
      c.toGame.IsApproxNash (bbmRatApproxBound : ℝ) (fun i => (p.2 i : ℝ)) (fun j => (p.1 j : ℝ))) :
    let out := bbmRefineOrientedList c.cols c.rows
      (transposeRatList c.rows c.cols c.matB) (transposeRatList c.rows c.cols c.matA) yL xL
    out.y.length = c.rows ∧ out.x.length = c.cols ∧
      c.toGame.IsApproxNash (bbmRatApproxBound : ℝ) (strategyVec out.y) (strategyVec out.x) := by
  obtain ⟨hTB_len, hTB_rows, hTB_mat⟩ := transposeRatList_spec c.rows c.cols c.matB
  obtain ⟨hTA_len, hTA_rows, hTA_mat⟩ := transposeRatList_spec c.rows c.cols c.matA
  obtain ⟨hlx, hly, hgx, hgy⟩ :=
    bbmRefineOrientedList_eq_rat hTB_len hTA_len hTB_rows hTA_rows hylen hxlen
  rw [hTB_mat, hTA_mat] at hgx hgy
  have hsx : strategyVec (bbmRefineOrientedList c.cols c.rows
      (transposeRatList c.rows c.cols c.matB) (transposeRatList c.rows c.cols c.matA) yL xL).y =
      fun i => ((bbmRefineOrientedRat c.toMatBᵀ c.toMatAᵀ (fun j => yL.getD j.val 0)
        (fun i => xL.getD i.val 0)).2 i : ℝ) :=
    funext fun i => by
      rw [strategyVec_apply, hgy i]
      rfl
  have hsy : strategyVec (bbmRefineOrientedList c.cols c.rows
      (transposeRatList c.rows c.cols c.matB) (transposeRatList c.rows c.cols c.matA) yL xL).x =
      fun j => ((bbmRefineOrientedRat c.toMatBᵀ c.toMatAᵀ (fun j => yL.getD j.val 0)
        (fun i => xL.getD i.val 0)).1 j : ℝ) :=
    funext fun j => by
      rw [strategyVec_apply, hgx j]
      rfl
  exact ⟨hly, hlx, hsx ▸ hsy ▸ hmain⟩

private lemma ratListDot_matMulVecList {m n : ℕ} {M : List (List ℚ)} {xL yL : List ℚ}
    (hMlen : M.length = m) (hMrows : ∀ r ∈ M, r.length = n)
    (hx : xL.length = m) (hy : yL.length = n) :
    ratListDot m (xL.take m) (matMulVecList m n M yL) =
      (fun i : Fin m => xL.getD i.val 0) ⬝ᵥ
        ((Matrix.of fun (a : Fin m) (b : Fin n) => (M.getD a.val []).getD b.val 0) *ᵥ
          fun b : Fin n => yL.getD b.val 0) := by
  have hlen : (matMulVecList m n M yL).length = m := by simp [matMulVecList]
  have heq : (fun i : Fin m => (matMulVecList m n M yL).getD i.val 0) =
      (Matrix.of fun (a : Fin m) (b : Fin n) => (M.getD a.val []).getD b.val 0) *ᵥ
        fun b : Fin n => yL.getD b.val 0 :=
    funext (matMulVecList_getD hMrows hMlen hy)
  rw [List.take_of_length_le hx.le, ratListDot_eq_sum hx hlen, ← heq]
  rfl

/-- **Soundness of `bbmRefineFromZeroSum`**: whenever `inp.code` is well-formed with payoffs in
`[0, 1]` and `inp.zeroSumEq` has lengths `(rows, cols)` and induces a Nash equilibrium of
`inp.code.toGame.zeroSumDiff`, `bbmRefineFromZeroSum inp` produces a `(73 / 200)`-approximate
(`< 3 / 8`) Nash equilibrium of `inp.code.toGame`. -/
theorem bbmRefineFromZeroSum_isApproxNash {inp : BimatrixZeroSumInput}
    (hc : inp.code.WellFormed)
    (hA : ∀ i j, inp.code.toMatA i j ∈ Set.Icc (0 : ℚ) 1)
    (hB : ∀ i j, inp.code.toMatB i j ∈ Set.Icc (0 : ℚ) 1)
    (hxlen : inp.zeroSumEq.x.length = inp.code.rows)
    (hylen : inp.zeroSumEq.y.length = inp.code.cols)
    (hzs : inp.code.toGame.zeroSumDiff.IsNash
      (strategyVec inp.zeroSumEq.x) (strategyVec inp.zeroSumEq.y)) :
    let out := bbmRefineFromZeroSum inp
    out.x.length = inp.code.rows ∧ out.y.length = inp.code.cols ∧
      inp.code.toGame.IsApproxNash (bbmRatApproxBound : ℝ)
        (strategyVec out.x) (strategyVec out.y) := by
  set c := inp.code
  set xL := inp.zeroSumEq.x
  set yL := inp.zeroSumEq.y
  have hwfB : c.wellFormedB = true := (wellFormed_iff_wellFormedB c).1 hc
  obtain ⟨hrows, hcols, hBlen, hArows, hBrows⟩ := hc
  have : NeZero c.rows := ⟨hrows.ne'⟩
  have : NeZero c.cols := ⟨hcols.ne'⟩
  set xS : Fin c.rows → ℚ := fun i => xL.getD i.val 0
  set yS : Fin c.cols → ℚ := fun j => yL.getD j.val 0
  have hmain := isApproxNash_bbmRefineRat c.toMatA c.toMatB hA hB (xStar := xS) (yStar := yS) hzs
  have hAy_eq : (fun i : Fin c.rows => (matMulVecList c.rows c.cols c.matA yL).getD i.val 0) =
      c.toMatA *ᵥ yS := funext (matMulVecList_getD hArows rfl hylen)
  have hxB_eq : (fun j : Fin c.cols => (vecMulMatList c.rows c.cols xL c.matB).getD j.val 0) =
      xS ᵥ* c.toMatB := funext (vecMulMatList_getD hxlen)
  have hu₁_eq : ratListDot c.rows (xL.take c.rows) (matMulVecList c.rows c.cols c.matA yL) =
      xS ⬝ᵥ (c.toMatA *ᵥ yS) := ratListDot_matMulVecList rfl hArows hxlen hylen
  have hu₂_eq : ratListDot c.rows (xL.take c.rows) (matMulVecList c.rows c.cols c.matB yL) =
      xS ⬝ᵥ (c.toMatB *ᵥ yS) := ratListDot_matMulVecList hBlen hBrows hxlen hylen
  have hg₁_eq : (matMulVecList c.rows c.cols c.matA yL).getD
      (argmaxListRat c.rows (matMulVecList c.rows c.cols c.matA yL)) 0 -
      ratListDot c.rows (xL.take c.rows) (matMulVecList c.rows c.cols c.matA yL) =
      (c.toMatA *ᵥ yS) (argmaxFinRat (c.toMatA *ᵥ yS)) - xS ⬝ᵥ (c.toMatA *ᵥ yS) := by
    rw [argmaxListRat_eq_argmaxFinRat, hAy_eq, hu₁_eq]
    exact congrArg (· - _) (congrFun hAy_eq (argmaxFinRat (c.toMatA *ᵥ yS)))
  have hg₂_eq : (vecMulMatList c.rows c.cols xL c.matB).getD
      (argmaxListRat c.cols (vecMulMatList c.rows c.cols xL c.matB)) 0 -
      ratListDot c.rows (xL.take c.rows) (matMulVecList c.rows c.cols c.matB yL) =
      (xS ᵥ* c.toMatB) (argmaxFinRat (xS ᵥ* c.toMatB)) - xS ⬝ᵥ (c.toMatB *ᵥ yS) := by
    rw [argmaxListRat_eq_argmaxFinRat, hxB_eq, hu₂_eq]
    exact congrArg (· - _) (congrFun hxB_eq (argmaxFinRat (xS ᵥ* c.toMatB)))
  dsimp only [bbmRefineFromZeroSum]
  simp only [show inp.code.wellFormedB = true from hwfB,
    show inp.zeroSumEq.x.length = inp.code.rows from hxlen,
    show inp.zeroSumEq.y.length = inp.code.cols from hylen,
    decide_true, Bool.and_self, ↓reduceIte]
  dsimp only [c, xL, yL] at hg₁_eq hg₂_eq
  rw [hg₁_eq, hg₂_eq]
  dsimp only [bbmRefineRat, c] at hmain
  by_cases hcmp : (xS ᵥ* inp.code.toMatB) (argmaxFinRat (xS ᵥ* inp.code.toMatB)) -
      xS ⬝ᵥ (inp.code.toMatB *ᵥ yS) ≤
      (inp.code.toMatA *ᵥ yS) (argmaxFinRat (inp.code.toMatA *ᵥ yS)) -
      xS ⬝ᵥ (inp.code.toMatA *ᵥ yS)
  · simp only [hcmp, ↓reduceIte] at hmain ⊢
    obtain ⟨hlx, hly, hgx, hgy⟩ :=
      bbmRefineOrientedList_eq_rat (m := c.rows) (n := c.cols)
        rfl hBlen hArows hBrows hxlen hylen
    have hsx : strategyVec (bbmRefineOrientedList c.rows c.cols c.matA c.matB xL yL).x =
        fun i => ((bbmRefineOrientedRat c.toMatA c.toMatB xS yS).1 i : ℝ) :=
      funext fun i => by
        rw [strategyVec_apply, hgx i]
        rfl
    have hsy : strategyVec (bbmRefineOrientedList c.rows c.cols c.matA c.matB xL yL).y =
        fun j => ((bbmRefineOrientedRat c.toMatA c.toMatB xS yS).2 j : ℝ) :=
      funext fun j => by
        rw [strategyVec_apply, hgy j]
        rfl
    exact ⟨hlx, hly, hsx ▸ hsy ▸ hmain⟩
  · simp only [hcmp, ↓reduceIte] at hmain ⊢
    exact bbmRefineFromZeroSum_swapped_spec hxlen hylen hmain

end Cslib.GameTheory
