/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Randomized
import CslibFrontier.Foundations.Data.ENat.IInf

/-!
# Yao's minimax principle for decision trees

The distributional complexity `D^ν_ε(f)` of `f` for a distribution `ν` on the inputs is the least
depth of a deterministic decision tree that errs with probability at most `ε` on inputs drawn from
`ν` (`QueryComplexity.distributionalComplexity`), specializing
`Cslib.RandomizedCost.simplexDistributionalComplexity` to `DecisionTree.randomizedCost`.
**Yao's minimax principle** [Yao1977, vonNeumann1928] says that the randomized complexity is the
distributional complexity of a hardest distribution: `R_ε(f) = max_ν D^ν_ε(f)`
(`QueryComplexity.randomizedComplexity_eq_iSup_distributionalComplexity`,
`QueryComplexity.exists_distributionalComplexity_eq_randomizedComplexity`). Both the averaging
direction (`QueryComplexity.distributionalComplexity_le_randomizedComplexity`) and the minimax
direction (`QueryComplexity.exists_computes_of_forall_exists_distributionalError_le`) instantiate
the `StdSimplex` layer of `Cslib.RandomizedCost`.

## Main definitions

* `Cslib.QueryComplexity.distributionalComplexity`: the distributional complexity `D^ν_ε(f)`.

## Main results

* `Cslib.QueryComplexity.distributionalComplexity_le_randomizedComplexity`: `D^ν_ε(f) ≤ R_ε(f)`.
* `Cslib.QueryComplexity.exists_computes_of_forall_exists_distributionalError_le`: the converse
  for a fixed depth.
* `Cslib.QueryComplexity.randomizedComplexity_eq_iSup_distributionalComplexity`: **Yao's minimax
  principle**, `R_ε(f) = ⨆ ν, D^ν_ε(f)`.
* `Cslib.QueryComplexity.exists_distributionalComplexity_eq_randomizedComplexity`: some
  distribution is hardest.

## References

* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
* [J. von Neumann, *Zur Theorie der Gesellschaftsspiele*][vonNeumann1928]
-/

public section

open scoped NNReal

namespace Cslib

open Convexity RandomizedDecisionTree

namespace QueryComplexity

variable {ι β : Type*} {f : (ι → Bool) → β} {ν : StdSimplex ℝ (ι → Bool)} {ε : ℝ≥0} {d : ℕ}
  {t : DecisionTree ι β}

/-- The distributional complexity `D^ν_ε(f)`: the least depth of a decision tree that errs with
probability at most the nonnegative budget `ε` on inputs drawn from `ν`. The finite coordinate
space ensures that the underlying `ℕ∞` complexity is finite, so `ENat.toNat` is lossless. -/
-- Finiteness restricts the public domain to finite-complexity instances; `toNat` itself does not
-- require it.
@[expose, nolint unusedArguments]
noncomputable def distributionalComplexity [Finite ι] (ε : ℝ≥0) (ν : StdSimplex ℝ (ι → Bool))
    (f : (ι → Bool) → β) : ℕ :=
  ((DecisionTree.randomizedCost ι β).simplexDistributionalComplexity ε ν (fun x z => z = f x)).toNat

variable [Finite ι]

/-- Casting `distributionalComplexity ε ν f` to `ℕ∞` recovers the underlying
`RandomizedCost.simplexDistributionalComplexity` of `DecisionTree.randomizedCost`. -/
theorem coe_distributionalComplexity (ε : ℝ≥0) (ν : StdSimplex ℝ (ι → Bool))
    (f : (ι → Bool) → β) :
    (distributionalComplexity ε ν f : ℕ∞) =
      (DecisionTree.randomizedCost ι β).simplexDistributionalComplexity ε ν
        (fun x z => z = f x) :=
  ENat.natCast_toNat <| ne_top_of_le_ne_top (coe_randomizedComplexity ε f ▸ ENat.natCast_ne_top _)
    (RandomizedCost.simplexDistributionalComplexity_le_simplexComplexity ν)

theorem distributionalComplexity_le_depth (h : t.distributionalError ν f ≤ ε) :
    distributionalComplexity ε ν f ≤ t.depth :=
  ENat.natCast_le_natCast.mp <|
    (coe_distributionalComplexity ε ν f).trans_le
      (RandomizedCost.simplexDistributionalComplexity_le_cost h)

/-- For `ε ≥ 0` the distributional complexity is attained: some decision tree of depth
`D^ν_ε(f)` errs with probability at most `ε` on inputs drawn from `ν`. -/
theorem exists_distributionalError_le_depth_eq_distributionalComplexity
    (ν : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → β) : ∃ t : DecisionTree ι β,
      t.distributionalError ν f ≤ ε ∧ t.depth = distributionalComplexity ε ν f := by
  obtain ⟨t, ht, hd⟩ := RandomizedCost.exists_simplexDistributionalComplexity_eq
    (C := DecisionTree.randomizedCost ι β) (R := fun x z => z = f x) (ε := ε) ν
    (coe_distributionalComplexity ε ν f ▸ ENat.natCast_ne_top _)
  exact ⟨t, ht, ENat.natCast_inj.mp (hd.trans (coe_distributionalComplexity ε ν f).symm)⟩

/-- **The easy direction of Yao's principle**: `D^ν_ε(f) ≤ R_ε(f)` for every distribution `ν` on
the inputs. To bound `R_ε(f)` below, it suffices to find a distribution on which every shallow
decision tree errs often. -/
theorem distributionalComplexity_le_randomizedComplexity (ε : ℝ≥0) (ν : StdSimplex ℝ (ι → Bool))
    (f : (ι → Bool) → β) : distributionalComplexity ε ν f ≤ randomizedComplexity ε f :=
  ENat.natCast_le_natCast.mp <| by
    rw [coe_distributionalComplexity, coe_randomizedComplexity]
    exact RandomizedCost.simplexDistributionalComplexity_le_simplexComplexity ν

/-- **The hard direction of Yao's principle**, by the minimax theorem: if for every distribution
`ν` on the inputs some decision tree of depth at most `d` errs with probability at most `ε` on
inputs drawn from `ν`, then some randomized decision tree of depth at most `d` computes `f` with
error `ε`. -/
theorem exists_computes_of_forall_exists_distributionalError_le {ε : ℝ}
    (h : ∀ ν : StdSimplex ℝ (ι → Bool), ∃ t : DecisionTree ι β,
      t.depth ≤ d ∧ t.distributionalError ν f ≤ ε) :
    ∃ μ : RandomizedDecisionTree ι β, μ.Computes ε f ∧ μ.depth ≤ d :=
  StdSimplex.exists_maxCost_le_and_forall_errorProb_le DecisionTree.depth
    (fun t x => t.eval x = f x) h

/-- `R_ε(f) ≤ d` exactly when `D^ν_ε(f) ≤ d` for every distribution `ν` on the inputs. -/
theorem randomizedComplexity_le_iff_forall_distributionalComplexity_le :
    randomizedComplexity ε f ≤ d ↔
      ∀ ν : StdSimplex ℝ (ι → Bool), distributionalComplexity ε ν f ≤ d := by
  simp_rw [← ENat.natCast_le_natCast, coe_randomizedComplexity, coe_distributionalComplexity]
  exact RandomizedCost.simplexComplexity_le_iff_forall_simplexDistributionalComplexity_le

/-- **Yao's minimax principle**: the randomized decision tree complexity is the largest
distributional complexity over the distributions on the inputs, `R_ε(f) = ⨆ ν, D^ν_ε(f)`. -/
theorem randomizedComplexity_eq_iSup_distributionalComplexity (ε : ℝ≥0) (f : (ι → Bool) → β) :
    randomizedComplexity ε f = ⨆ ν : StdSimplex ℝ (ι → Bool), distributionalComplexity ε ν f :=
  Nat.eq_ciSup_of_le_iff fun _ => randomizedComplexity_le_iff_forall_distributionalComplexity_le

/-- **Yao's minimax principle**, with a hardest distribution: some distribution `ν` on the inputs
has `D^ν_ε(f) = R_ε(f)`. -/
theorem exists_distributionalComplexity_eq_randomizedComplexity (ε : ℝ≥0) (f : (ι → Bool) → β) :
    ∃ ν : StdSimplex ℝ (ι → Bool), distributionalComplexity ε ν f = randomizedComplexity ε f := by
  obtain ⟨ν, hν⟩ := RandomizedCost.exists_simplexDistributionalComplexity_eq_simplexComplexity
    (C := DecisionTree.randomizedCost ι β) (R := fun x z => z = f x) (ε := ε)
  exact ⟨ν, ENat.natCast_inj.mp
    ((coe_distributionalComplexity ε ν f).trans (hν.trans (coe_randomizedComplexity ε f).symm))⟩

end QueryComplexity

end Cslib
