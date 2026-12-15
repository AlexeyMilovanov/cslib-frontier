/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.RandomFunctionHybrid
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete `BlockModeWithinCost` and `2`-query lazy-vs-fresh hybrid separation

Defines the shared cost-bounded block-mode resource class `BlockModeWithinCost` (for
`BlockModeAdversary` / `blockModeCost`, used across block-mode concrete bounds) and a certified
`2`-query repeated-input distinguisher `twoQueryRepeatDistinguisher` separating
`PRF.idealExperiment` from `freshStep` with exact advantage `1 - ((2 : ℝ≥0) ^ n)⁻¹` (an original
example comparing the exact distinguishing advantage against the general repetition-flag bound
`advantage_idealExperiment_freshStep_le`, which evaluates to `1`).

## Main definitions

* `Cslib.Crypto.BlockModeWithinCost`: cost-bounded resource class for typed block-mode adversary
  families (`IsCostBounded (blockModeCost (ℓ n)) (adversary n) K`).
* `Cslib.Crypto.twoQueryRepeatDistinguisher`: `2`-query distinguisher querying `(0 : BitString n)`
  twice and checking reply equality.

## Main results

* `Cslib.Crypto.isQueryBounded_twoQueryRepeatDistinguisher`: `2`-query budget certificate
  `IsQueryBounded 2`.
* `Cslib.Crypto.toOuterMeasure_repeated_freshStep_twoQueryRepeat`: exact probability `1` of
  triggering the repetition flag under `freshStep` (showing that the general
  `advantage_idealExperiment_freshStep_le` upper bound evaluates to `1`, whereas
  `advantage_twoQueryRepeatDistinguisher_eq` gives the strictly smaller exact advantage
  `1 - ((2 : ℝ≥0) ^ n)⁻¹`).
* `Cslib.Crypto.advantage_twoQueryRepeatDistinguisher_eq`: exact distinguishing advantage
  `1 - ((2 : ℝ≥0) ^ n)⁻¹`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 3.4.3 (Definition 3.22; cf. Section 3.6.3, Theorem 3.33; locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 4.4.2 (lazy random-function sampling).
-/

public section

namespace Cslib.Crypto

open Cslib.Probability
open scoped ENNReal NNReal

/-- Cost-bounded resource class for typed block-mode adversary families: at security parameter `n`,
`adversary n` encrypts at most `K` total blocks across queries of at most `ℓ n` blocks each. -/
@[expose] def BlockModeWithinCost (ℓ : ℕ → ℕ) (n K : ℕ)
    (adversary : ∀ m, BlockModeAdversary m) : Prop :=
  OracleComp.IsCostBounded (blockModeCost (ℓ n)) (adversary n) K

/-! ### Certified `2`-query distinguisher -/

/-- Explicit `2`-query random-function distinguisher querying `(0 : BitString n)` twice and
checking whether the two replies coincide. -/
def twoQueryRepeatDistinguisher (n : ℕ) : PRF.Adversary (BitString n) (BitString n) :=
  show ProbOracleComp (fun _ : BitString n => BitString n) Bool from do
    let y₁ ← ProbOracleComp.query (0 : BitString n)
    let y₂ ← ProbOracleComp.query (0 : BitString n)
    return decide (y₁ = y₂)

/-- `twoQueryRepeatDistinguisher n` makes at most `2` oracle queries. -/
theorem isQueryBounded_twoQueryRepeatDistinguisher (n : ℕ) :
    (twoQueryRepeatDistinguisher n).IsQueryBounded 2 :=
  OracleComp.IsCostBounded.bind
    (ProbOracleComp.IsQueryBounded.query (spec := fun _ : BitString n => BitString n)
      (0 : BitString n))
    fun _ =>
      OracleComp.IsCostBounded.bind
        (ProbOracleComp.IsQueryBounded.query (spec := fun _ : BitString n => BitString n)
          (0 : BitString n))
        fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Under `PRF.idealExperiment`, `twoQueryRepeatDistinguisher n` always outputs `true`. -/
private theorem eval_idealExperiment_twoQueryRepeatDistinguisher (n : ℕ) :
    ProbComp.eval (PRF.idealExperiment (twoQueryRepeatDistinguisher n)) = PMF.pure true := by
  rw [PRF.eval_idealExperiment, ← PMF.bind_const
    (PMF.uniformOfFintype (BitString n → BitString n)) (PMF.pure true)]
  refine PMF.bind_congr_on_support _ _ _ fun f _ => ?_
  simp [twoQueryRepeatDistinguisher, OracleComp.interpret_bind]

/-- Under fresh sampling `freshStep`, `twoQueryRepeatDistinguisher n` sets the repetition flag on
every execution (`toOuterMeasure {repeated = true} = 1`), so the general
`advantage_idealExperiment_freshStep_le` upper bound evaluates to `1` while the exact advantage
`1 - ((2 : ℝ≥0) ^ n)⁻¹` is strictly smaller (`15 / 16 < 1` at `n = 4`). -/
theorem toOuterMeasure_repeated_freshStep_twoQueryRepeat (n : ℕ) :
    (ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher n) ([], false)).toOuterMeasure
        {x | x.2.repeated = true} = 1 := by
  have hmap :
      ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher n) ([], false)).map
        (fun x => x.2.repeated)) = PMF.pure true := by
    simp only [twoQueryRepeatDistinguisher, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, freshStep, FlagState.repeated,
      PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def, List.lookup, beq_self_eq_true,
      Option.isSome_none, Bool.or_false, Option.isSome_some, Bool.or_true, PMF.bind_const]
  have hset : {x : Bool × FlagState n | x.2.repeated = true} =
      (fun x : Bool × FlagState n => x.2.repeated) ⁻¹' {true} := rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_pure_apply]
  simp

/-- Under fresh sampling `freshStep`, `twoQueryRepeatDistinguisher n` outputs `true` with exact
probability `(2 ^ n)⁻¹`. -/
private theorem eval_freshStep_twoQueryRepeatDistinguisher_true (n : ℕ) :
    ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher n)
      ([], false)).map Prod.fst) true = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have hdist :
      ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher n) ([], false)).map
        Prod.fst) =
      (PMF.uniformOfFintype (BitString n)).bind fun y₁ =>
        (PMF.uniformOfFintype (BitString n)).map fun y₂ => decide (y₁ = y₂) := by
    simp only [twoQueryRepeatDistinguisher, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, freshStep, PMF.map_bind,
      PMF.pure_map, PMF.bind_map, Function.comp_def]
    rfl
  rw [hdist]
  refine Probability.PMF.bind_apply_of_forall _ fun y₁ => ?_
  rw [show (fun y₂ : BitString n => decide (y₁ = y₂)) = fun y₂ => decide (y₂ = y₁) from
    funext fun _ => by simp only [eq_comm]]
  rw [Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply]
  simp

/-- `twoQueryRepeatDistinguisher n` achieves exact distinguishing advantage
`1 - ((2 : ℝ≥0) ^ n)⁻¹` between `PRF.idealExperiment` and `freshStep`. -/
theorem advantage_twoQueryRepeatDistinguisher_eq (n : ℕ) :
    Game.advantage (ProbComp.eval (PRF.idealExperiment (twoQueryRepeatDistinguisher n)))
        ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher n)
          ([], false)).map Prod.fst) =
      1 - ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [eval_idealExperiment_twoQueryRepeatDistinguisher, Game.advantage_pure_true_left,
    Game.failProbability_eq, Game.succProbability, eval_freshStep_twoQueryRepeatDistinguisher_true]
  simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]

end Cslib.Crypto
