/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.TwinDH

/-!
# Twin Diffie–Hellman and Trapdoor Test: Concrete Executable and Boundary Tests

Executable `decide` and adaptive `ProbOracleComp` tests exercising `Cslib.Crypto.TwinDH`:

* **`ZMod 11` with non-identity generator `g = 2` (`x₁ = 3, x₂ = 7`, `X₁ = 6, X₂ = 3`):**
  - Honest triple `⟨8, 2, 1⟩` (`y = 4`) passes for all `11` scalars `r : ZMod 11`.
  - False-accept case 1 (`⟨8, 2, 9⟩`) passes for `0` scalars `r`.
  - False-accept case 2 (`⟨8, 5, 0⟩`) passes for the exact singleton `{4}` (`card = 1`).
  - Tight `Q = 3` batch (`⟨8, 5, 0⟩`, `⟨8, 5, 4⟩`, `⟨8, 5, 8⟩`): exact mismatch set `{4, 5, 10}`
    has cardinality `3 = Q` (showing the `Q / q` union bound is sharp).
* **Adaptive 3-query `ProbOracleComp` adversary over `ZMod 7`:** concrete `advZMod7` satisfying
  `IsQueryBounded 3`; evaluates against the all-`false` oracle `fun _ => false` (`PMF.pure false`)
  and disagrees with the trapdoor oracle on the exact scalar set `{0, 1, 6}` (`card = 3 ≤ 3`).
* **Negative boundary witnesses (`g = 0` over `ZMod 7` and composite modulus `ZMod 6`):**
  - For `g = 0` over `ZMod 7`, `trapdoorSecond 0 0 r s = 0` for all `r, s`, while
    `¬ isTwinDH 7 0 0 0 ⟨1, 0, 0⟩`.
  - Over composite `ZMod 6` (`g = 1, x₁ = 1, x₂ = 2`), zero divisors violate the `≤ 1` prime-order
    bound: false query `⟨1, 4, 2⟩` (`Z₁ - y * X₁ = 3`) passes for `{0, 2, 4}` (`card = 3 > 1`),
    and false query `⟨1, 3, 2⟩` (`Z₁ - y * X₁ = 2`) passes for `{0, 3}` (`card = 2 > 1`).
-/

public section

namespace CslibFrontierTests.Crypto.TwinDH

open Cslib Cslib.Crypto.TwinDH

/-- Concrete 3-query batch over `ZMod 11` hitting three distinct trapdoor scalars `{4, 5, 10}`. -/
@[expose] def batchZMod11 : Fin 3 → TwinQuery (ZMod 11)
  | 0 => ⟨8, 5, 0⟩
  | 1 => ⟨8, 5, 4⟩
  | 2 => ⟨8, 5, 8⟩

/-- Exact Trapdoor Test and tight `Q = 3` batch over `ZMod 11` with non-`1` generator `g = 2`
(`x₁ = 3, x₂ = 7`, so `X₁ = 6, X₂ = 3`): honest `⟨8, 2, 1⟩` passes for all `11` scalars, case 1
`⟨8, 2, 9⟩` passes for `0`, case 2 `⟨8, 5, 0⟩` passes for `{4}`, and `batchZMod11` hits
`{4, 5, 10}` (`card = 3 = Q`). -/
theorem twindh_zmod11_exact_and_tight_batch :
    trapdoorSecond (2 : ZMod 11) (3 • (2 : ZMod 11)) (4 : ZMod 11) (trapdoorShift 3 7 4) =
      7 • (2 : ZMod 11) ∧
    (Finset.univ.filter fun r : ZMod 11 =>
      trapdoorTestBool r (trapdoorShift (3 : ZMod 11) 7 r)
        (⟨8, 2, 1⟩ : TwinQuery (ZMod 11)) = true).card = 11 ∧
    (Finset.univ.filter fun r : ZMod 11 =>
      trapdoorTestBool r (trapdoorShift (3 : ZMod 11) 7 r)
        (⟨8, 2, 9⟩ : TwinQuery (ZMod 11)) = true).card = 0 ∧
    (Finset.univ.filter fun r : ZMod 11 =>
      trapdoorTestBool r (trapdoorShift (3 : ZMod 11) 7 r)
        (⟨8, 5, 0⟩ : TwinQuery (ZMod 11)) = true) = {4} ∧
    (Finset.univ.filter fun r : ZMod 11 =>
      ∃ i : Fin 3, trapdoorTestBool r (trapdoorShift (3 : ZMod 11) 7 r) (batchZMod11 i) = true) =
        {4, 5, 10} ∧
    (Finset.univ.filter fun r : ZMod 11 =>
      ∃ i : Fin 3,
        trapdoorTestBool r (trapdoorShift (3 : ZMod 11) 7 r) (batchZMod11 i) = true).card =
        3 := by
  decide

/-- Concrete adaptive 3-query `ProbOracleComp` adversary over `ZMod 7` that halts with `true` on
the first false-accepting query and otherwise continues through `⟨3, 2, 4⟩`, `⟨3, 2, 1⟩`, and
`⟨3, 2, 5⟩`. -/
def advZMod7 : ProbOracleComp (fun _ : TwinQuery (ZMod 7) => Bool) Bool := do
  if ← ProbOracleComp.query ⟨3, 2, 4⟩ then
    return true
  else if ← ProbOracleComp.query ⟨3, 2, 1⟩ then
    return true
  else
    ProbOracleComp.query ⟨3, 2, 5⟩

private theorem evalRun_advZMod7 (O : TwinQuery (ZMod 7) → Bool) :
    ProbComp.eval (advZMod7.run fun qry => pure (O qry)) =
      PMF.pure (O ⟨3, 2, 4⟩ || O ⟨3, 2, 1⟩ || O ⟨3, 2, 5⟩) := by
  unfold advZMod7
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, pure_bind]
  cases O ⟨3, 2, 4⟩ with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, pure_bind]
    cases O ⟨3, 2, 1⟩ with
    | true => simp
    | false => simp

/-- Executable verification of `advZMod7` over `ZMod 7` (`x₁ = 2, x₂ = 5`): each of the three
queried triples fails `isTwinDH 7 1 2 5`, `advZMod7.IsQueryBounded 3` holds, evaluating `advZMod7`
under the all-`false` oracle returns `PMF.pure false`, and the trapdoor oracle flips the output on
the exact scalar set `{0, 1, 6}` (`card = 3`). -/
theorem twindh_zmod7_adaptive_tree_decide :
    ¬ isTwinDH 7 (1 : ZMod 7) 2 5 ⟨3, 2, 4⟩ ∧
    ¬ isTwinDH 7 (1 : ZMod 7) 2 5 ⟨3, 2, 1⟩ ∧
    ¬ isTwinDH 7 (1 : ZMod 7) 2 5 ⟨3, 2, 5⟩ ∧
    advZMod7.IsQueryBounded 3 ∧
    ProbComp.eval (advZMod7.run fun _ => pure false) = PMF.pure false ∧
    (Finset.univ.filter fun r : ZMod 7 =>
      trapdoorTestBool r (trapdoorShift (2 : ZMod 7) 5 r) (⟨3, 2, 4⟩ : TwinQuery (ZMod 7)) ||
        trapdoorTestBool r (trapdoorShift (2 : ZMod 7) 5 r) (⟨3, 2, 1⟩ : TwinQuery (ZMod 7)) ||
        trapdoorTestBool r (trapdoorShift (2 : ZMod 7) 5 r) (⟨3, 2, 5⟩ : TwinQuery (ZMod 7))) =
      {0, 1, 6} ∧
    (Finset.univ.filter fun r : ZMod 7 =>
      trapdoorTestBool r (trapdoorShift (2 : ZMod 7) 5 r) (⟨3, 2, 4⟩ : TwinQuery (ZMod 7)) ||
        trapdoorTestBool r (trapdoorShift (2 : ZMod 7) 5 r) (⟨3, 2, 1⟩ : TwinQuery (ZMod 7)) ||
        trapdoorTestBool r (trapdoorShift (2 : ZMod 7) 5 r) (⟨3, 2, 5⟩ : TwinQuery (ZMod 7))).card =
      3 := by
  have hnot : ∀ z₂ : ZMod 7, ¬ isTwinDH 7 (1 : ZMod 7) 2 5 ⟨3, 2, z₂⟩ := by
    rintro z₂ ⟨y, hY, hZ₁, _⟩
    have hy : y = 3 := by simpa only [smul_eq_mul, mul_one] using hY.symm
    subst hy
    dsimp only at hZ₁
    exact absurd hZ₁ (by decide)
  have hqb : advZMod7.IsQueryBounded 3 := by
    refine OracleComp.IsCostBounded.liftBind (Sum.inr (⟨3, 2, 4⟩ : TwinQuery (ZMod 7)))
      _ 2 fun b₁ => ?_
    cases b₁ with
    | true => exact .pure true 2
    | false =>
      refine OracleComp.IsCostBounded.liftBind (Sum.inr (⟨3, 2, 1⟩ : TwinQuery (ZMod 7)))
        _ 1 fun b₂ => ?_
      cases b₂ with
      | true => exact .pure true 1
      | false =>
        simpa using ProbOracleComp.IsQueryBounded.query
          (spec := fun _ : TwinQuery (ZMod 7) => Bool) (⟨3, 2, 5⟩ : TwinQuery (ZMod 7))
  have hf : ProbComp.eval (advZMod7.run fun _ => pure false) = PMF.pure false := by
    rw [evalRun_advZMod7 (fun _ => false)]
    rfl
  exact ⟨hnot 4, hnot 1, hnot 5, hqb, hf, by decide, by decide⟩

/-- Negative boundary witnesses:
* Degenerate `g = 0` over `ZMod 7`: `trapdoorSecond 0 0 r s = 0` for all `r, s`, while
  `⟨1, 0, 0⟩` is not a Twin-DH triple.
* Composite modulus `ZMod 6` (`g = 1, x₁ = 1, x₂ = 2`): zero divisors break the prime-order `≤ 1`
  false-accept bound (`⟨1, 4, 2⟩` passes for `{0, 2, 4}`, `card = 3 > 1`; `⟨1, 3, 2⟩` passes for
  `{0, 3}`, `card = 2 > 1`), while neither query satisfies `isTwinDH`. -/
theorem twindh_negative_g_zero_and_zmod6 :
    (∀ r s : ZMod 7, trapdoorSecond (0 : ZMod 7) 0 r s = 0) ∧
    ¬ isTwinDH 7 (0 : ZMod 7) 0 0 ⟨1, 0, 0⟩ ∧
    ¬ isTwinDH 6 (1 : ZMod 6) 1 2 ⟨1, 4, 2⟩ ∧
    (Finset.univ.filter fun r : ZMod 6 =>
      trapdoorTestBool r (trapdoorShift (1 : ZMod 6) 2 r)
        (⟨1, 4, 2⟩ : TwinQuery (ZMod 6)) = true) = {0, 2, 4} ∧
    (Finset.univ.filter fun r : ZMod 6 =>
      trapdoorTestBool r (trapdoorShift (1 : ZMod 6) 2 r)
        (⟨1, 4, 2⟩ : TwinQuery (ZMod 6)) = true).card = 3 ∧
    ¬ isTwinDH 6 (1 : ZMod 6) 1 2 ⟨1, 3, 2⟩ ∧
    (Finset.univ.filter fun r : ZMod 6 =>
      trapdoorTestBool r (trapdoorShift (1 : ZMod 6) 2 r)
        (⟨1, 3, 2⟩ : TwinQuery (ZMod 6)) = true) = {0, 3} ∧
    (Finset.univ.filter fun r : ZMod 6 =>
      trapdoorTestBool r (trapdoorShift (1 : ZMod 6) 2 r)
        (⟨1, 3, 2⟩ : TwinQuery (ZMod 6)) = true).card = 2 := by
  refine ⟨by decide, ?_, ?_, by decide, by decide, ?_, by decide, by decide⟩
  · rintro ⟨y, hY, _, _⟩
    simp only [smul_zero] at hY
    exact absurd hY (by decide)
  · rintro ⟨y, hY, hZ₁, _⟩
    have hy : y = 1 := by simpa only [smul_eq_mul, mul_one] using hY.symm
    subst hy
    exact absurd hZ₁ (by decide)
  · rintro ⟨y, hY, hZ₁, _⟩
    have hy : y = 1 := by simpa only [smul_eq_mul, mul_one] using hY.symm
    subst hy
    exact absurd hZ₁ (by decide)

end CslibFrontierTests.Crypto.TwinDH
