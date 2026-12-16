/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.TwinDH
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Computational.TwinDH.Strong
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum.Prime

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
* **Word-level Strong Twin-DH (`CslibFrontier.Crypto.Computational.TwinDH.Strong`) client checks:**
  - Framing/decoding and `twinDHFunctionOracle` on `schnorrDecodableGroups` (`d23`, order `11` mod
    `23`) for honest, cheating, out-of-group, and malformed queries.
  - Concrete `1`-query `IsOraclePPTOn` adversary, direct `IsPPTOn`/`CDHAdversary.IsPPT`
    certificates, and `Q = 1` CDH reduction bounds (`1 / 11 + 2 / 2 ^ n`).
  - Exact `0`-query guesser probability (`131 / 1331`) on `d23`, `(11 : ℝ≥0)⁻¹` lower bound, and
    non-vacuity refutations for `StrongTwinDH` on fixed group descriptions.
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

/-! ### Word-level Strong Twin-DH client checks (`TwinDH.Strong`) -/

section StrongTwinDHChecks

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private def oneQueryStrongAdv (F : DecodablePrimeOrderGroupFamily) :
    F.StrongTwinDHAdversary := fun x => do
  let _ ← queryTwinDHWord x.challengePublic x.leftPublic x.rightPublic
  return encTwinDHResponse ⟨x.leftPublic, x.rightPublic⟩

-- Wire codecs and `twinDHFunctionOracle` on `d23` (`x₁ = 3, x₂ = 7, y = 4`).
example :
    (queryTwinDHWord
        (schnorrDecodableGroups.encode d23
          ((4 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23))
        (schnorrDecodableGroups.encode d23
          (((3 * 4 : ZMod (schnorrDecodableGroups.order d23))) •
            schnorrDecodableGroups.generator d23))
        (schnorrDecodableGroups.encode d23
          (((7 * 4 : ZMod (schnorrDecodableGroups.order d23))) •
            schnorrDecodableGroups.generator d23))).run
      (fun req => pure (schnorrDecodableGroups.twinDHFunctionOracle d23
        ((3 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23)
        ((7 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23)
        req.2)) = pure true ∧
    (queryTwinDHWord (5 : ℕ).bits
        (schnorrDecodableGroups.encode d23 (schnorrDecodableGroups.generator d23))
        (schnorrDecodableGroups.encode d23 (schnorrDecodableGroups.generator d23))).run
      (fun req => pure (schnorrDecodableGroups.twinDHFunctionOracle d23
        ((3 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23)
        ((7 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23)
        req.2)) = pure false ∧
    schnorrDecodableGroups.twinDHFunctionOracle d23
      (schnorrDecodableGroups.generator d23) (schnorrDecodableGroups.generator d23) [] =
      encBool false ∧
    (queryTwinDHWord
        (schnorrDecodableGroups.encode d23
          ((4 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23))
        (schnorrDecodableGroups.encode d23
          (((3 * 4 : ZMod (schnorrDecodableGroups.order d23))) •
            schnorrDecodableGroups.generator d23))
        (schnorrDecodableGroups.encode d23 0)).run
      (fun req => pure (schnorrDecodableGroups.twinDHFunctionOracle d23
        ((3 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23)
        ((7 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23)
        req.2)) = pure false := by
  let g := schnorrDecodableGroups.generator d23
  let q := schnorrDecodableGroups.order d23
  have h5 : schnorrDecodableGroups.isElem (d23, (5 : ℕ).bits) = false :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have h5dec : schnorrDecodableGroups.decode d23 (5 : ℕ).bits = none :=
    schnorrDecodableGroups.decode_eq_none_iff.mpr
      ((schnorrDecodableGroups.isElem_eq_false_iff _ _).mp h5)
  have hhon : isTwinDH q g ((3 : ZMod q) • g) ((7 : ZMod q) • g)
      ⟨(4 : ZMod q) • g, ((3 * 4 : ZMod q)) • g, ((7 * 4 : ZMod q)) • g⟩ := by
    refine ⟨4, rfl, ?_, ?_⟩
    · dsimp only
      rw [mul_comm, mul_smul]
    · dsimp only
      rw [mul_comm, mul_smul]
  have hcheat : ¬ isTwinDH q g ((3 : ZMod q) • g) ((7 : ZMod q) • g)
      ⟨(4 : ZMod q) • g, ((3 * 4 : ZMod q)) • g, 0⟩ := by
    rintro ⟨y, hY, _, hZ₂⟩
    have hy : y = 4 := smul_left_injective (ZMod q) (schnorrDecodableGroups.generator_ne_zero d23)
      hY.symm
    subst hy
    have hz : ((7 * 4 : ZMod q)) = 0 := by
      have h0 : (0 : schnorrDecodableGroups.Carrier d23) = (0 : ZMod q) • g := (zero_smul _ _).symm
      rw [h0] at hZ₂
      exact smul_left_injective (ZMod q) (schnorrDecodableGroups.generator_ne_zero d23)
        (by simpa only [mul_comm, mul_smul] using hZ₂.symm)
    revert hz
    change ((7 * 4 : ZMod 11) ≠ 0)
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [DecodablePrimeOrderGroupFamily.run_queryTwinDHWord_real,
      DecodablePrimeOrderGroupFamily.twinDHOraclePred_encode, PFunctor.FreeM.pure_inj,
      realTwinDHOracle_eq_true_iff]
    exact hhon
  · simp only [DecodablePrimeOrderGroupFamily.run_queryTwinDHWord_real,
      schnorrDecodableGroups.twinDHOraclePred_of_decode_eq_none _ _ _ (Or.inl h5dec)]
  · exact schnorrDecodableGroups.twinDHFunctionOracle_of_ne _ _ _ (by decide)
  · simp only [DecodablePrimeOrderGroupFamily.run_queryTwinDHWord_real,
      DecodablePrimeOrderGroupFamily.twinDHOraclePred_encode, PFunctor.FreeM.pure_inj]
    rw [Bool.eq_false_iff, ne_eq, realTwinDHOracle_eq_true_iff]
    exact hcheat

-- Certified `1`-query `IsOraclePPTOn` adversary, `IsPPTOn`/`CDHAdversary.IsPPT` witnesses, and
-- concrete `Q = 1` Strong Twin-DH → WordCDH/CDH bounds on `d23` (`order d23 = 11`, nontrivial
-- for `n = 2` since `1 / 11 + 2 / 2 ^ 2 = 13 / 22 < 1`).
example (n : ℕ) :
    IsOraclePPTOn (encStrongTwinDHInput schnorrDecodableGroups.toPrimeOrderGroupFamily) encBits
      (oneQueryStrongAdv schnorrDecodableGroups) ∧
    IsPPTOn schnorrDecodableGroups.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x => schnorrDecodableGroups.strongTwinDHToCDHWord
        (oneQueryStrongAdv schnorrDecodableGroups) x.1 x.2) ∧
    (schnorrDecodableGroups.strongTwinDHToTypedCDH
      (oneQueryStrongAdv schnorrDecodableGroups)).IsPPT ∧
    (1 : ℝ≥0) / 11 + 2 / 2 ^ 2 < 1 ∧
    Game.succProbability (schnorrDecodableGroups.strongTwinDHWordGame (fun _ => PMF.pure d23)
      (oneQueryStrongAdv schnorrDecodableGroups) n) ≤
      Game.succProbability (schnorrDecodableGroups.toPrimeOrderGroupFamily.cdhWordGame
        (fun _ => PMF.pure d23) (schnorrDecodableGroups.strongTwinDHToCDHWord
          (oneQueryStrongAdv schnorrDecodableGroups)) n) + (1 : ℝ≥0) / 11 + 2 / 2 ^ n ∧
    Game.succProbability (schnorrDecodableGroups.strongTwinDHWordGame (fun _ => PMF.pure d23)
      (oneQueryStrongAdv schnorrDecodableGroups) n) ≤
      Game.succProbability (schnorrDecodableGroups.toPrimeOrderGroupFamily.cdhGame
        (fun _ => PMF.pure d23) (schnorrDecodableGroups.strongTwinDHToTypedCDH
          (oneQueryStrongAdv schnorrDecodableGroups)) n) + (1 : ℝ≥0) / 11 + 2 / 2 ^ n := by
  have hppt : IsOraclePPTOn
      (encStrongTwinDHInput schnorrDecodableGroups.toPrimeOrderGroupFamily) encBits
      (oneQueryStrongAdv schnorrDecodableGroups) := by
    realize_ppt [oneQueryStrongAdv]
  have hm : ∀ d ∈ (PMF.pure d23).support, 11 ≤ schnorrDecodableGroups.order d := fun d hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    rfl
  have hQ : ∀ d ∈ (PMF.pure d23).support,
      ∀ x₁ x₂ y : ZMod (schnorrDecodableGroups.order d),
        (oneQueryStrongAdv schnorrDecodableGroups
          ⟨n, d, schnorrDecodableGroups.encode d (x₁ • schnorrDecodableGroups.generator d),
            schnorrDecodableGroups.encode d (x₂ • schnorrDecodableGroups.generator d),
            schnorrDecodableGroups.encode d
              (y • schnorrDecodableGroups.generator d)⟩).IsQueryBounded 1 := by
    rintro d hd x₁ x₂ y
    rw [oneQueryStrongAdv]
    refine (OracleComp.IsCostBounded.bind ?_ fun _ => .pure _ 0)
    rw [queryTwinDHWord, OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  refine ⟨hppt, schnorrDecodableGroups.isPPTOn_strongTwinDHToCDHWord hppt,
    schnorrDecodableGroups.isPPT_strongTwinDHToTypedCDH hppt, by norm_num, ?_, ?_⟩
  · simpa using schnorrDecodableGroups.succProbability_strongTwinDHWordGame_le
      (fun _ => PMF.pure d23) (oneQueryStrongAdv schnorrDecodableGroups) (n := n) (m := 11)
      (Q := 1) (by decide) (by simpa using hm) (by simpa [PMF.support_pure] using hQ)
  · simpa using schnorrDecodableGroups.succProbability_strongTwinDHWordGame_le_cdhGame
      (fun _ => PMF.pure d23) (oneQueryStrongAdv schnorrDecodableGroups) (n := n) (m := 11)
      (Q := 1) (by decide) (by simpa using hm) (by simpa [PMF.support_pure] using hQ)

-- Exact `0`-query guesser probability (`131 / 1331`) on `d23` and non-vacuity refutations.
example (n : ℕ) (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    Game.succProbability (schnorrDecodableGroups.strongTwinDHWordExperiment n d23
      schnorrDecodableGroups.strongTwinDHZeroGuesser) = 131 / 1331 ∧
    (1 : ℝ≥0) / 11 ≤
      Game.succProbability (schnorrDecodableGroups.strongTwinDHWordGame (fun _ => PMF.pure d23)
        schnorrDecodableGroups.strongTwinDHZeroGuesser n) ∧
    ¬ schnorrDecodableGroups.StrongTwinDH (fun _ => PMF.pure d23) ∧
    ¬ F.StrongTwinDH (fun _ => PMF.pure d) := by
  have hexact : Game.succProbability (schnorrDecodableGroups.strongTwinDHWordExperiment n d23
      schnorrDecodableGroups.strongTwinDHZeroGuesser) = 131 / 1331 := by
    rw [schnorrDecodableGroups.succProbability_strongTwinDHWordExp_zeroGuesser]
    apply NNReal.eq
    change ((((11 : ℝ≥0) ^ 2 + 11 - 1 : ℝ≥0) / (11 : ℝ≥0) ^ 3 : ℝ≥0) : ℝ) = (131 : ℝ) / 1331
    rw [NNReal.coe_div, NNReal.coe_sub (by norm_num)]
    norm_num
  have hlow : (1 : ℝ≥0) / 11 ≤
      Game.succProbability (schnorrDecodableGroups.strongTwinDHWordGame (fun _ => PMF.pure d23)
        schnorrDecodableGroups.strongTwinDHZeroGuesser n) := by
    simpa [one_div] using
      schnorrDecodableGroups.inv_le_succProbability_strongTwinDHWordGame_zeroGuesser
        (fun _ => PMF.pure d23) (n := n) (M := 11)
        fun d hd => by
          simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
          subst hd
          rfl
  have hnot (F' : DecodablePrimeOrderGroupFamily) (d' : F'.Desc) :
      ¬ F'.StrongTwinDH (fun _ => PMF.pure d') := by
    intro hstrong
    have hneg := hstrong F'.strongTwinDHZeroGuesser F'.isOraclePPTOn_strongTwinDHZeroGuesser
    have hconst : Negligible (fun _ => (F'.order d' : ℝ≥0)⁻¹) :=
      negligible_of_le hneg fun k =>
        F'.inv_le_succProbability_strongTwinDHWordGame_zeroGuesser (fun _ => PMF.pure d')
          (n := k) (M := F'.order d') fun d'' hd'' => by
            simp only [PMF.support_pure, Set.mem_singleton_iff] at hd''
            subst hd''
            exact le_rfl
    exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (F'.prime_order d').ne_zero))
      hconst
  exact ⟨hexact, hlow, hnot schnorrDecodableGroups d23, hnot F d⟩

end StrongTwinDHChecks

end CslibFrontierTests.Crypto.TwinDH
