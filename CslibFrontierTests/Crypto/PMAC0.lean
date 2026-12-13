/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.PRF.PMAC0.Security
import CslibFrontier.Crypto.Primitives.PRF.PMAC0.Update
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for PMAC0

Exercises `CslibFrontier.Crypto.Primitives.PRF.PMAC0`:
1. Finite `ZMod 5` tag evaluation, block update, mask aliasing at `ℓ = 6 > 5`, and two-query bound.
2. Deterministic `pmac0WordEval` and `pmac0WordUpdate` (partial block rejection, `2 ^ 40 ≡ 1 mod 5`,
   and width-zero boundary).
3. Masked-word aliasing, `pmac0TaggedWordValid` / `pmac0ResidueWordValid` / `pmac0MessageWordValid`
   rejection boundaries, and three-query `multiQueryGame` bound.
4. Real-game validity gating, modulus-zero boundary, and `pmac0OuterReduction` repeated-query
   cache behavior.
5. Shared-setup hybrid equalities for uniform strict oracle-PPT digest and outer reductions.
-/

namespace Cslib.Crypto.PRF.Tests

open Cslib.Probability
open scoped ENNReal

/-! ### 1. Finite `ZMod 5` PMAC0 evaluation, update, and collision bound -/

private def key : PMAC0Key 5 Unit Bool := ⟨1, (), true⟩

private def inner (_ : Unit) (a : ZMod 5) : BitString 1 := fun _ => decide (a = 3)

private def outer (k : Bool) (tag : BitString 1) : BitString 1 := tag + (fun _ => k)

private def message : {xs : List (ZMod 5) // xs.length ≤ 2} := ⟨[0, 1], by decide⟩

example : pmac0 inner outer key message 0 = false ∧
    pmac0Update inner outer outer key (pmac0 inner outer key message) (1 : Fin 2) 1 2 0 = true := by
  decide

-- Positions 1 and 6 agree modulo five for every mask key.
example (mask : ZMod 5) :
    pmac0MaskedBlock mask (0, (0 : Fin 6)) = pmac0MaskedBlock mask (0, (5 : Fin 6)) := by
  change 0 + ((1 : ℕ) : ZMod 5) * mask = 0 + ((6 : ℕ) : ZMod 5) * mask
  rw [show ((6 : ℕ) : ZMod 5) = ((1 : ℕ) : ZMod 5) by decide]

noncomputable local instance instFintypeBoundedResidueLists {ℓ : ℕ} :
    Fintype {xs : List (ZMod 5) // xs.length ≤ ℓ} :=
  (List.finite_length_le (ZMod 5) ℓ).fintype

private def twoQueries : Adversary {xs : List (ZMod 5) // xs.length ≤ 1} Bool :=
  collisionDistinguisher ⟨[0], by decide⟩ ⟨[1], by decide⟩

example (F₁ : Unit → ZMod 5 → BitString 2) (F₂ : Unit → BitString 2 → Bool) :
    ∃ (B₁ : Adversary (ZMod 5) (BitString 2)) (B₂ : Adversary (BitString 2) Bool),
      B₁.IsQueryBounded 2 ∧ B₂.IsQueryBounded 2 ∧
        (advantage (fun
          | ((mask, inner), outer) => pmac0 F₁ F₂ (⟨mask, inner, outer⟩ : PMAC0Key 5 Unit Unit))
          twoQueries : ENNReal) ≤
        advantage F₂ B₂ + ((advantage F₁ B₁ + 1 / 5) + 1 / 4) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hQ : twoQueries.IsQueryBounded 2 := isQueryBounded_collisionDistinguisher _ _
  obtain ⟨h₁, h₂, hAdv⟩ := advantage_pmac0_finite_le F₁ F₂ hQ
  refine ⟨_, _, h₁, h₂, ?_⟩
  norm_num [Nat.choose_self] at hAdv ⊢
  exact hAdv

/-! ### 2. Deterministic word evaluator and update -/

private def updateInner (_ word : List Bool) : List Bool :=
  [BitString.binaryValue word == 2 || BitString.binaryValue word == 3]

private def updateOuter (key digest : List Bool) : List Bool :=
  [key.headD false ^^ digest.headD false]

example :
    pmac0WordEval (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 3) (fun _ => 3)
      (fun _ word => word.drop 1) (fun _ digest => digest ++ [true])
      ⟨0, [true], [], [], [false, false, false, false, false, false]⟩ =
      [true, true, false] ∧
    pmac0WordEval (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 1) (fun _ => 1)
      (fun _ _ => [true]) (fun _ digest => digest)
      ⟨0, [true], [], [], [true]⟩ = [] ∧
    pmac0WordUpdate (fun _ => 5) (fun _ => 3) (fun _ => 1) (fun _ => 1)
      updateInner updateOuter updateOuter
      ⟨0, [true], [], [true], 1, [false, false, true], [false, true, false], [false]⟩ =
      [true] ∧
    pmac0WordUpdate (fun _ => 5) (fun _ => 3) (fun _ => 1) (fun _ => 1)
      updateInner updateOuter updateOuter
      ⟨0, [true], [], [true], 2 ^ 40, [false, false, true], [false, true, false], [false]⟩ =
      [true] ∧
    pmac0WordUpdate (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1)
      (fun _ _ => [true]) updateOuter updateOuter
      ⟨0, [true], [], [true], 0, [], [], [true]⟩ =
      pmac0WordEval (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1)
        (fun _ _ => [true]) updateOuter ⟨0, [true], [], [true], []⟩ := by
  decide

/-! ### 3. Word validation boundaries, masked-word aliasing, and multi-query bound -/

example :
    pmac0MaskedWord ⟨5, 2, 3, 2, UHF.xorHashTaggedWord 2 [true, false, false] 1⟩ =
      [false, true, true] ∧
    pmac0MaskedWord ⟨5, 2, 3, 2, [false, true, true, false, false]⟩ =
      pmac0MaskedWord ⟨5, 2, 3, 2, UHF.xorHashTaggedWord 2 [true, false, false] 1⟩ ∧
    pmac0TaggedWordValid 5 2 3 [true, false, true, false, false] = true ∧
    pmac0TaggedWordValid 5 2 3 [false, true, true, false, false] = false ∧
    pmac0TaggedWordValid 5 2 3 [true, true, true, false, false] = false ∧
    pmac0TaggedWordValid 5 2 3 [true, false, true, false, true] = false ∧
    pmac0TaggedWordValid 5 2 3 [true, false, true, false] = false ∧
    pmac0ResidueWordValid 5 3 [true, false, false] = true ∧
    pmac0ResidueWordValid 5 3 [true, false, true] = false ∧
    pmac0ResidueWordValid 5 3 [true, false] = false ∧
    pmac0MessageWordValid 5 2 3 [] = true ∧
    pmac0MessageWord 3 ([4, 1] : List (ZMod 5)) = [true, false, false, false, false, true] ∧
    pmac0MessageWordValid 5 2 3 [true, false, false, false, false, true] = true ∧
    pmac0MessageWordValid 5 2 3 [true, false, false, false] = false ∧
    pmac0MessageWordValid 5 2 3 [true, false, false, true, false, true] = false ∧
    pmac0MessageWordValid 5 1 3 [true, false, false, false, false, true] = false ∧
    List.ofFn (pmac0DigestFromTable (digestWidth := 1) 1 2 (fun _ _ => true) [true]) =
      [false] := by
  decide

example : pmac0MessageWordValid 1 2 0 [] = true :=
  (pmac0MessageWordValid_iff (p := 1) (ℓ := 2) (width := 0) (by decide)).2 ⟨[0], by decide, rfl⟩

example :
    let batch := [UHF.xorHashTaggedWord 2 [false, false, false] 0,
      UHF.xorHashTaggedWord 2 [false, false, true] 0,
      UHF.xorHashTaggedWord 2 [false, false, true] 1]
    UHF.multiQueryGame pure (fun _ _ => pmac0TaggedWordValid 5 2 3)
      (hashThenPRFWordHash (pmac0MaskKeyWidth 5) (fun _ => 3)
        (pmac0MaskWordHash (fun _ => 5) (fun _ => 2) (fun _ => 3)))
      (fun _ => pure batch) 3 true ≤ 3 / (5 : ℝ≥0∞) + 1 / 2 ^ 3 := by
  intro batch
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := pmac0Mask_multiQueryGame_le (fun _ => 5) (fun _ => 2) (fun _ => 3)
    3 3 (by decide) (by decide) (pure batch) (by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff]
      rintro _ rfl
      exact le_rfl)
  simpa only [show Nat.choose 3 2 = 3 by decide, Nat.cast_ofNat] using h

/-! ### 4. Real-game validity gating and outer-reduction cache consistency -/

private def digestProbe (word : List Bool) : OracleDistinguisher := fun _ _ =>
  (fun reply => reply.length == 1) <$> ProbOracleComp.query ((), word)

example (word : List Bool) :
    ProbComp.eval (pmac0RealWordGame (fun _ => 5) (fun _ => 2) (fun _ => 3)
      (fun _ => 1) (fun _ => 1) (fun _ _ => [true]) (fun _ x => false :: x)
      (digestProbe word) 3) = PMF.pure (pmac0MessageWordValid 5 2 3 word) := by
  have hconstant (b : Bool) : (BitString.uniformList 3).map (fun _ => b) = PMF.pure b :=
    PMF.map_const _ b
  cases h : pmac0MessageWordValid 5 2 3 word <;>
    simp [pmac0RealWordGame, pmac0WordEval_eq_table, digestProbe, h, hconstant]

example (A : OracleDistinguisher) :
    ProbComp.eval (pmac0RealWordGame (fun _ => 0) (fun _ => 2) (fun _ => 3)
      (fun _ => 1) (fun _ => 1) (fun _ _ => [true]) (fun _ digest => digest) A 3) =
    ProbComp.eval (pmac0RealWordGame (fun _ => 0) (fun _ => 2) (fun _ => 3)
      (fun _ => 1) (fun _ => 1) (fun _ _ => []) (fun _ digest => digest) A 3) := by
  apply eval_pmac0RealWordGame_congr_inner _ _ _ (by decide)
  intro _ query _ _ hresidue
  exact ((Nat.not_lt_zero (BitString.binaryValue query)) hresidue).elim

private def repeatedValidMessage : OracleDistinguisher := fun _ _ => do
  let first ← ProbOracleComp.query ((), [false])
  let second ← ProbOracleComp.query ((), [false])
  return first == second

example :
    ProbComp.eval ((pmac0OuterReduction (fun _ => 2) (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) repeatedValidMessage 1 []).run (fun q => pure q.2)) =
      PMF.pure true := by
  rw [run_pmac0OuterReduction]
  have hword : pmac0MessageWordValid 2 1 1 [false] = true := by decide
  simp only [repeatedValidMessage, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, StateT.run_lift, hword,
    ite_true, map_pure]
  let sampledDigest :=
    (pmac0DigestQueries 1 1 1 [false]).runState
      (fun q => memoize (fun _ => BitString.sampleList 1) q.2)
  let digest (bits : List Bool) := List.zipWith Bool.xor [false] (bits.take 1)
  let cache (bits : List Bool) := [([false, false], bits)]
  have hmiss : sampledDigest.run [] =
      (fun bits => (digest bits, cache bits)) <$> BitString.sampleList 1 := rfl
  have hhit (bits : List Bool) : sampledDigest.run (cache bits) =
      pure (digest bits, cache bits) := rfl
  simp only [map_bind, bind_assoc, pure_bind, map_pure]
  change ProbComp.eval (do
    let first ← sampledDigest.run []
    let second ← sampledDigest.run first.2
    pure (first.1.take 1 == second.1.take 1)) = _
  simp only [hmiss, bind_map_left, hhit, pure_bind, beq_self_eq_true,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

/-! ### 5. Sampled descriptors and the uniform digest reduction -/

open Turing.MultiTapeTM

private def sampledModulus (fits : Bool) : ℕ := if fits then 5 else 0

private def sampledOuter (fits : Bool) (_key reply : List Bool) : List Bool :=
  if fits then reply else []

example (setup : PMF Bool) (n : ℕ) {A : ℕ × Bool → FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn (encProd encUnary encBool) encBool A) :
    let B (x : ℕ × Bool) :=
      pmac0DigestReductionAt x.1 (sampledModulus x.2) 1 3 1 1 (sampledOuter x.2) (A x)
    let C (x : ℕ × Bool) := pmac0OuterReductionAt (sampledModulus x.2) 1 3 1 1 (A x)
    let I (x : ℕ × Bool) :=
      hashThenPRFWordReductionAt (pmac0MaskKeyWidth (sampledModulus x.2) x.1) 1
        (pmac0TaggedWordValid (sampledModulus x.2) 1 3)
        (pmac0MaskWordHashOn (fun y => sampledModulus y.2) (fun _ => 1) (fun _ => 3) x) (B x)
    IsOraclePPTOn (encProd encUnary encBool) encBool B ∧
    IsOraclePPTOn (encProd encUnary encBool) encBool C ∧
    IsOraclePPTOn (encProd encUnary encBool) encBool I ∧
    Game.withSetup setup (fun fits =>
      prfRealGameOn (fun _ => pmac0ResidueWordValid (sampledModulus fits) 3)
        (fun _ _ => [fits]) (fun _ _ => I (n, fits)) n) =
      Game.withSetup setup (fun fits => pmac0RealWordGame (fun _ => sampledModulus fits)
        (fun _ => 1) (fun _ => 3) (fun _ => 1) (fun _ => 1) (fun _ _ => [fits])
        (sampledOuter fits) (fun _ _ => A (n, fits)) n) ∧
    Game.withSetup setup (fun fits => Prod.fst <$> hashThenPRFWordIdealRun (fun _ => 1)
      (fun _ => pmac0TaggedWordValid (sampledModulus fits) 1 3) (fun _ _ => B (n, fits)) (n, [])) =
      Game.withSetup setup (fun fits => prfRealGame (fun _ => 1) (sampledOuter fits)
        (fun _ _ => C (n, fits)) n) := by
  intro B C I
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isOraclePPTOn_pmac0DigestReductionOn (by realize_ppt)
      (by realize_ppt [sampledModulus]) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt [sampledOuter]) hA
  · exact isOraclePPTOn_pmac0OuterReductionOn (by realize_ppt [sampledModulus])
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hA
  · exact isOraclePPTOn_pmac0InnerReductionOn (by realize_ppt)
      (by realize_ppt [sampledModulus]) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt [sampledOuter]) hA
  · exact withSetup_realPRF_eq_pmac0RealWordGame setup n sampledModulus (fun _ => 1)
      (fun _ => 3) (fun _ => 1) (fun _ => 1) (fun fits _ _ => [fits]) sampledOuter
      (fun fits => A (n, fits))
      (fun fits _ => by cases fits <;> decide) (fun _ _ _ _ _ _ _ => by simp)
  · exact withSetup_idealInner_eq_realOuter setup n sampledModulus (fun _ => 1)
      (fun _ => 3) (fun _ => 1) (fun _ => 1) sampledOuter (fun fits => A (n, fits))

end Cslib.Crypto.PRF.Tests
