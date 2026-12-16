/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.FunctionOracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.BakerGillSolovay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.Oracle.FunctionOracle`

Strict `module` tests exercising `PWithFunctionOracle`, `NPWithFunctionOracle`,
`ComputableInPolyTimeWithOracle.of_functionOracle`, `PWithFunctionOracle_subset_PWithOracle`, and
`NPWithFunctionOracle_subset_NPWithOracle` on a genuine 2-bit function oracle whose leading bit is
constantly `false` and whose second bit carries membership in an oracle language `A`, including
holding and non-membership witnesses, a concrete witness-reading `NPWithFunctionOracle` verifier,
and a non-Boolean word-output call to `of_functionOracle`.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.FunctionOracle

open Cslib Cslib.Complexity Cslib.Probability _root_.Turing.MultiTapeTM

open Classical in
/-- A 2-bit function oracle whose first bit is always `false` and whose second bit decides
`w ∈ A`. -/
noncomputable def pairOracle (A : Set (List Bool)) (w : List Bool) : List Bool :=
  [false, decide (w ∈ A)]

private theorem computableInPolyTimeWithOracle_pairOracle (A : Set (List Bool)) :
    ComputableInPolyTimeWithOracle A (pairOracle A) encBits encBits :=
  (computableInPolyTimeWithOracle_mem A).map
    (ComputableInPolyTime.of_finite (encOut := encBits) fun b : Bool => [false, b])

private theorem computableInPolyTime_secondBit :
    ComputableInPolyTime (fun r : List Bool => (r.drop 1).headD false) encBits encBool :=
  Decoder.bool.computableInPolyTime.comp (ComputableInPolyTime.bitsDropWithInput .id' (.const 1))

/-- An input-reading program that reads bit `1` of the 2-bit reply decides `A` in
`PWithFunctionOracle (pairOracle A) encBits`. -/
example (A : Set (List Bool)) : A ∈ PWithFunctionOracle (pairOracle A) encBits := by
  classical
  let prog (w : List Bool) : WordQueryComp Unit Bool :=
    (fun r => (r.drop 1).headD false) <$> (List.take 2 <$> OracleComp.query ((), w))
  refine ⟨prog, ?_, fun w => ?_⟩
  · simpa only [prog, OracleComp.interpret_map, OracleComp.interpret_query] using
      (IsOraclePPTOn.query_take (input := encBits) () .id' (.const 2)).map
        computableInPolyTime_secondBit
  · simp only [prog, OracleComp.interpret_map, OracleComp.interpret_query]
    change w ∈ A ↔ (((pairOracle A w).take 2).drop 1).headD false = true
    simp [pairOracle]

/-- Direct non-Boolean call to `ComputableInPolyTimeWithOracle.of_functionOracle`: reading the full
2-bit word reply of `pairOracle A` is computable in polynomial time relative to `A`. -/
example (A : Set (List Bool)) :
    ComputableInPolyTimeWithOracle A (pairOracle A) encBits encBits := by
  let prog (w : List Bool) : WordQueryComp Unit (List Bool) :=
    List.take 2 <$> OracleComp.query ((), w)
  have hprog : IsOraclePPTOn encBits encBits
      (fun w => OracleComp.interpret ProbOracleComp.query (prog w)) := by
    simpa only [prog, OracleComp.interpret_map, OracleComp.interpret_query] using
      IsOraclePPTOn.query_take (input := encBits) () .id' (.const 2)
  have h := ComputableInPolyTimeWithOracle.of_functionOracle
    (computableInPolyTimeWithOracle_pairOracle A) hprog
  have heq : (fun w => OracleComp.interpret (m := Id) (fun q => pairOracle A q.2) (prog w)) =
      pairOracle A := funext fun w => by
    simp only [prog, OracleComp.interpret_map, OracleComp.interpret_query]
    change (pairOracle A w).take 2 = pairOracle A w
    simp [pairOracle]
  exact heq ▸ h

/-- Failing instance: `PWithFunctionOracle (pairOracle B) encBits` is non-vacuous — some oracle `B`
leaves `unaryLengthLanguage B` outside `PWithFunctionOracle (pairOracle B) encBits`. -/
example : ∃ B : Set (List Bool),
    unaryLengthLanguage B ∉ PWithFunctionOracle (pairOracle B) encBits := by
  obtain ⟨B, hB⟩ := exists_unaryLengthLanguage_notMem_PWithOracle
  exact ⟨B, fun hmem =>
    hB (PWithFunctionOracle_subset_PWithOracle (computableInPolyTimeWithOracle_pairOracle B)
      encBits hmem)⟩

/-- A concrete certificate-reading verifier against the 2-bit `pairOracle A` places the
equal-length membership language in `NPWithFunctionOracle (pairOracle A) encBits` and hence, via
`NPWithFunctionOracle_subset_NPWithOracle`, in `NPWithOracle A encBits`. -/
example (A : Set (List Bool)) :
    {w : List Bool | ∃ u : List Bool, u.length = w.length ∧ u ∈ A} ∈
        NPWithFunctionOracle (pairOracle A) encBits ∧
      {w : List Bool | ∃ u : List Bool, u.length = w.length ∧ u ∈ A} ∈
        NPWithOracle A encBits := by
  classical
  -- Witnesses are words of the instance's length in `A`; the program checks the length and asks
  -- the oracle for membership.
  let prog (p : List Bool × List Bool) : WordQueryComp Unit Bool :=
    (fun r => decide (p.2.length = p.1.length) && (r.drop 1).headD false) <$>
      (List.take 2 <$> OracleComp.query ((), p.2))
  have hmem : {w : List Bool | ∃ u : List Bool, u.length = w.length ∧ u ∈ A} ∈
      NPWithFunctionOracle (pairOracle A) encBits := by
    refine ⟨{p | p.2.length = p.1.length ∧ p.2 ∈ A}, ⟨id, .id, fun x hx => by simp [hx.1]⟩,
      ⟨prog, ?_, fun p => ?_⟩, ?_⟩
    · simpa only [prog, OracleComp.interpret_map, OracleComp.interpret_query] using
        (IsOraclePPTOn.query_take (input := encProd encBits encBits) ()
          (.snd encBits encBits) (.const 2)).map_with (output := encBool)
          (f := fun (p : List Bool × List Bool) (r : List Bool) =>
            decide (p.2.length = p.1.length) && (r.drop 1).headD false) (by polytime)
    · simp only [prog, OracleComp.interpret_map, OracleComp.interpret_query]
      change (p.2.length = p.1.length ∧ p.2 ∈ A) ↔
        (decide (p.2.length = p.1.length) &&
          (((pairOracle A p.2).take 2).drop 1).headD false) = true
      simp [pairOracle]
    · ext w
      simp [Set.mem_image]
  exact ⟨hmem, NPWithFunctionOracle_subset_NPWithOracle
    (computableInPolyTimeWithOracle_pairOracle A) encBits hmem⟩

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.FunctionOracle
