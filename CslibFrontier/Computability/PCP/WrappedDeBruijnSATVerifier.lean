/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.AffineProximityWordCheck
public import CslibFrontier.Computability.PCP.ReedSolomonRandomCheck.PathSampler
public import CslibFrontier.Computability.PCP.WrappedDeBruijnSAT
import CslibFrontier.Computability.PCP.WrappedDeBruijnVerifier

/-!
# The paired affine verifier for SAT

Use the selected wrapped graph and its encoded successor-triple clause list to verify arbitrary
CNFs. The paired affine verifier has strict oracle polynomial time, perfect completeness, and
inverse-polylogarithmic rejection against fixed replies. Reply-width and proof-size bounds
and the nearly linear constant-gap reduction remain under #8457.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnSATVerifier`: the paired affine verifier on an input CNF.
* `Cslib.PCP.wrappedDeBruijnSATVerifierTapeLength`: the length of its shared tape.

## Main results

* `Cslib.PCP.isOraclePPTOn_wrappedDeBruijnSATVerifier`: strict oracle polynomial time on
  the binary-variable CNF encoding.
* `Cslib.PCP.wrappedDeBruijnSATVerifier_correct`: completeness and rejection in terms of SAT.
* `Cslib.PCP.isCostBounded_wrappedDeBruijnSATVerifier`: the fair-bit and word-query budget.
-/

public section

namespace Cslib.PCP

open Cslib.Complexity Cslib.Logic.PL Probability
open scoped ENNReal

private def wrappedDeBruijnSATVerifierAccepts (φ : CNF ℕ) :
    ℕ → List Bool → (Fin 3 → ℕ) → Bool :=
  wrappedDeBruijnEncodedCNFAccepts
    ((wrappedDeBruijnSATClauses φ).map wrappedDeBruijnEncodedClauseOf)
    (wrappedDeBruijnSATLabelWidth φ + 1)
    (wrappedDeBruijnClockOrder (wrappedDeBruijnSATLayerRequest φ))

private def wrappedDeBruijnSATVerifierInput (φ : CNF ℕ) : BinaryAffineVerifierInput :=
  wrappedDeBruijnCompiledAffineInput
    (wrappedDeBruijnClockTail (wrappedDeBruijnSATLayerRequest φ))
    (wrappedDeBruijnSATLabelWidth φ + 1)
    (wrappedDeBruijnClockOrder (wrappedDeBruijnSATLayerRequest φ)) [[false], [true]]
    (wrappedDeBruijnSATVerifierAccepts φ) 0 0

/-- Run the paired affine check on the compiled wrapped clauses of a SAT formula.
The check derives its tape widths from the field rank. -/
noncomputable def wrappedDeBruijnSATVerifier (φ : CNF ℕ) :
    FunctionOracleComp (AffineProximityWordOp Bool Bool) Bool :=
  binaryAffineCanonicalPairedReedSolomonRandomCheck wrappedDeBruijnSATVerifierInput (fun _ => 2) φ

/-- The length of the fair-bit tape shared by all checks on a SAT formula. -/
def wrappedDeBruijnSATVerifierTapeLength (φ : CNF ℕ) : ℕ :=
  reedSolomonTapeBudget (wrappedDeBruijnSATVerifierInput φ).modulusTail.length

/-- The verifier selects the smallest binary field exceeding the padded consistency threshold.
Its tape applies the Reed–Solomon budget to that field's rank. -/
theorem wrappedDeBruijnSATVerifierTapeLength_eq (φ : CNF ℕ) :
    let points := 2 ^ (Nat.clog 2 (max (wrappedDeBruijnSATLayerRequest φ) 2) +
      (wrappedDeBruijnSATLabelWidth φ + 1) + 2)
    wrappedDeBruijnSATVerifierTapeLength φ =
      reedSolomonTapeBudget (Nat.log 2 (3700 * (points - 1)) + 1) := by
  intro points
  unfold wrappedDeBruijnSATVerifierTapeLength wrappedDeBruijnSATVerifierInput
  simp only [wrappedDeBruijnCompiledAffineInput_eq_affineInput, wrappedDeBruijnAffineInput,
    List.length_ofFn, BitString.length_enumList, (wrappedDeBruijnClockTail_spec _).1]
  rw [length_wrappedDeBruijnVerifierModulusTail (show 1 < points from
    Nat.one_lt_two_pow (by omega))]
  rfl

/-- Charge the shared fair-bit tape once and at most 277 external word queries. -/
theorem isCostBounded_wrappedDeBruijnSATVerifier (φ : CNF ℕ)
    (coinCost : ℕ → ℕ) (queryCost : ℕ) :
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost)) (wrappedDeBruijnSATVerifier φ)
      (wrappedDeBruijnSATVerifierTapeLength φ * coinCost 1 + 277 * queryCost) := by
  have hslots : (wrappedDeBruijnSATVerifierInput φ).slots.length = 18 := by
    unfold wrappedDeBruijnSATVerifierInput
    rw [wrappedDeBruijnCompiledAffineInput_eq_affineInput, wrappedDeBruijnAffineInput,
      List.length_ofFn]
  unfold wrappedDeBruijnSATVerifier wrappedDeBruijnSATVerifierTapeLength
  simpa only [hslots, Nat.reduceAdd] using
    isCostBounded_binaryAffineCanonicalPairedReedSolomonRandomCheck
      wrappedDeBruijnSATVerifierInput (fun _ => 2) φ coinCost queryCost

open Turing.MultiTapeTM ComputableInPolyTime in
/-- On the binary-variable CNF encoding, the composed SAT verifier is strict oracle
polynomial time, including clause generation and affine input preparation. -/
theorem isOraclePPTOn_wrappedDeBruijnSATVerifier :
    IsOraclePPTOn encCNF encBool wrappedDeBruijnSATVerifier := by
  have hlayers := computableInPolyTime_wrappedDeBruijnSATLayerRequest
  have hk := unary_add' computableInPolyTime_wrappedDeBruijnSATLabelWidth (const 1)
  have horder := computableInPolyTime_wrappedDeBruijnClockOrder.comp hlayers
  have haccepts := computableInPolyTime_wrappedDeBruijnEncodedCNFAccepts
    computableInPolyTime_wrappedDeBruijnSATClauses hk horder
  unfold wrappedDeBruijnSATVerifier wrappedDeBruijnSATVerifierInput
    wrappedDeBruijnSATVerifierAccepts
  exact isOraclePPTOn_wrappedDeBruijnCompiledAffineVerifier_selectedClock
    (labelingWidth := 0) (quotientWidth := 0) hlayers hk
    (const [[false], [true]]) polyBounded_wrappedDeBruijnSATRequestedVertices haccepts

/-- A satisfiable formula admits a fixed reply function giving acceptance with probability one.
For an unsatisfiable formula, every fixed reply function is rejected with at least the
inverse-polylogarithmic bound for the padded graph. -/
theorem wrappedDeBruijnSATVerifier_correct (φ : CNF ℕ) :
    let verifier := wrappedDeBruijnSATVerifier φ
    let Reply := AffineProximityWordOp Bool Bool × List Bool → List Bool
    let points := 2 ^ (Nat.clog 2 (max (wrappedDeBruijnSATLayerRequest φ) 2) +
      (wrappedDeBruijnSATLabelWidth φ + 1) + 2)
    let threshold := 3700 * (points - 1)
    (φ ∈ SAT → ∃ reply : Reply,
      ProbComp.eval (verifier.run (fun x => pure (reply x))) = PMF.pure true) ∧
    (φ ∉ SAT → ∀ reply : Reply,
      (1 : ℝ≥0∞) / (380 * (2 * ((Nat.log 2 threshold + 2 : ℕ) : ℝ≥0∞)) ^ 10) ≤
        (ProbComp.eval (verifier.run (fun x => pure (reply x)))) false) := by
  have h := wrappedDeBruijnCNFVerifier_correct wrappedDeBruijnSATLayerRequest
    (fun ψ => wrappedDeBruijnSATLabelWidth ψ + 1) wrappedDeBruijnSATClauses φ 0 0
  rw [satisfiable_wrappedDeBruijnSATClauses_iff] at h
  exact h

end Cslib.PCP
