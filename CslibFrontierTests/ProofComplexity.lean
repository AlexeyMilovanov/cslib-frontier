/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

import CslibFrontier.Computability.Complexity.Classes.TFNP
import CslibFrontier.Computability.Complexity.ProofSystem
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime

/-!
# Tests: proof systems

A concrete proof system on all words and its simulations; the proof system of the `SAT` verifier
on accepted and rejected certificates; total decoding of a malformed word; the existence of a
polynomially bounded proof system for `SAT`; and a client of Cook–Reckhow / Goldreich Theorem B.13.
-/

namespace CslibFrontierTests.ProofComplexity

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Proof systems and simulations -/

/-- Every word proves itself: a polynomially bounded proof system for the set of all words. -/
def wordsProofSystem : ProofSystem encBits Set.univ where
  toFun π := π
  computable := .id'
  range_eq := Set.range_id

example : wordsProofSystem [true, false] = [true, false] := rfl

example : wordsProofSystem.PolynomiallyBounded :=
  ⟨.X, fun a _ => ⟨a, rfl, by simp [encBits_apply]⟩⟩

example : wordsProofSystem.PSimulates wordsProofSystem := .refl

/-- A polynomial-time translation gives a p-simulation. -/
example : wordsProofSystem.PSimulates wordsProofSystem :=
  ⟨id, .id', fun _ => rfl⟩

example : wordsProofSystem.Simulates wordsProofSystem := ProofSystem.PSimulates.refl.simulates

/-! ### The proof system of the `SAT` verifier -/

/-- `(x₀ ∨ ¬x₁) ∧ x₁`. -/
private def φ : CNF ℕ := [[(0, true), (1, false)], [(1, true)]]

/-- `x₀ ∧ ¬x₀`. -/
private def ψ : CNF ℕ := [[(0, true)], [(0, false)]]

/-- Proofs of satisfiability: a formula followed by an assignment, in order of first occurrence,
padded to the length of the encoded formula, that the verifier accepts. Any other word proves
`φ`. -/
private noncomputable def satProofSystem : ProofSystem encCNF SAT :=
  .ofWitnessSet cnfDecoder (verifierSearch_mem_FNP SAT.computableInPolyTime_verifier).2
    (image_fst_searchGraph.trans (Set.ext fun φ => (SAT.isVerifier φ).symm))
    (a₀ := φ) ⟨fun _ => true, rfl⟩

/-- The assignment `x₀ ↦ true`, `x₁ ↦ true`, padded, proves `φ`. -/
example : satProofSystem (delimit (encCNF φ) ++
    ([true, true] ++ List.replicate ((encCNF φ).length - 2) false)) = φ :=
  ProofSystem.ofWitnessSet_delimit_append _ _ _ _ ⟨by
    have h : 2 ≤ (encCNF φ).length := by decide
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      Polynomial.eval_X]
    omega, rfl⟩

/-- No certificate satisfies `ψ`, so a word starting with `ψ` proves the default formula `φ`. -/
example (w : List Bool) : satProofSystem (delimit (encCNF ψ) ++ w) = φ := by
  have hψ : ¬ ψ.Satisfiable := fun ⟨σ, h⟩ => by
    cases h0 : σ 0 <;> simp [ψ, CNF.eval, Clause.eval, Literal.eval, h0] at h
  change (if _ then _ else _) = φ
  rw [ite_eq_right_iff]
  simp only [ProofSystem.witnessAccepts, ProofSystem.verifierInstance, undelimit_delimit_append,
    cnfDecoder.decode_enc, dropDelimited_delimit_append, decide_eq_true_eq, mem_searchGraph,
    verifierSearch]
  exact fun h => absurd ⟨_, h.2⟩ hψ

/-- `SAT` has a polynomially bounded proof system. -/
example : ∃ P : ProofSystem encCNF SAT, P.PolynomiallyBounded :=
  (ProofSystem.exists_polynomiallyBounded_iff_mem_NP (L := SAT) cnfDecoder
    ⟨φ, fun _ => true, rfl⟩).2
    SAT.mem_NP

/-- Any polynomially bounded refutation system for `UNSAT` collapses `NP` to `coNP` on bit
languages, exercising the `(∃ P, P.PolynomiallyBounded) → NP = coNP` direction of Cook–Reckhow /
Goldreich Theorem B.13. -/
example (P : ProofSystem encCNF UNSAT) (hP : P.PolynomiallyBounded) :
    NP encBits = coNP encBits :=
  ProofSystem.NP_eq_coNP_iff_exists_polynomiallyBounded.mpr ⟨P, hP⟩ encBits

/-! ### Total decoding of malformed words -/

private def bitsDecoder : Decoder encBits where
  decode := id
  decode_enc _ := rfl
  computable := ⟨1, 1, .of_eq fun _ => rfl⟩

/-- Every word with the empty witness. -/
private def emptyWitnesses : Set (List Bool × List Bool) := {x | x.2 = []}

/-- Every decoded word is proved with the empty witness; the default is `[true]`. -/
private noncomputable def decodedWordsProofSystem : ProofSystem encBits Set.univ :=
  .ofWitnessSet bitsDecoder (W := emptyWitnesses)
    ⟨fun x => x.2.isEmpty, by fun_prop, fun x => by simp [emptyWitnesses]⟩
    (Set.eq_univ_of_forall fun a => ⟨(a, []), rfl, rfl⟩) (a₀ := [true]) (Set.mem_univ _)

/-- The empty word has no framed instance, but total decoding still accepts it. -/
example : ¬ ∃ a w : List Bool, delimit a ++ w = [] := by
  rintro ⟨a, w, h⟩
  have := congrArg List.length h
  simp [length_delimit] at this

private theorem decodedWordsProofSystem_nil : decodedWordsProofSystem [] = [] := by
  change (if ProofSystem.witnessAccepts bitsDecoder emptyWitnesses [] then
    ProofSystem.verifierInstance bitsDecoder [] else [true]) = []
  simp [ProofSystem.witnessAccepts, ProofSystem.verifierInstance, dropDelimited, undelimit,
    bitsDecoder, emptyWitnesses]

/-- A malformed proof can prove the decoded instance instead of the default. -/
example : decodedWordsProofSystem [] ≠ [true] := by
  rw [decodedWordsProofSystem_nil]
  decide

end CslibFrontierTests.ProofComplexity
