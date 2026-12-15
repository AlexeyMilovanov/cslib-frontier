/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Kilian.Micali
import CslibFrontier.Crypto.Computational.Kilian.MicaliRaw
import CslibFrontier.Crypto.Computational.Kilian.MicaliSoundness
import CslibFrontierTests.Crypto.MerkleTestHash

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for Micali CS Proofs

Consolidates concrete witnesses for `Kilian.Micali`, `Kilian.MicaliSoundness`, and
`Kilian.MicaliRaw`:
1. `merkleVerifyProg` and `micaliVerify` rejection boundaries (flipped leaf/bit, short path,
   out-of-range index, non-digest label, tampered root, dropped repetition, rejected table).
2. Straight-line trace extraction (`trHonest`), colliding-leaf forgery collision extraction
   (`trCollide`), and concrete proof-size (`micaliProofBits = 50`).
3. Raw framed wire acceptance and oversized / malformed raw-proof rejection.
-/

namespace CslibFrontierTests.Crypto.Micali

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability
open CslibFrontierTests.Crypto.MerkleTestHash

private abbrev pHash : List Bool → List Bool := polyHash
private abbrev leaves : List (List Bool) := [[true], [false]]
private abbrev x : List Bool := [true, false]
private def fixedFS : List Bool × List Bool → List (List Bool) := fun _ => [[false], [true]]

/-! ### 1. Oracle-program Merkle & Micali verifier rejection boundaries -/

private def toyVerifier : PCPVerifier (List Bool) where
  coins _ := 1
  queries := fun (_, ρ) => [if ρ.headD false then 5 else 1000]
  verdict := fun x => x.answers == [true]

private abbrev toyOracle := micaliOracle pHash fixedFS
private abbrev honestProof : MicaliProof := micaliProvePure pHash fixedFS toyVerifier x [true, true]

example :
    OracleComp.evalPure pHash (merklePathProg leaves 0) = [pHash [false]] ∧
    OracleComp.evalPure pHash (merklePathProg leaves 1) = [pHash [true]] ∧
    OracleComp.evalPure pHash (do
      let root ← merkleRootProg leaves
      let path ← merklePathProg leaves 0
      merkleVerifyProg 1 root 0 [false] path) = false ∧
    OracleComp.evalPure pHash (do
      let root ← merkleRootProg leaves
      merkleVerifyProg 1 root 0 [true] []) = false ∧
    OracleComp.evalPure pHash (do
      let root ← merkleRootProg leaves
      let path ← merklePathProg leaves 0
      merkleVerifyProg 1 root 2 [true] path) = false ∧
    OracleComp.evalPure pHash (do
      let root ← merkleRootProg leaves
      merkleVerifyProg 1 root 1 [false] [[true]]) = false ∧
    OracleComp.evalPure toyOracle (micaliVerify toyVerifier x honestProof) = true ∧
    OracleComp.evalPure toyOracle
      (micaliVerify toyVerifier x ⟨[], honestProof.response⟩) = false ∧
    OracleComp.evalPure toyOracle
      (micaliVerify toyVerifier x
        ⟨honestProof.root,
          [honestProof.response.getD 0 [],
           [⟨false, ((honestProof.response.getD 1 []).getD 0 ⟨false, []⟩).path⟩]]⟩) = false ∧
    OracleComp.evalPure toyOracle
      (micaliVerify toyVerifier x
        ⟨honestProof.root, [honestProof.response.getD 0 [], [⟨true, []⟩]]⟩) = false ∧
    OracleComp.evalPure toyOracle
      (micaliVerify toyVerifier x ⟨honestProof.root, [honestProof.response.getD 0 []]⟩) = false ∧
    OracleComp.evalPure toyOracle (do
      let proof ← micaliProve toyVerifier x [true, false]
      micaliVerify toyVerifier x proof) = false := by
  decide +kernel

/-! ### 2. Straight-line trace extraction, dual collision extraction, and proof length -/

private def soundVerifier : PCPVerifier (List Bool) where
  coins _ := 1
  queries := fun (_, ρ) => [if ρ.headD false then 1 else 0]
  verdict := fun x => x.answers == [true]

private abbrev honestSoundProof : MicaliProof :=
  micaliProvePure pHash fixedFS soundVerifier x [true, true]

private def openingTrace (hTree : List Bool → List Bool) (proof : MicaliProof) :
    List (List Bool × List Bool) :=
  ((kilianOpenings soundVerifier x (fixedFS (x, proof.root)) proof.response).flatMap
    fun (a, opening) =>
      (merkleInputs (fun _ => hTree) [] [opening.leaf]
        (kilianPosition soundVerifier x a) opening.path).map fun q => (q, hTree q)).eraseDups

private abbrev trHonest : List (List Bool × List Bool) := openingTrace pHash honestSoundProof

private def collideLeafHash (q : List Bool) : List Bool :=
  polyHash <| if q == [true] then [false] else q

private abbrev forgedProof : MicaliProof :=
  ⟨kilianCommit (fun _ => collideLeafHash) soundVerifier [] x [false, false],
   [[⟨true, merklePath (fun _ => collideLeafHash) [] [[false], [false]] 0⟩],
    [⟨true, merklePath (fun _ => collideLeafHash) [] [[false], [false]] 1⟩]]⟩

private abbrev trCollide : List (List Bool × List Bool) :=
  openingTrace collideLeafHash
    (micaliProvePure collideLeafHash fixedFS soundVerifier x [false, false]) ++
    openingTrace collideLeafHash forgedProof

example :
    TraceConsistentWith pHash trHonest ∧
    TraceCollisionFree trHonest ∧
    micaliExtractCompactTable soundVerifier trHonest x honestSoundProof.root = [true, true] ∧
    micaliProofBits honestSoundProof = 50 ∧
    TraceConsistentWith collideLeafHash trCollide ∧
    micaliVerifyPure collideLeafHash fixedFS soundVerifier x forgedProof = true ∧
    micaliExtractCompactTable soundVerifier trCollide x forgedProof.root = [false, false] ∧
    soundVerifier.accepts x
      (micaliExtractProof soundVerifier trCollide x forgedProof.root) [true] = false := by
  decide +kernel

example : ∃ q₁ ∈ trCollide.map Prod.fst, ∃ q₂ ∈ trCollide.map Prod.fst,
    q₁ ≠ q₂ ∧ collideLeafHash q₁ = collideLeafHash q₂ :=
  exists_collision_of_micaliVerifyPure_of_rejects (H := fun _ => collideLeafHash) (k := [])
    (hFS := fixedFS) (V := soundVerifier) (tr := trCollide) (x := x) (proof := forgedProof)
    (ρ := [true]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-! ### 3. Bounded-prefix raw Micali wire verification and oversized rejection -/

private def constTree (_ : List Bool) : List Bool := [false, true]

example :
    let prf := micaliProvePure constTree fixedFS toyVerifier x [true, true]
    let wire := encMicaliProof prf
    micaliHasRootPrefix 2 wire = true ∧
    micaliVerifyRawBoundedPure constTree fixedFS toyVerifier 2 2 x wire = true ∧
    micaliVerifyRawBoundedPure constTree fixedFS toyVerifier 2 2 x
      (wire ++ List.replicate 500 true) = false ∧
    micaliVerifyRawBoundedPure constTree fixedFS toyVerifier 2 2 x
      (List.replicate 500 false) = false := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_⟩
  · have hroot :
        (micaliProvePure constTree fixedFS toyVerifier x [true, true]).root.length ≤ 2 := by
      decide
    rw [micaliVerifyRawBoundedPure_enc_eq_of_root_le constTree fixedFS toyVerifier (m := 2) _
      hroot rfl (fun ρ hρ => by
        simp only [fixedFS, List.mem_cons, List.not_mem_nil, or_false] at hρ
        rcases hρ with rfl | rfl <;> decide)]
    decide
  · refine micaliVerifyRawBoundedPure_eq_false_of_maxCap_lt constTree fixedFS toyVerifier
      (σ := 2) (m := 2) (d := 1) (fun _ _ _ => by simp [toyVerifier]) ?_
    rw [List.length_append, List.length_replicate]
    have hlt : micaliMaxProofCap toyVerifier 2 2 1 x < 500 := by decide
    omega
  · refine micaliVerifyRawBoundedPure_eq_false_of_maxCap_lt constTree fixedFS toyVerifier
      (σ := 2) (m := 2) (d := 1) (fun _ _ _ => by simp [toyVerifier]) ?_
    rw [List.length_replicate]
    decide

end CslibFrontierTests.Crypto.Micali
