/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.MLDSA.RandomXofCoverage
import CslibFrontier.Crypto.Computational.MLDSA.SharedKeyGame
import CslibFrontier.Crypto.Computational.MLDSA.RandomXofMask
import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit
import CslibFrontier.Probability.PMF.Uniform
meta import CslibFrontier.Crypto.Computational.MLDSA.RandomXof
meta import CslibFrontier.Crypto.Computational.MLDSA.FIPS204
meta import CslibFrontier.Crypto.Computational.MLDSA.SecretRowPrediction
meta import CslibFrontier.Crypto.Computational.MLDSA.SecretRowServices

/-!
# Quantum access and XOF wire-boundary tests for ML-DSA signing

Concrete bit-level checks for pure-mode formatting vs private nonce overlap, expansion-hit
filtering, terminal write replay, SHAKE128/SHAKE256 wire order, commitment-address collision with
mask seeds, query-cancellation invariance, independent SHAKE variants, `MessagesFit` boundary,
and cross-`module` unfolding of the ideal signing-mask box and public signing simulator.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

open Cslib Cslib.Crypto Cslib.Crypto.MLDSA.FIPS204 Cslib.Quantum Cslib.Probability

-- The ideal signing-mask box and the public simulator's finishing step unfold across the
-- `module` boundary down to their coefficient intervals and verifier checks, for every public key.
example (P : MLDSA.Params) (x : Fin P.ℓ → Fin P.n → ZMod P.q) :
    x ∈ MLDSA.signingMaskSet P ↔
      ∀ i j, ∃ z : ℤ, (1 - (P.γ₁ : ℤ) ≤ z ∧ z ≤ P.γ₁) ∧ (z : ZMod P.q) = x i j := by
  simp [MLDSA.signingMaskSet, MLDSA.intervalVectors, Fintype.mem_piFinset]

example (P : MLDSA.Params) (d ω : ℕ) (pk : MLDSA.PublicKey P) (c : Fin P.n → ZMod P.q)
    (z : Fin P.ℓ → Fin P.n → ZMod P.q)
    (h : ¬ MLDSA.LowBitsShort P (MLDSA.verifierCommitment P pk z c)) :
    MLDSA.finishSimulatedAttempt P d ω pk c z = none := by
  simp [MLDSA.finishSimulatedAttempt, h]

-- FIPS 204 commitment address widths and little-endian byte/bit boundary.
example : [Level.mlDSA44, .mlDSA65, .mlDSA87].map Level.commitmentInputBits =
    [6656, 6656, 8704] := by decide

#guard Keccak.bytesToBitsLE [128, 1] ==
  List.ofFn (fun i : Fin 16 => decide (i.val = 7 ∨ i.val = 8))

-- Empty pure-mode formatting appends two zero bytes, matching the first private nonce when the
-- two 64-byte prefixes agree; changing any input breaks the equality.
private def keyRowMatches (tr r : FixedBytes 64) (ctx : List Byte) (m : List Bool)
    (j : ℕ) : Bool :=
  representativeInput tr.toList (formatMessage m ctx) ==
    Keccak.bytesToBitsLE (nonceInput r.toList j)

#guard keyRowMatches (fun _ => 7) (fun _ => 7) [] [] 0
#guard !keyRowMatches (fun _ => 8) (fun _ => 7) [] [] 0
#guard !keyRowMatches (fun _ => 7) (fun _ => 7) [] [] 1
#guard !keyRowMatches (fun _ => 7) (fun _ => 7) [0] [] 0
#guard !keyRowMatches (fun _ => 7) (fun _ => 7) [] [false] 0

-- Empty context and a 496-bit message give a 512-bit input colliding with `maskSeedInput`.
#guard (formatMessage (List.replicate 496 false) []).length == 512

example (key rnd : FixedBytes 32) :
    let m := formatMessage (List.replicate 496 false) []
    representativeInput (key.toList ++ rnd.toList) m = maskSeedInput key.toList rnd m := rfl

-- ML-DSA-44 reads four secret and four error polynomials (indices 0..7); index 8 is excluded.
private def expansionHit := hitsExpansionInput .mlDSA44 (fun _ => 1) (fun _ => 2)

#guard expansionHit (some (keySeedInput .mlDSA44 (fun _ => 1)))
#guard !expansionHit (some (keySeedInput .mlDSA65 (fun _ => 1)))
#guard expansionHit (some (Keccak.bytesToBitsLE (nonceInput (List.replicate 64 2) 7)))
#guard !expansionHit (some (Keccak.bytesToBitsLE (nonceInput (List.replicate 64 2) 8)))
#guard !expansionHit (some (Keccak.bytesToBitsLE (nonceInput (List.replicate 64 1) 7)))
#guard !expansionHit none

-- Replaying terminal writes at the same address overwrites only the digest prefix.
private def testWrite (d : Byte) (reply : Option (List Byte)) : TerminalSigningWrite .mlDSA44 :=
  ⟨⟨[], []⟩, fun _ _ => 0, [true], fun _ => d, reply⟩

private def replayed := TerminalSigningWrite.replay Xofs.shake [testWrite 13 (some [1]),
  testWrite 7 none]

#guard replayed.h256.read [true] 33 ==
  List.replicate 32 7 ++ (Xofs.shake.h256.read [true] 33).drop 32
#guard replayed.h256.read [false] 33 == Xofs.shake.h256.read [false] 33
#guard replayed.h128.read [true] 33 == Xofs.shake.h128.read [true] 33

-- First bytes of SHAKE128 and SHAKE256 on the empty string in wire order.
#guard List.ofFn (Xofs.shake.queryTable 2 1 (Xofs.queryAddress 2 false [] (by decide))) ==
  [true, true, true, true, true, true, true, false]
#guard List.ofFn (Xofs.shake.queryTable 2 1 (Xofs.queryAddress 2 true [] (by decide))) ==
  [false, true, true, false, false, false, true, false]

private theorem unquery {a b m : ℕ} (H : BitString a → BitString b)
    (st : DeviceState m Unit Unit) : (st.instruction H .query).instruction H .query = st := by
  let codes : OracleCircuit := [.query]
  let U := (OracleCircuit.toCircuit m H codes).matrix
  have cancel : U * U = 1 := by
    apply Subtype.ext
    ext i j
    have h := congrArg (fun ψ : Qubits m => ψ.ofLp i)
      (OracleCircuit.eval_toCircuit_replicate_query_pairs H 1 (ket j))
    change ((OracleCircuit.toCircuit m H (codes ++ codes)).eval (ket j)).ofLp i = _ at h
    simpa [Circuit.eval, OracleCircuit.toCircuit_append, Circuit.matrix_append, U, ket_apply,
      Matrix.one_apply, Matrix.mulVec, dotProduct, eq_comm] using h
  rw [DeviceState.instruction_eq_evolve, DeviceState.instruction_eq_evolve]
  change (st.evolve U).evolve U = st
  rw [← DeviceState.evolve_mul, cancel, DeviceState.evolve_one]

open QuantumSigningForger in
example (C : QuantumSigningForger) (H : Xofs) (s : Level) (sk : List Byte) (q : SigningQuery)
    (st : C.State) :
    ((C.commands H s sk (.inl .query) st).bind fun p =>
      (C.commands H s sk (.inr q) p.2).bind fun r =>
        (C.commands H s sk (.inl .query) r.2).map (fun u => (r.1, u.2))) =
      (H.signingOracle s sk q st.2).map (fun r => (r.1, st.1, r.2)) := by
  simp [commands, statefulSigningCommands, deviceCommand, OracleComp.sumHandler,
    deviceHandler_query, Function.comp_def, unquery, PMF.map]

-- On the empty input, SHAKE128 and SHAKE256 draw independent uniform bytes.
example (base : Xofs) : ((base.uniformPrefixes 0 1).map fun H =>
    (H.h128.byteAt [] 0, H.h256.byteAt [] 0)) = PMF.uniformOfFintype (Byte × Byte) := by
  let empty := Xofs.rawWord (a := 0) [] (by decide)
  have unique (w : Xofs.RawWord 0) : w = empty := by
    obtain ⟨⟨n, hn⟩, bits⟩ := w
    obtain rfl : n = 0 := by lia
    have eq : bits = BitString.ofList 0 [] := Subsingleton.elim _ _
    cases eq
    rfl
  let e : Xofs.PrefixTable 0 1 ≃ Byte := {
    toFun := fun t => t (empty, 0)
    invFun := fun b _ => b
    left_inv := by
      intro t
      funext ⟨w, i⟩
      rw [unique w, Subsingleton.elim i 0]
    right_inv := fun _ => rfl }
  have eq := PMF.uniformOfFintype_map_equiv ((Equiv.prodCongr e e).trans (Equiv.prodComm _ _))
  rw [Xofs.uniformPrefixes_eq_independentTables, PMF.uniformOfFintype_bind_map, PMF.map_comp]
  refine Eq.trans ?_ eq
  congr 1
  funext ⟨t₂, t₁⟩
  simp [Xofs.byteAt_installPrefixTable, e, empty]

-- Tight `MessagesFit` boundary: 3-bit query fits at bound 3 and fails at bound 2.
private def switchMessage : QuantumSigningForger where
  addressBits := 2
  responseBytes := 1
  workQubits := 0
  program _ := .liftBind (.inr (.inr ⟨[], [true, false, true]⟩)) fun reply =>
    .pure ⟨[], [false], reply.getD []⟩

example : switchMessage.MessagesFit 3 ∧ ¬ switchMessage.MessagesFit 2 := by
  refine ⟨fun pk => ⟨OracleComp.QueriesSatisfy.liftBind_iff.mpr
      ⟨le_rfl, fun _ => OracleComp.QueriesSatisfy.pure _⟩, fun f hf => ?_⟩,
    fun fit => (by decide : ¬ 3 ≤ 2) (OracleComp.QueriesSatisfy.liftBind_iff.mp (fit []).1).1⟩
  simp only [switchMessage, OracleComp.support, OracleComp.supportWith, Set.mem_iUnion,
    Set.mem_univ, Set.mem_singleton_iff, exists_prop, true_and] at hf
  obtain ⟨_, rfl⟩ := hf
  exact (by decide : 1 ≤ 3)

-- Cross-`module` transparency for `SharedSecretExpansion` (plain `import`, no `import all`):
example (H : Xofs) (s : Level) (seed : FixedBytes 32) :
    matrixSeed H s seed = (fun i => ((H.expandKeySeed s seed).take 32)[i.val]!) ∧
      expansionSeed H s seed = (fun j => ((H.expandKeySeed s seed).drop 32)[j.val]!) :=
  ⟨rfl, rfl⟩

example (A : PublicMatrix .mlDSA44) (x : Fin Level.mlDSA44.params.ℓ → Poly)
    (e : Fin Level.mlDSA44.params.k → Poly) :
    generatedPair (s := .mlDSA44) (some A) (some (x, e)) =
        some ⟨A, ModuleLWE.sample A x e⟩ ∧
      generatedPair (s := .mlDSA44) none (some (x, e)) = none :=
  ⟨rfl, rfl⟩

example (base : Xofs) (s : Level) {a b : ℕ} (ha : 528 ≤ a) (hb : 481 ≤ b) :
    base.sampleSecretExpansionViews s ha hb =
      let U := PMF.uniformOfFintype (Xofs.PrefixTable a b)
      U.bind fun T => U.bind fun M =>
        (PMF.uniformOfFintype (FixedBytes 32)).bind fun seed =>
          (PMF.uniformOfFintype (SecretNonce s × Fin 481 → Byte)).map fun rows =>
            let H : Xofs :=
              ⟨Xofs.installPrefixTable base.h128 M, Xofs.installPrefixTable base.h256 T⟩
            let rho := (H.expandKeySeed s seed).take 32
            let e := secretPoint s (expansionSeed H s seed) ha hb
            { shared := ⟨H.h128, Xofs.installPrefixTable base.h256 (Function.extend e rows T)⟩
              background := H
              keySeed := seed
              secretSeed := expansionSeed H s seed
              publicSeed := matrixSeed H s seed
              pair :=
                generatedPair (H.expandA s rho) (secretVectors s (secretRowPair s rows)) } :=
  rfl

-- Cross-module kernel transparency (`@[expose]`) for `queryAddress`, `unpad`,
-- `shake256QueryInput`, `queryTable`, and `prefixLookup`, including malformed all-`false` addresses
-- and length-preserving encoding of `[false]` vs `[]`.
example :
    Xofs.unpad [false, true, true, false] = some [true, false] ∧
      Xofs.unpad [false, false] = none ∧
      Xofs.queryAddress 2 true [false] (by decide) ≠ Xofs.queryAddress 2 true [] (by decide) ∧
      Xofs.shake256QueryInput (some (Xofs.queryAddress 2 true [false] (by decide))) =
        some [false] ∧
      Xofs.shake256QueryInput (a := 2) (some 0) = none ∧
      Xofs.shake256QueryInput (a := 2) (some (Fin.cons true 0)) = none ∧
      Xofs.shake.queryTable 2 1 0 = 0 ∧
      Xofs.prefixLookup 1 (Xofs.queryAddress 2 false [true] (by decide)) = (fun _ => true) ∧
      Xofs.prefixLookup 1 (0 : BitString 4) = 0 := by
  decide

-- Computable `DecidableEq` and `Fintype.card` on `Xofs.RawWord 3` across strict `module` opacity:
-- `rawWord` agrees with explicit structure fields, distinguishes differing lengths and bitstrings,
-- and `Fintype.card (Xofs.RawWord 3) = 1 + 2 + 4 + 8 = 15`.
example :
    let w := Xofs.rawWord (a := 3) [true, false] (by decide)
    w = { len := ⟨2, by decide⟩, bits := fun i => decide (i.val = 0) } ∧
      w.len.val = 2 ∧
      List.ofFn w.bits = [true, false] ∧
      w ≠ Xofs.rawWord (a := 3) [false, true] (by decide) ∧
      w ≠ Xofs.rawWord (a := 3) [true, false, false] (by decide) ∧
      Xofs.rawWord (a := 3) [] (by decide) ≠ Xofs.rawWord (a := 3) [false] (by decide) ∧
      Fintype.card (Xofs.RawWord 3) = 15 := by
  decide

private def zeroStream : ExtendableOutput where
  read _ n := List.replicate n 0
  length_read _ _ := List.length_replicate
  take_read _ _ _ h := by simp only [List.take_replicate, Nat.min_eq_left h]

-- `shake256QueryInput_of_queryTable_ne` applies even when `H.h128 ≠ G.h128` globally (differing on
-- long inputs `x.length > a`), as long as `h128` agrees on `x.length ≤ a` at `b`.
example :
    let h128' : ExtendableOutput := zeroStream.withPrefixes fun x =>
      if x.length = 3 then some [1] else none
    let h256' : ExtendableOutput := zeroStream.withPrefixes fun x =>
      if x = [true] then some [1] else none
    let H : Xofs := ⟨zeroStream, zeroStream⟩
    let G : Xofs := ⟨h128', h256'⟩
    H.h128 ≠ G.h128 ∧
      ∃ raw, Xofs.shake256QueryInput (some (Xofs.queryAddress 2 true [true] (by decide))) =
        some raw ∧ H.h256.read raw 1 ≠ G.h256.read raw 1 := by
  intro h128' h256' H G
  refine ⟨fun heq => by
      have hb : zeroStream.read [false, false, false] 1 = h128'.read [false, false, false] 1 :=
        congrArg (fun f => f.read [false, false, false] 1) heq
      exact (by decide : [0] ≠ ([1] : List Byte)) hb,
    Xofs.shake256QueryInput_of_queryTable_ne (a := 2) (b := 1) (H := H) (G := G)
      (fun x hx => by
        have hne : x.length ≠ 3 := by omega
        simp [H, G, h128', ExtendableOutput.withPrefixes, hne])
      (addr := some (Xofs.queryAddress 2 true [true] (by decide)))
      (by
        simp only [Option.any_some, decide_eq_true_eq]
        intro eq
        have hbit := congrArg List.ofFn eq
        rw [Xofs.queryTable_queryAddress, Xofs.queryTable_queryAddress] at hbit
        exact (by decide : [0] ≠ ([1] : List Byte)) (Keccak.bytesToBitsLE_injective hbit))⟩
