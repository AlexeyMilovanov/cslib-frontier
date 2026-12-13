/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.Static
import CslibFrontier.Crypto.Computational.Pairing.SOK
import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE
import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE.Security
import CslibFrontier.Crypto.Protocols.Signcryption.Security
import CslibFrontier.Crypto.Protocols.TripartiteDH
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.BLSSignature
import CslibFrontierTests.Crypto.Pairing
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Pairing, Diffie-Hellman, IBE, and signcryption tests
-/

set_option linter.privateModule false

/-!
## Tests for Joux One-Round Tripartite Diffie–Hellman Key Exchange

Tests for `CslibFrontier.Crypto.Protocols.TripartiteDH` over the shared `ZMod p` pairing fixture
(`CslibFrontierTests.Crypto.PrimeFieldGroups`):

* Non-vacuity and uniform strict PPT execution (`isPPTOn_jouxExecutionProb`) and three-party
  agreement (`jouxKeyExchangeProb_correct` and concrete `ZMod 7` calculations).
* Active man-in-the-middle support witness: a concrete `ZMod 7` execution in
  `jouxMitmExecution` where Alice and Carol derive `3`, Bob derives `2 ≠ 3`, and the attacker
  recovers both keys.
-/
namespace CslibFrontierTests.Crypto.TripartiteDH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.TripartiteDH Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups

/-- Symmetric modular-multiplication pairing function on encoded bitstrings for `testPairing`. -/
private def testPairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Symmetric `ZMod p` pairing family over `primeFields` for testing non-vacuity and concrete
executions. -/
private noncomputable abbrev testPairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun _ u v => u * v)
    (fun _ α β => by simp [primeFields, PrimeOrderGroupFamily.self])
    testPairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [testPairEncoded, primeFields, PrimeOrderGroupFamily.self, ofBits_bits,
        ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

/-- Prime order `7` parameters in `testPairing`. -/
private noncomputable abbrev d7 : primeFields.Desc := ⟨7, by decide⟩

/-- Constant setup selecting `ZMod 7`. -/
private noncomputable def setup7 (_n : ℕ) : PMF primeFields.Desc := PMF.pure d7

/-- Concrete `ZMod 7` three-party agreement matching `testPairing`, together with PPT and
correctness witnesses for `jouxKeyExchangeProb`. -/
private theorem joux_zmod7_agreement_and_ppt :
    ((3 : ZMod 7) • testPairing.pair d7 ((4 : ZMod 7) • testPairing.G₀.generator d7)
        ((5 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7)) ∧
      ((4 : ZMod 7) • testPairing.pair d7 ((3 : ZMod 7) • testPairing.G₀.generator d7)
        ((5 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7)) ∧
      ((5 : ZMod 7) • testPairing.pair d7 ((4 : ZMod 7) • testPairing.G₀.generator d7)
        ((3 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7)) ∧
      (jouxKeyExchangeProb testPairing setup7).Correct ∧
      IsPPTOn encUnary (encJouxOutcome testPairing)
        (fun n => jouxExecutionProb testPairing n d7) := by
  have hA : (3 : ZMod 7) • testPairing.pair d7 ((4 : ZMod 7) • testPairing.G₀.generator d7)
      ((5 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7) := by
    rw [testPairing.pair_smul_generator_smul_generator, smul_smul]
    decide
  have hB : (4 : ZMod 7) • testPairing.pair d7 ((3 : ZMod 7) • testPairing.G₀.generator d7)
      ((5 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7) := by
    rw [testPairing.pair_smul_generator_smul_generator, smul_smul]
    decide
  have hC : (5 : ZMod 7) • testPairing.pair d7 ((4 : ZMod 7) • testPairing.G₀.generator d7)
      ((3 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7) := by
    rw [testPairing.pair_smul_generator_smul_generator, smul_smul]
    decide
  have hppt : IsPPTOn encUnary (encJouxOutcome testPairing)
      (fun n => jouxExecutionProb testPairing n d7) :=
    isPPTOn_jouxExecutionProb testPairing (ComputableInPolyTime.id' (encIn := encUnary))
      (ComputableInPolyTime.const d7)
  exact ⟨hA, hB, hC, jouxKeyExchangeProb_correct testPairing setup7, hppt⟩

/-- Concrete `ZMod 7` active MitM execution witness in `jouxMitmExecution testPairing d7`:
at exponents `(α, β, γ, α', β') = (2, 5, 3, 2, 4)`, Alice and Carol share transcript `acT` and
key `3`, honest Bob sees transcript `bobT` and key `2 ≠ 3`, and the attacker recovers both
keys. -/
private theorem joux_mitm_support_witness :
    let acT : JouxTranscript testPairing :=
      ⟨d7, (2 : ZMod 7) • testPairing.G₀.generator d7,
        (2 : ZMod 7) • testPairing.G₁.generator d7,
        (4 : ZMod 7) • testPairing.G₀.generator d7,
        (3 : ZMod 7) • testPairing.G₁.generator d7⟩
    let bobT : JouxTranscript testPairing :=
      ⟨d7, (2 : ZMod 7) • testPairing.G₀.generator d7,
        (2 : ZMod 7) • testPairing.G₁.generator d7,
        (5 : ZMod 7) • testPairing.G₀.generator d7,
        (3 : ZMod 7) • testPairing.G₁.generator d7⟩
    let outcome : JouxMitmOutcome testPairing :=
      { aliceView := ⟨acT, (3 : ZMod 7)⟩
        bobView := ⟨bobT, (2 : ZMod 7)⟩
        carolView := ⟨acT, (3 : ZMod 7)⟩
        adversaryACKey := (3 : ZMod 7)
        adversaryBobKey := (2 : ZMod 7) }
    outcome ∈ (jouxMitmExecution testPairing d7).support ∧
      outcome.aliceView.key = (3 : ZMod 7) ∧
      outcome.bobView.key = (2 : ZMod 7) ∧
      outcome.carolView.key = (3 : ZMod 7) ∧
      outcome.adversaryACKey = outcome.aliceView.key ∧
      outcome.adversaryBobKey = outcome.bobView.key ∧
      outcome.aliceView.key ≠ outcome.bobView.key := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, by decide⟩
  simp only [jouxMitmExecution, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    _root_.PMF.mem_support_bind_iff, _root_.PMF.mem_support_pure_iff,
    PMF.mem_support_uniformOfFintype, true_and]
  refine ⟨2, 5, 3, 2, 4, ?_⟩
  have hKey (a b c r : ZMod 7) (hr : a * b * c = r) :
      a • testPairing.pair d7 (b • testPairing.G₀.generator d7)
          (c • testPairing.G₁.generator d7) = r := by
    rw [testPairing.pair_smul_generator_smul_generator, smul_smul]
    change (a * (b * c)) • (1 : ZMod 7) = r
    rw [smul_eq_mul, mul_one, ← mul_assoc]
    exact hr
  rw [hKey 2 4 3 3 (by decide), hKey 5 2 3 2 (by decide), hKey 3 4 2 3 (by decide),
    hKey 4 2 3 3 (by decide), hKey 2 5 3 2 (by decide)]

end CslibFrontierTests.Crypto.TripartiteDH

/-!
## Sakai–Kasahara identity-based encryption: checked instances

Non-vacuous concrete evaluations for
`Cslib.Crypto.SakaiKasaharaIBE` over prime order `ZMod 7` with multiplication as the bilinear
pairing:

1. **Positive prime-order regime (`ZMod 7`):** `DecidableEq` on `Ciphertext`, concrete `encrypt`
   output (`ct7 = ⟨5, 0⟩`), extracted key `extractKey 2 4 = 6`, exhaustive `decrypt`/`encrypt`
   completeness across all `(r, m)` at `(s = 2, id = 4)`, and exhaustive identity key uniqueness
   on `(s = 2, id = 4)`.
2. **Negative and degenerate boundaries:** forbidden identity `id = -2 = 5` (`u = 0` for all `r`,
   no key `sk : ZMod 7` decrypts or matches the pairing equation), wrong-identity failure,
   tampered `u`/`v` rejection, and `zeroPairing7` losing nondegeneracy and identity binding.
-/

section

namespace CslibFrontierTests.Crypto.SakaiKasaharaIBE

open Cslib.Crypto.SakaiKasaharaIBE

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Positive Prime-Order Regime (`ZMod 7`) -/

/-- Pairing parameters over `ZMod 7` with `g₁ = 1`, `g₂ = 3`, and multiplication as pairing. -/
def skParams7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  g₁ := 1
  g₂ := 3
  pair := LinearMap.mul (ZMod 7) (ZMod 7)

/-- Concrete ciphertext encrypting `m = 5` under master secret `2` to `id = 4` with `r = 3`. -/
def ct7 : Ciphertext (ZMod 7) (ZMod 7) :=
  skParams7.encrypt (skParams7.mpk 2) 4 3 5

private theorem extractKey7_eq (s id k : ZMod 7) (hk : (s + id) * k = 1) :
    skParams7.extractKey s id = k := by
  have hne : s + id ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hk
    exact absurd hk (by decide)
  have hinv : (s + id)⁻¹ = k :=
    mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hk])
  dsimp only [Params.extractKey, skParams7]
  rw [hinv, smul_eq_mul, mul_one]

/-- Concrete `encrypt` output (`DecidableEq` on `Ciphertext`), extracted key `6`, and decryption
across all `(r, m)` at `(s = 2, id = 4)`. -/
example :
    ct7 = ⟨5, 0⟩ ∧ ct7 ≠ ⟨5, 1⟩ ∧ skParams7.extractKey 2 4 = 6 ∧
      ∀ r m : ZMod 7,
        skParams7.decrypt (skParams7.extractKey 2 4)
          (skParams7.encrypt (skParams7.mpk 2) 4 r m) = m := by
  refine ⟨by decide, by decide, extractKey7_eq 2 4 6 (by decide), ?_⟩
  rw [extractKey7_eq 2 4 6 (by decide)]
  decide

/-- Exhaustive pairing characterization of `extractKey 2 4` on `ZMod 7`. -/
example :
    ∀ sk : ZMod 7,
      skParams7.pair sk (skParams7.mpk 2 + 4 • skParams7.g₂) =
          skParams7.pair skParams7.g₁ skParams7.g₂ ↔
        sk = skParams7.extractKey 2 4 := by
  rw [extractKey7_eq 2 4 6 (by decide)]
  decide

/-! ### 2. Negative and Degenerate Boundaries -/

/-- Forbidden identity `id = -2 = 5`: `ct.u` collapses to `0` for every `r`, no key `sk`
decrypts `r = 3` back to `5`, and no `sk` satisfies the identity pairing equation. -/
example :
    (∀ r : ZMod 7, (skParams7.encrypt (skParams7.mpk 2) 5 r 5).u = 0) ∧
      (∀ sk : ZMod 7, skParams7.decrypt sk (skParams7.encrypt (skParams7.mpk 2) 5 3 5) ≠ 5) ∧
      ¬ ∃ sk : ZMod 7,
          skParams7.pair sk (skParams7.mpk 2 + 5 • skParams7.g₂) =
            skParams7.pair skParams7.g₁ skParams7.g₂ := by
  decide

/-- Wrong-identity key failure for every valid key `id' ≠ 4` (`2 + id' ≠ 0`) and tampered
`u` / `v` rejection. -/
example :
    (∀ id' k' : ZMod 7, id' ≠ 4 → (2 + id') * k' = 1 →
        k' = skParams7.extractKey 2 id' ∧ skParams7.decrypt k' ct7 ≠ 5) ∧
      skParams7.decrypt (skParams7.extractKey 2 4) ⟨6, ct7.v⟩ ≠ 5 ∧
      skParams7.decrypt (skParams7.extractKey 2 4) ⟨ct7.u, 6⟩ ≠ 5 := by
  rw [extractKey7_eq 2 4 6 (by decide)]
  refine ⟨fun id' k' hne hk => ⟨(extractKey7_eq 2 id' k' hk).symm, ?_⟩,
    by decide, by decide⟩
  revert id' k' hne hk
  decide

/-- `skParams7` with the zero pairing. -/
private def zeroPairing7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  { skParams7 with pair := 0 }

/-- With the zero pairing, nondegeneracy at `g₂` fails and wrong identity `1 ≠ 4` still decrypts
the ciphertext for `id = 4` back to `5`. -/
example :
    ¬ (∀ u : ZMod 7, zeroPairing7.pair u zeroPairing7.g₂ = 0 → u = 0) ∧
      zeroPairing7.decrypt (zeroPairing7.extractKey 2 1)
        (zeroPairing7.encrypt (zeroPairing7.mpk 2) 4 3 5) = 5 := by
  decide

/-! ### 3. Word-level `Scheme` / `Security` Checks on `primePairing` -/

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.Pairing

/-- Concrete word-level `skExtract` on `ZMod 7` (`(2 + 3)⁻¹ * 3 = 2`), zero identity-sum boundary
(`skExtract` returns `0` when `4 + 3 ≡ 0`), and `skDecrypt`/`skEncryptWord` round-trip (`m = 5`). -/
example :
    skExtract primePairing ⟨d7, 3, 2⟩ 3 = (2 : ℕ).bits ∧
      skExtract primePairing ⟨d7, 3, 4⟩ 3 = (0 : ℕ).bits ∧
      let pk := (skKeyGenPair primePairing d7 3 2).1
      let skWord := skExtract primePairing ⟨d7, 3, 2⟩ 3
      let ct := skEncryptWord primePairing pk 3 4 (primePairing.GT.encode d7 (5 : ZMod 7))
      skDecrypt primePairing pk skWord ct = primePairing.GT.encode d7 (5 : ZMod 7) := by
  have hex := skExtract_eq_encode primePairing ⟨d7, 3, 2⟩ 3
  have h1 : (3 : ZMod 7) * ((2 : ZMod 7) + 3) = 1 := by decide
  have hc : ((2 : ZMod 7) + 3) ≠ 0 := by decide
  have hinv : ((2 : ZMod 7) + 3)⁻¹ = 3 := by
    rw [← one_mul ((2 : ZMod 7) + 3)⁻¹, ← h1, mul_assoc, mul_inv_cancel₀ hc, mul_one]
  refine ⟨?_, by decide, ?_⟩
  · rw [hex]
    change PrimeFieldGroups.primeFields.encode d7
      (((2 : ZMod 7) + 3)⁻¹ * 3 • (1 : ZMod 7)) = (2 : ℕ).bits
    rw [smul_eq_mul, mul_one, mul_comm, hinv]
    decide
  · have hpk : (skKeyGenPair primePairing d7 3 2).1 =
        { desc := d7,
          g₁Word := primePairing.G₀.encode d7 ((3 : ZMod d7.val) • primePairing.G₀.generator d7),
          pkWord :=
            primePairing.G₁.encode d7 ((2 : ZMod d7.val) • primePairing.G₁.generator d7) } := by
      unfold skKeyGenPair
      rw [primePairing.G₀.smul_encode, primePairing.G₁.smul_encode]
      simp only [Nat.cast_ofNat]
    have hdec := skDecrypt_skEncryptWord primePairing d7 3 2 3 4 (5 : ZMod 7) hc
    simp only [Nat.cast_ofNat] at hdec hex
    dsimp only
    rw [hpk, hex]
    exact hdec

/-- Non-trivial input-reading `SelectiveIBEAdversaryOf ℕ Bool` witness querying channel `false`
in both `choose` and `guess`. -/
private def inputReadingSelectiveAdv : SelectiveIBEAdversaryOf ℕ Bool where
  target n := pure (true :: encUnary n, false :: encUnary n)
  choose _ st₀ mpk := do
    let reply ← List.take 16 <$> ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, st₀)
    return { msg₀ := mpk.length, msg₁ := mpk.length + reply.length + 1, state := reply }
  guess _ st₁ ct := do
    let reply ← List.take 16 <$> ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, ct)
    return decide (reply = st₁)

/-- `inputReadingSelectiveAdv` satisfies `SelectiveIBEAdversaryOf.IsPPT encNat`, and its
`QDBDHI` reduction `qdbdhiAdversary` is uniform strict-PPT. -/
example : inputReadingSelectiveAdv.IsPPT encNat ∧
    ∀ (P : PairingGroupFamily) (bit : Bool),
      (qdbdhiAdversary P (fun n => n + 1) bit inputReadingSelectiveAdv).IsPPT := by
  have hA : inputReadingSelectiveAdv.IsPPT encNat := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [inputReadingSelectiveAdv]
      have _ : ComputableInPolyTime (fun n : ℕ => encUnary n) encUnary encBits :=
        ComputableInPolyTime.of_eq fun _ => rfl
      realize_ppt
    · dsimp only [inputReadingSelectiveAdv]
      realize_ppt
    · dsimp only [inputReadingSelectiveAdv, Encryption.encGuessInput]
      realize_ppt
  exact ⟨hA, fun P bit =>
    isPPT_qdbdhiAdversary P (fun n => n + 1) (by realize_ppt) bit inputReadingSelectiveAdv hA⟩

end CslibFrontierTests.Crypto.SakaiKasaharaIBE

end

/-!
## Passive SOK key-exchange step: nonvacuity check

Concrete nonvacuity check for `CslibFrontier.Crypto.Computational.Pairing.SOK`:

* **Fixed-group `EavSecure` nonvacuity:** derives `not_sokKeyExchange_eavSecure_const` by reusing
  `CslibFrontierTests.Crypto.BLSSignature.not_decisionBDH_const` through the PPT inverse of
  `sokEavToDBDH`.
-/

namespace CslibFrontierTests.Crypto.SakaiOhgishiKasahara

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PairingGroupFamily
open Cslib.Crypto.KeyExchange
open Turing.MultiTapeTM

/-! ### Fixed-group passive eavesdropper nonvacuity via `BLSSignature.not_decisionBDH_const` -/

open scoped KeyExchange in
/-- On a constant group `d`, passive security of `sokKeyExchange` fails by reduction from
`BLSSignature.not_decisionBDH_const` through the PPT inverse of `sokEavToDBDH`. -/
theorem not_sokKeyExchange_eavSecure_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ (P.sokKeyExchange fun _ => PMF.pure d).EavSecure
        P.encSOKTranscript P.encSOKKey fun _ => P.sokIdealKey := by
  intro hsec
  refine BLSSignature.not_decisionBDH_const P d fun D hD => ?_
  let A : Eavesdropper P.SOKTranscript P.SOKKey :=
    fun n v => D n v.transcript.groupParameters v.transcript.masterPubZero
      v.transcript.masterPubOne v.transcript.aliceShare v.transcript.bobShare v.key
  have hkey : ComputableInPolyTime
      (fun p : ℕ × View P.SOKTranscript P.SOKKey =>
        P.GT.encode p.2.transcript.groupParameters p.2.key)
      (encEavInput P.encSOKTranscript P.encSOKKey) encBits := by
    change ComputableInPolyTime
      (fun p : ℕ × View P.SOKTranscript P.SOKKey => P.encSOKKey p.2.transcript p.2.key) _ _
    fun_prop
  have hA : A.IsPPT P.encSOKTranscript P.encSOKKey :=
    IsPPTOn.preprocess (input := encEavInput P.encSOKTranscript P.encSOKKey) hD
      (prepare := fun p : ℕ × View P.SOKTranscript P.SOKKey =>
        (⟨p.1, p.2.transcript.groupParameters, p.2.transcript.masterPubZero,
          p.2.transcript.masterPubOne, p.2.transcript.aliceShare, p.2.transcript.bobShare,
          p.2.key⟩ : P.DBDHInput))
      (by fun_prop)
  have hEq : P.sokEavToDBDH A = D := rfl
  simpa only [realGame_sokKeyExchange, idealGame_sokKeyExchange, hEq] using hsec A hA

end CslibFrontierTests.Crypto.SakaiOhgishiKasahara

/-!
## Static Diffie–Hellman and ElGamal key recovery: checked instances and probes

Concrete checks for `CslibFrontier/Crypto/Computational/DiffieHellman/Static.lean` under module
encapsulation:

* In any `ZMod q`-module `G`, every 0-query static-DH adversary wins `sdhExperiment` with
  probability `1 / q` (`sdhAdvantage_of_isQueryBounded_zero`).
* In `ZMod 5` with generator `1`, the 1-query SDH adversary `queryOneSDH 5` wins with probability
  `1`, and `sdhToElGamalKeyRecovery` turns it into a 1-query ElGamal key-recovery adversary with
  advantage `1` whose queries all have second component `0`; `dlToSDH` and
  `elGamalKeyRecoveryToSDH` preserve advantages and query budgets on concrete instances.
* Probe 1 shows that negating the first ciphertext component (`(-v, 0)` for `(1 / v, 1)`) is
  essential: querying `(v, 0)` instead returns a different reply from `sdhOracle` at `α = 1, v = 1`
  and drops the advantage of `queryOneSDH 5` from `1` to `1 / 5`.
* Probe 2 shows that the `+ 1` query in `isQueryBounded_elGamalKeyRecoveryToSDH` (`Q + 1`) is
  needed because `ElGamalKeyRecoveryAdversary` receives the public key `α • g` whereas
  `SDHAdversary` receives no initial group element: `zeroQueryKeyRecovery` makes `0` decryption
  queries and wins with probability `1` (and `elGamalKeyRecoveryToSDH 1` turns it into a 1-query
  SDH adversary with advantage `1`), whereas every 0-query SDH adversary in `ZMod 5` wins with
  probability `1 / 5 ≠ 1`.
-/
namespace CslibFrontierTests.Crypto.StaticDH

open Cslib Cslib.Probability Cslib.Crypto
open scoped NNReal ENNReal

section General

variable {G : Type} [AddCommGroup G] (q : ℕ) [NeZero q] [Module (ZMod q) G]

/-- Every 0-query SDH adversary in a `ZMod q`-module wins with probability `1 / q`. -/
private theorem sdhAdvantage_of_isQueryBounded_zero (A : SDHAdversary G q)
    (h : A.IsQueryBounded 0) :
    sdhAdvantage q A = (q : ℝ≥0)⁻¹ := by
  classical
  have hno : A.QueriesSatisfy fun _ => False :=
    OracleComp.IsCostBounded.of_le h fun r => by cases r <;> simp
  have hrun (α : ZMod q) : ProbComp.eval (A.run (sdhOracle q α)) =
      ProbComp.eval (A.run (sdhOracle q 0)) :=
    hno.eval_run_congr fun _ hq => hq.elim
  simp only [sdhAdvantage, Experiment.succProbability, sdhExperiment, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, hrun]
  rw [Game.succProbability, PMF.bind_comm, PMF.bind_apply]
  simp only [PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast]

end General

/-! ### Concrete checks in `ZMod 5` with generator `1` -/

/-- The 1-query SDH adversary in `ZMod q` that queries `1` and returns the reply `α • 1 = α`. -/
private def queryOneSDH (q : ℕ) : SDHAdversary (ZMod q) q :=
  ProbOracleComp.query (spec := SDHSpec (ZMod q)) 1

private theorem isQueryBounded_queryOneSDH (q : ℕ) : (queryOneSDH q).IsQueryBounded 1 :=
  ProbOracleComp.IsQueryBounded.query 1

private theorem sdhAdvantage_queryOneSDH (q : ℕ) [NeZero q] :
    sdhAdvantage q (queryOneSDH q) = 1 := by
  simp only [sdhAdvantage, Experiment.succProbability, sdhExperiment, queryOneSDH,
    ProbOracleComp.run_query, sdhOracle, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    smul_eq_mul, mul_one, decide_true, PMF.bind_const]
  simp [Game.succProbability]

-- In `ZMod 5` with generator `1`, `sdhToElGamalKeyRecovery (queryOneSDH 5)` recovers the secret
-- key with probability `1` using `1` decryption query, and its converse `elGamalKeyRecoveryToSDH`
-- has SDH advantage `1` with budget `2 = 1 + 1`.
example :
    elGamalKeyRecoveryAdvantage 5 (1 : ZMod 5) (sdhToElGamalKeyRecovery (queryOneSDH 5)) = 1 ∧
      sdhAdvantage 5
        (elGamalKeyRecoveryToSDH (1 : ZMod 5) (sdhToElGamalKeyRecovery (queryOneSDH 5))) = 1 ∧
      (elGamalKeyRecoveryToSDH (1 : ZMod 5)
        (sdhToElGamalKeyRecovery (queryOneSDH 5))).IsQueryBounded 2 ∧
      ∀ u : ZMod 5, (sdhToElGamalKeyRecovery (queryOneSDH 5) u).IsQueryBounded 1 ∧
        (sdhToElGamalKeyRecovery (queryOneSDH 5) u).QueriesSatisfy (fun ct => ct.2 = 0) :=
  ⟨by rw [elGamalKeyRecoveryAdvantage_sdhToElGamalKeyRecovery, sdhAdvantage_queryOneSDH],
    by rw [sdhAdvantage_elGamalKeyRecoveryToSDH,
        elGamalKeyRecoveryAdvantage_sdhToElGamalKeyRecovery, sdhAdvantage_queryOneSDH],
    isQueryBounded_elGamalKeyRecoveryToSDH (1 : ZMod 5)
      (isQueryBounded_sdhToElGamalKeyRecovery (isQueryBounded_queryOneSDH 5)),
    fun u => ⟨isQueryBounded_sdhToElGamalKeyRecovery (isQueryBounded_queryOneSDH 5) u,
      queriesSatisfy_sdhToElGamalKeyRecovery (queryOneSDH 5) u⟩⟩

-- In `ZMod 5`, `dlToSDH 1 pure` wins `sdhExperiment` with probability `1` and makes `1` query.
example :
    sdhAdvantage 5 (dlToSDH (1 : ZMod 5) pure) = 1 ∧
      (dlToSDH (1 : ZMod 5) pure).IsQueryBounded 1 ∧
      (dlToSDH (1 : ZMod 5) pure).QueriesSatisfy (· = (1 : ZMod 5)) := by
  refine ⟨?_, isQueryBounded_dlToSDH 1 pure, queriesSatisfy_dlToSDH 1 pure⟩
  simp only [sdhAdvantage_dlToSDH, dlAdvantage, Experiment.succProbability, dlExperiment,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, smul_eq_mul, mul_one, decide_true,
    PMF.bind_const]
  simp [Game.succProbability]

/-! ### Probes for algebraic choice and query budget -/

-- Probe 1: negating the first ciphertext component (`(-v, 0)` for `(1 / v, 1)`) is essential.
-- Without negation, querying `(v, 0)` returns `-(α • v)` instead of `α • v` (`α = 1, v = 1`),
-- and a reduction querying `(v, 0)` on `queryOneSDH 5` wins only when `-α = α` (`α = 0`), with
-- probability `1 / 5` instead of `1`.
example :
    ProbComp.eval (elGamalDecryptOracle 5 (1 : ZMod 5) ((1 : ZMod 5), (0 : ZMod 5))) ≠
      ProbComp.eval (sdhOracle 5 (1 : ZMod 5) (1 : ZMod 5)) := by
  intro h
  have h1 := congrArg (fun p => p (1 : ZMod 5)) h
  have hne : (1 : ZMod 5) ≠ -1 := by decide
  simp [elGamalDecryptOracle, sdhOracle, hne] at h1

/-- A faulty key-recovery reduction that queries `(v, 0)` without negating `v`. -/
private def unnegatedReduction {q : ℕ} {G : Type} [AddCommGroup G] (A : SDHAdversary G q) :
    ElGamalKeyRecoveryAdversary G q :=
  fun _ => ProbOracleComp.simulate (fun v => ProbOracleComp.query (v, 0)) A

example :
    elGamalKeyRecoveryAdvantage 5 (1 : ZMod 5) (unnegatedReduction (queryOneSDH 5)) = 1 / 5 := by
  have hiff (α : ZMod 5) : (-α = α) ↔ (0 : ZMod 5) = α := by decide +revert
  simp only [elGamalKeyRecoveryAdvantage, Experiment.succProbability, elGamalKeyRecoveryExperiment,
    unnegatedReduction, queryOneSDH, ProbOracleComp.run_simulate, ProbOracleComp.run_query,
    elGamalDecryptOracle, zero_sub, smul_eq_mul, mul_one,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind, hiff]
  rw [Game.succProbability, PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, one_div, Nat.cast_ofNat]

-- Probe 2: the extra query in `isQueryBounded_elGamalKeyRecoveryToSDH` (`Q + 1`) is needed
-- because `ElGamalKeyRecoveryAdversary` receives the public key `u = α • g` as input whereas
-- `SDHAdversary` receives no input: in `ZMod 5`, `zeroQueryKeyRecovery` makes `0` decryption
-- queries and wins with probability `1` (and `elGamalKeyRecoveryToSDH 1` turns it into a 1-query
-- SDH adversary with advantage `1`), whereas every 0-query SDH adversary in `ZMod 5` has
-- advantage `1 / 5 ≠ 1`.
private def zeroQueryKeyRecovery : ElGamalKeyRecoveryAdversary (ZMod 5) 5 :=
  fun u => pure u

example :
    (∀ u : ZMod 5, (zeroQueryKeyRecovery u).IsQueryBounded 0) ∧
      elGamalKeyRecoveryAdvantage 5 (1 : ZMod 5) zeroQueryKeyRecovery = 1 ∧
      (elGamalKeyRecoveryToSDH (1 : ZMod 5) zeroQueryKeyRecovery).IsQueryBounded 1 ∧
      sdhAdvantage 5 (elGamalKeyRecoveryToSDH (1 : ZMod 5) zeroQueryKeyRecovery) = 1 ∧
      ∀ A : SDHAdversary (ZMod 5) 5, A.IsQueryBounded 0 →
        sdhAdvantage 5 A = 1 / 5 ∧ sdhAdvantage 5 A ≠ 1 := by
  have hwin : elGamalKeyRecoveryAdvantage 5 (1 : ZMod 5) zeroQueryKeyRecovery = 1 := by
    simp only [elGamalKeyRecoveryAdvantage, Experiment.succProbability,
      elGamalKeyRecoveryExperiment, zeroQueryKeyRecovery, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, smul_eq_mul, mul_one, decide_true,
      PMF.bind_const]
    simp [Game.succProbability]
  refine ⟨fun u => OracleComp.IsCostBounded.pure u 0, hwin,
    isQueryBounded_elGamalKeyRecoveryToSDH (1 : ZMod 5)
      (fun u => OracleComp.IsCostBounded.pure u 0),
    by rw [sdhAdvantage_elGamalKeyRecoveryToSDH, hwin],
    fun A hA => ?_⟩
  have hAeq : sdhAdvantage 5 A = 1 / 5 := by
    rw [sdhAdvantage_of_isQueryBounded_zero 5 A hA, one_div, Nat.cast_ofNat]
  refine ⟨hAeq, ?_⟩
  rw [hAeq]
  norm_num

/-- External `module` clients can unfold all three explicit static-DH / ElGamal key-recovery
reductions in `DiffieHellman/Static.lean` by definitional equality. -/
example {G : Type} [AddCommGroup G] {q : ℕ} (g : G) (A : G → ProbComp (ZMod q))
    (S : SDHAdversary G q) (B : ElGamalKeyRecoveryAdversary G q) (u : G) :
    (dlToSDH g A =
        (do
          let v ← ProbOracleComp.query (spec := SDHSpec G) g
          ProbOracleComp.sample (A v))) ∧
      (sdhToElGamalKeyRecovery S u =
        ProbOracleComp.simulate (fun v => ProbOracleComp.query (-v, 0)) S) ∧
      (elGamalKeyRecoveryToSDH g B =
        (do
          let v ← ProbOracleComp.query (spec := SDHSpec G) g
          ProbOracleComp.simulate
            (fun ct : G × G => do
              let w ← ProbOracleComp.query (spec := SDHSpec G) ct.1
              return ct.2 - w)
            (B v))) :=
  ⟨rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.StaticDH

/-!
## Tests for Fixed-Group Algebraic Core of Zheng Signcryption (SDSS1 and SDSS2)

Executable `decide` checks, two-fork key extraction, and negative/forgery boundary witnesses for
`Cslib.Crypto.Protocols.Signcryption`:

1. **Completeness and `DecidableEq (Ciphertext _ _)` over `ZMod 7`:** `signcrypt1`/`unsigncrypt1`
   (`ct1Sample = ⟨0, 0, 4⟩`, `m = 4`) and `signcrypt2`/`unsigncrypt2` (`ct2Sample = ⟨1, 1, 3⟩`
   with `r = 1 ≠ 0`, `m = 5`) roundtrip concretely while distinguishing distinct ciphertexts.
2. **Two-fork sender extraction over `ZMod 7`:** equal recovered keys on distinct transcripts
   extract `xA = 3` (`3 • 2 = 6`) via `extractSK1` (`(0, 4)`, `(1, 3)`) and `extractSK2`
   (`(1, 3)`, `(3, 4)`).
3. **Negative and forgery boundaries:** zero-denominator collapses (`m = 1` for `SDSS1`, `m = 6` for
   `SDSS2`), keyless `c.s = 0` forgery `⟨4 + kdf7 0, hash7 0 4, 0⟩` rejection on both
   `unsigncrypt1` and `unsigncrypt2`, `yA`-independent `c.r = 0` rejection on `unsigncrypt2`,
   wrong-sender (`yA' = 2 • 2 ≠ 3 • 2`) and wrong-recipient (`xB' = 2 ≠ 5`) rejection, tampered
   `ct`/`r`/`s` rejection, and `g = 0` key degeneracy.
-/

namespace CslibFrontierTests.Crypto.Signcryption

open Cslib.Crypto.Protocols.Signcryption

section

/-- Toy hash function `H7 K m = 2 * K + m + 1` over `ZMod 7`. -/
def hash7 (K m : ZMod 7) : ZMod 7 :=
  2 * K + m + 1

/-- Toy KDF `kdf7 K = 3 * K` over `ZMod 7`. -/
def kdf7 (K : ZMod 7) : ZMod 7 :=
  3 * K

/-- Sample `SDSS1` ciphertext over `ZMod 7` (`g = 2`, `xA = 3`, `xB = 5`, `k = 5`, `m = 4`). -/
def ct1Sample : Ciphertext (ZMod 7) 7 :=
  signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 4

/-- Sample `SDSS2` ciphertext over `ZMod 7` (`g = 2`, `xA = 3`, `xB = 5`, `k = 5`, `m = 5`,
with nonzero commitment `r = 1`). -/
def ct2Sample : Ciphertext (ZMod 7) 7 :=
  signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 5

/-- `SDSS1` and `SDSS2` concrete completeness, recovered key checks, and `Ciphertext`
`DecidableEq` checks over `ZMod 7`. -/
theorem sdss_completeness_and_decidable_eq :
    recoverKey1 (2 : ZMod 7) (3 • 2) 5 ct1Sample.r ct1Sample.s = (1 : ZMod 7) ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ct1Sample = some 4 ∧
      recoverKey2 (2 : ZMod 7) (3 • 2) 5 ct2Sample.r ct2Sample.s = (1 : ZMod 7) ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ct2Sample = some 5 ∧
      (ct1Sample = ⟨0, 0, 4⟩) ∧
      (ct2Sample = ⟨1, 1, 3⟩) ∧
      (ct1Sample ≠ ⟨0, 0, 5⟩) := by
  decide +kernel

/-- Two-fork extraction recovers `xA = 3` (`3 • 2 = 6`) for both `SDSS1` and `SDSS2` over
`ZMod 7`. -/
theorem two_fork_sender_extraction :
    recoverKey1 (q := 7) (2 : ZMod 7) (3 • 2) 5 0 4 =
        recoverKey1 (q := 7) (2 : ZMod 7) (3 • 2) 5 1 3 ∧
      extractSK1 (q := 7) 0 4 1 3 = 3 ∧
      extractSK1 (q := 7) 0 4 1 3 • (2 : ZMod 7) = 3 • 2 ∧
      recoverKey2 (q := 7) (2 : ZMod 7) (3 • 2) 5 1 3 =
        recoverKey2 (q := 7) (2 : ZMod 7) (3 • 2) 5 3 4 ∧
      extractSK2 (q := 7) 1 3 3 4 = 3 ∧
      extractSK2 (q := 7) 1 3 3 4 • (2 : ZMod 7) = 3 • 2 := by
  decide +kernel

/-- Sharp negative boundaries: zero-denominator collapses (`m = 1` for `SDSS1`, `m = 6` for
`SDSS2`), `c.s = 0` keyless forgery rejection on both schemes, `c.r = 0` rejection on `SDSS2`,
wrong-sender (`yA' = 2 • 2`) and wrong-recipient (`xB' = 2`) rejection, tampered `ct`/`r`/`s`,
and `g = 0` degeneracy. -/
theorem negative_boundaries :
    (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1).s = 0 ∧
      recoverKey1 (2 : ZMod 7) (3 • 2) 5
          (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1).r
          (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1).s = 0 ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1) = none ∧
      (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6).s = 0 ∧
      recoverKey2 (2 : ZMod 7) (3 • 2) 5
          (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6).r
          (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6).s = 0 ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6) = none ∧
      recoverKey1 (2 : ZMod 7) (3 • 2) 5 (hash7 0 4) 0 = 0 ∧
      recoverKey2 (2 : ZMod 7) (3 • 2) 5 (hash7 0 4) 0 = 0 ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨4 + kdf7 0, hash7 0 4, 0⟩ = none ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ⟨4 + kdf7 0, hash7 0 4, 0⟩ = none ∧
      recoverKey2 (q := 7) (2 : ZMod 7) (3 • 2) 5 0 1 = 5 • 2 ∧
      hash7 (5 • (2 : ZMod 7)) 0 = 0 ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ⟨0 + kdf7 (5 • (2 : ZMod 7)), 0, 1⟩ = none ∧
      unsigncrypt1 hash7 kdf7 2 (2 • 2) 5 ct1Sample = none ∧
      unsigncrypt2 hash7 kdf7 2 (2 • 2) 5 ct2Sample = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 2 ct1Sample = none ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 2 ct2Sample = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨ct1Sample.ct + 1, ct1Sample.r, ct1Sample.s⟩ = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨ct1Sample.ct, ct1Sample.r + 1, ct1Sample.s⟩ = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨ct1Sample.ct, ct1Sample.r, ct1Sample.s + 1⟩ = none ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ⟨ct2Sample.ct + 1, ct2Sample.r, ct2Sample.s⟩ = none ∧
      recoverKey1 (0 : ZMod 7) (3 • 0) 5 ct1Sample.r ct1Sample.s = 0 ∧
      recoverKey2 (0 : ZMod 7) (3 • 0) 5 ct2Sample.r ct2Sample.s = 0 := by
  decide +kernel

/-- Concrete word-level two-fork extractor evaluations over `primeFields`: `ZMod 7` recovers
`encNat 3` on both `SDSS1` (`⟨0, 4, 1, 3⟩`) and `SDSS2` (`⟨1, 3, 3, 4⟩`), while at `q = 2`
degenerate equal-denominator transcripts return `encNat 0` (matching `ZMod.inv_zero`). -/
example :
    let d7 : CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields.Desc := ⟨7, by decide⟩
    let d2 : CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields.Desc := ⟨2, by decide⟩
    sdss1ExtractDLAdversaryWord CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
        (fun _ _ => pure ⟨0, 4, 1, 3⟩) 0 (d7, []) = pure (Turing.MultiTapeTM.encNat 3) ∧
      sdss2ExtractDLAdversaryWord CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
        (fun _ _ => pure ⟨1, 3, 3, 4⟩) 0 (d7, []) = pure (Turing.MultiTapeTM.encNat 3) ∧
      sdss1ExtractDLAdversaryWord CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
        (fun _ _ => pure ⟨0, 1, 1, 1⟩) 0 (d2, []) = pure (Turing.MultiTapeTM.encNat 0) ∧
      sdss2ExtractDLAdversaryWord CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
        (fun _ _ => pure ⟨1, 1, 1, 1⟩) 0 (d2, []) = pure (Turing.MultiTapeTM.encNat 0) := by
  simp only [sdss1ExtractDLAdversaryWord, sdss2ExtractDLAdversaryWord, pure_bind]
  refine ⟨congrArg (fun k => pure (Turing.MultiTapeTM.encNat k)) (by decide),
    congrArg (fun k => pure (Turing.MultiTapeTM.encNat k)) (by decide),
    congrArg (fun k => pure (Turing.MultiTapeTM.encNat k)) (by decide),
    congrArg (fun k => pure (Turing.MultiTapeTM.encNat k)) (by decide)⟩

end

end CslibFrontierTests.Crypto.Signcryption
