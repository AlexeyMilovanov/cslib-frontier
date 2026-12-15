/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PartiallyBlindSig.Scheme
public import CslibFrontier.Crypto.Computational.SchnorrSignature.ForkPass
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Computability.Probabilistic.OracleSimulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists

/-!
# Native forking pass for Abe–Okamoto partially blind signatures

This module realizes one native strict-PPT pass of `FiatShamir.forkingProgram` for the static-info
Abe–Okamoto scheme (`pbsWordROMScheme`) over a `PrimeOrderGroupFamily` `F`.

1. **Transcripts, banks, and sampler**: `pbsSampledTranscript` samples simulated transcripts
   `(cm, tag, challenge, signature)` in strict PPT using `F.pbsSampleSignerCoins` and
   `BitString.sampleList`, within `3 / 2 ^ n` statistical distance of `pbsWordSimulate`.
2. **Native forking pass (`pbsForkPass`)**: replays any guarded saved-coin machine
   `savedWordReplay`, programming simulated signing queries at `encPbsHashInput (cm, tag, msg)`
   and delegating random-oracle queries to `schnorrForkStep` on `SchnorrForkState`, certified
   strict PPT via `IsOraclePPTOn.run_interpret_preprocess`.
3. **Agreement (`eval_pbsForkPass`)**: proves exact distributional agreement with `forkRunWords` of
   `OracleComp.forkingAlgorithm` on `FiatShamir.forkingProgram (F.pbsHashPointEmbedding d)
   (F.pbsWordSigma d hm) (F.pbsDecodedForger d A)`.

## Main definitions

* `PbsForkTranscript`, `encPbsForkTranscript`, `PbsForkBanks`, `encPbsForkBanks`,
  `PbsForkPassInput`, `encPbsForkPassInput`: transcript, bank, and pass-input records with
  `enc_structure` encodings (reusing `SchnorrForkEntry` and `SchnorrForkState` from
  `SchnorrSignature.ForkPass`).
* `pbsTranscriptWords`, `pbsSampledTranscript`, `pbsSampledSimulate`, `pbsForkStep`,
  `pbsForkRun`, `pbsForkFinish`, `pbsForkPass`: simulated-transcript sampler and single native
  strict-PPT forking pass (mirroring `SchnorrSignature.ForkPass`).

## Main results

* `isPPTOn_pbsSampledTranscript`, `closeTo_simulateConversation_pbsSampledSimulate`,
  `eval_pbsSampledTranscript`: strict-PPT and distributional correctness of transcript sampling.
* `isPPTOn_pbsForkPass`, `eval_pbsForkPass`: uniform strict-PPT certificate and exact
  distributional agreement between `pbsForkPass` and `forkRunWords`.

## References

* Masayuki Abe and Tatsuaki Okamoto, *Provably Secure Partially Blind Signatures*, CRYPTO 2000.
* Mihir Bellare and Gregory Neven, *Multi-signatures in the plain public-key model and a
  general forking lemma*, CCS 2006.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
  Protocols.SigmaProtocol Protocols.ROMSignature
open scoped ENNReal NNReal

instance {G : Type*} [Nonempty G] : Nonempty (CommitPair G) :=
  ⟨⟨Classical.arbitrary G, Classical.arbitrary G⟩⟩

/-- Encoded simulated transcript `(cm, tag, challenge, signature)` for one signing call. -/
structure PbsForkTranscript where
  /-- Reconstructed commitment pair word `(a', b')`. -/
  cm : PbsCommitPairWord
  /-- Encoded public tag word `z`. -/
  tag : List Bool
  /-- Challenge bit-string word. -/
  challenge : List Bool
  /-- Encoded unblinded signature word. -/
  signature : List Bool
  deriving DecidableEq, Inhabited

/-- Framed encoding of `PbsForkTranscript`. -/
enc_structure encPbsForkTranscript : PbsForkTranscript where
  cm : encPbsCommitPairWord, tag : encBits, challenge : encBits, signature : encBits

/-- Presampled simulated transcripts and challenge answers for one pass. -/
structure PbsForkBanks where
  /-- Simulated transcripts, one consumed per oracle call. -/
  transcripts : List PbsForkTranscript
  /-- Challenge words, one consumed per fresh random-oracle query. -/
  answers : List (List Bool)

/-- Framed encoding of `PbsForkBanks`. -/
enc_structure encPbsForkBanks : PbsForkBanks where
  transcripts : (encList encPbsForkTranscript), answers : (encList encBits)

/-- Input of one native forking pass. -/
structure PbsForkPassInput where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Encoded `(pk, z)` pair word passed to the forger. -/
  publicKey : List Bool
  /-- Guarded saved coin tape of the forger. -/
  tape : List Bool
  /-- Presampled transcript and answer banks. -/
  banks : PbsForkBanks

/-- Framed encoding of `PbsForkPassInput`. -/
enc_structure encPbsForkPassInput : PbsForkPassInput where
  secParam : encUnary, publicKey : encBits, tape : encBits, banks : encPbsForkBanks

/-! ### Simulated transcripts -/

/-- Canonical word encoding of a typed `pbsWordSigma` transcript. -/
@[expose] def pbsTranscriptWords (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ} :
    ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord) →
      PbsForkTranscript
  | ((z, cm), chal, sig) =>
    ⟨F.toPbsCommitPairWord d cm, F.encode d z, List.ofFn chal, encPbsSignatureWord sig⟩

/-- Strict-PPT sampler of simulated `PbsForkTranscript` on public `(pk, z)` word pair. -/
@[expose] noncomputable def pbsSampledTranscript (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (pkz : List Bool) (w : ℕ) : ProbComp PbsForkTranscript := do
  let sc ← F.pbsSampleSignerCoins n d
  let eps ← BitString.sampleList w
  let (pk, z) := (Decoder.bits.pair Decoder.bits).decode pkz
  let q := F.order d
  let delta := ((ofBits eps + (q - ofBits sc.s % q)) % q).bits
  let sigW : PbsSignatureWord := ⟨sc.u, sc.s, sc.d, delta⟩
  return ⟨F.pbsReconCommitWord d pk z sigW, z, eps, encPbsSignatureWord sigW⟩

/-- `pbsSampledTranscript` is uniform strict PPT. -/
theorem isPPTOn_pbsSampledTranscript (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits encUnary))) encPbsForkTranscript
      (fun p => pbsSampledTranscript F p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have _ := F.isPPTOn_pbsSampleSignerCoins
  realize_ppt [pbsSampledTranscript]

/-- Typed simulator law induced by `pbsSampleSignerCoins`. -/
@[expose] noncomputable def pbsSampledSimulate (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {m : ℕ} (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) (eps : BitString m) :
    PMF ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) :=
  (ProbComp.eval (F.pbsSampleSignerCoins n d)).map fun scW =>
    let sc := F.decodePbsSignerCoins d scW
    let delta := F.challengeEmbedding d hm eps - sc.s
    let sig : Protocols.PartiallyBlindSig.Signature (F.order d) := ⟨sc.u, sc.s, sc.d, delta⟩
    ((y.2, reconCommit (F.generator d) y.1 y.2 sig), F.toPbsSignatureWord d sig)

/-- `pbsSampledSimulate` conversations stay within `3 / 2 ^ n` of `pbsWordSimulate`. -/
theorem closeTo_simulateConversation_pbsSampledSimulate (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) :
    CloseTo (simulateConversation (F.pbsWordSimulate d hm) y)
      (simulateConversation (pbsSampledSimulate F n d hm) y) (3 / 2 ^ n : ℝ≥0) := by
  unfold simulateConversation
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine CloseTo.bind_right _ fun eps _ => CloseTo.bind_left ?_ _
  let f : PbsSignerCoinsWord → (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord :=
    fun scW =>
      let sc := F.decodePbsSignerCoins d scW
      let delta := F.challengeEmbedding d hm eps - sc.s
      let sig : Protocols.PartiallyBlindSig.Signature (F.order d) := ⟨sc.u, sc.s, sc.d, delta⟩
      ((y.2, reconCommit (F.generator d) y.1 y.2 sig), F.toPbsSignatureWord d sig)
  have h := (F.closeTo_pbsSampleSignerCoins n d).map f
  simpa only [pbsWordSimulate, pbsSampledSimulate, f, PMF.map_comp, Function.comp_def,
    decodePbsSignerCoins_toWord] using h

private theorem toPbsSignatureWord_mem_pbsSampleSignerCoins (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) (c : BitString m)
    {scW : PbsSignerCoinsWord}
    (hsc : scW ∈ (ProbComp.eval (F.pbsSampleSignerCoins n d)).support) :
    F.toPbsSignatureWord d
      ⟨(F.decodePbsSignerCoins d scW).u, (F.decodePbsSignerCoins d scW).s,
        (F.decodePbsSignerCoins d scW).d,
        F.challengeEmbedding d hm c - (F.decodePbsSignerCoins d scW).s⟩ =
      ⟨scW.u, scW.s, scW.d,
        ((ofBits (List.ofFn c) + (F.order d - ofBits scW.s % F.order d)) %
          F.order d).bits⟩ := by
  supp_cases hsc [pbsSampleSignerCoins] with ⟨u, -, s, -, dv, -, rfl⟩
  have hsub : ((F.challengeEmbedding d hm c - (s : ZMod (F.order d))).val).bits =
      ((ofBits (List.ofFn c) + (F.order d - s % F.order d)) % F.order d).bits := by
    have hmod : (ofBits (List.ofFn c) + (F.order d - s % F.order d)) % F.order d =
        (F.challengeEmbedding d hm c - (s : ZMod (F.order d))).val := by
      rw [← ZMod.val_natCast (n := F.order d), Nat.cast_add,
        ZMod.natCast_sub_mod_eq_neg, ← sub_eq_add_neg]
      rfl
    exact congrArg Nat.bits hmod.symm
  ext <;> simp [toPbsSignatureWord, decodePbsSignerCoins, encScalar, encNat_apply,
    ZMod.val_natCast, ofBits_bits, hsub]

/-- Canonical `pbsSampledTranscript` matches `pbsTranscriptWords` of simulated conversations. -/
theorem eval_pbsSampledTranscript (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) :
    ProbComp.eval (pbsSampledTranscript F n d
        (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) m) =
      (simulateConversation (pbsSampledSimulate F n d hm) y).map (pbsTranscriptWords F d) := by
  have heps : ProbComp.eval (BitString.sampleList m) =
      (PMF.uniformOfFintype (BitString m)).map List.ofFn :=
    BitString.eval_sampleList m
  have hlhs : ProbComp.eval (pbsSampledTranscript F n d
        (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) m) =
      (ProbComp.eval (F.pbsSampleSignerCoins n d)).bind fun scW =>
        (PMF.uniformOfFintype (BitString m)).map fun c =>
          let delta := ((ofBits (List.ofFn c) + (F.order d - ofBits scW.s % F.order d)) %
            F.order d).bits
          let sigW : PbsSignatureWord := ⟨scW.u, scW.s, scW.d, delta⟩
          (⟨F.pbsReconCommitWord d (F.encode d y.1) (F.encode d y.2) sigW, F.encode d y.2,
            List.ofFn c, encPbsSignatureWord sigW⟩ : PbsForkTranscript) := by
    simp only [pbsSampledTranscript, encPbsKeyPairWord, Decoder.decode_enc, ProbComp.eval_bind,
      ProbComp.eval_pure, heps, PMF.bind_map, Function.comp_def]
    congr 1 with scW
  have hrhs : (simulateConversation (pbsSampledSimulate F n d hm) y).map
        (pbsTranscriptWords F d) =
      (ProbComp.eval (F.pbsSampleSignerCoins n d)).bind fun scW =>
        (PMF.uniformOfFintype (BitString m)).map fun c =>
          let sc := F.decodePbsSignerCoins d scW
          let delta := F.challengeEmbedding d hm c - sc.s
          let sig : Protocols.PartiallyBlindSig.Signature (F.order d) :=
            ⟨sc.u, sc.s, sc.d, delta⟩
          (⟨F.toPbsCommitPairWord d (reconCommit (F.generator d) y.1 y.2 sig), F.encode d y.2,
            List.ofFn c,
            encPbsSignatureWord (F.toPbsSignatureWord d sig)⟩ : PbsForkTranscript) := by
    unfold simulateConversation pbsSampledSimulate
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_map,
      PMF.pure_map, Function.comp_def]
    exact PMF.bind_comm _ _ _
  rw [hlhs, hrhs]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun scW hscW => ?_
  congr 1 with c
  have hsig := toPbsSignatureWord_mem_pbsSampleSignerCoins F n d hm c hscW
  dsimp only
  rw [F.pbsReconCommitWord_encode d y.1 y.2, ← hsig, F.decodePbsSignature_toWord]

/-! ### Native step and run -/

/-- One step of the native forking pass. Signing calls program
`encPbsHashInput (tr.cm, tr.tag, msg)` with `tr.challenge`, log `msg`, and return `tr.signature`.
Hash calls delegate to `schnorrForkStep`. Every call increments `used`. -/
@[expose] def pbsForkStep (banks : PbsForkBanks) (request : Bool × List Bool)
    (state : SchnorrForkState) : List Bool × SchnorrForkState :=
  if request.1 then
    schnorrForkStep ⟨[], banks.answers⟩ (true, request.2) state
  else
    let tr := banks.transcripts.getD state.used default
    (tr.signature,
      ⟨⟨encPbsHashInput (tr.cm, tr.tag, request.2), tr.challenge, 0⟩ :: state.table,
        request.2 :: state.log, state.count, state.used + 1⟩)

/-- Computability of `pbsForkStep` in polynomial time. -/
theorem computableInPolyTime_pbsForkStep :
    ComputableInPolyTime
      (fun (banks, request, state) => pbsForkStep banks request state)
      (encProd encPbsForkBanks (encProd (encProd encBool encBits) encSchnorrForkState))
      (encProd encBits encSchnorrForkState) := by
  have := computableInPolyTime_schnorrForkStep
  realize_ppt [pbsForkStep]

/-- Run the guarded saved-coin replay against `pbsForkStep` from the empty state. -/
@[expose] noncomputable def pbsForkRun {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (input : PbsForkPassInput) : ProbComp ((List Bool × List Bool) × SchnorrForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (fun request state => pure (pbsForkStep input.banks request state)))
    (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c e keyC keyD
      (input.secParam, input.publicKey, input.tape))).run ⟨[], [], 0, 0⟩

/-- Table-challenge length invariant maintained by `pbsForkStep`. -/
@[expose] def PbsForkInvariant (banks : PbsForkBanks) (state : SchnorrForkState) : Prop :=
  ∀ entry ∈ state.table, entry.challenge.length ≤ (encPbsForkBanks banks).length

private theorem forkInvariant_pbsForkStep_sign (banks : PbsForkBanks) (word : List Bool)
    (state : SchnorrForkState) (h : PbsForkInvariant banks state) :
    PbsForkInvariant banks (pbsForkStep banks (false, word) state).2 ∧
      (pbsForkStep banks (false, word) state).1.length ≤
        2 * (encPbsForkBanks banks).length + 1 ∧
      (encSchnorrForkState (pbsForkStep banks (false, word) state).2).length ≤
        (encSchnorrForkState state).length +
          60 * ((encPbsForkBanks banks).length + word.length + 1) := by
  obtain ⟨transcripts, answers⟩ := banks
  obtain ⟨table, log, count, used⟩ := state
  have hbanks : (encList encPbsForkTranscript transcripts).length ≤
      (encPbsForkBanks ⟨transcripts, answers⟩).length := by
    enc_len [encPbsForkBanks_apply]
  simp only [pbsForkStep, Bool.false_eq_true, ite_false, List.getD_eq_getElem?_getD]
  cases hget : transcripts[used]? with
  | none =>
    simp only [Option.getD_none,
      show (default : PbsForkTranscript) = ⟨⟨[], []⟩, [], [], []⟩ from rfl]
    refine ⟨fun entry hentry => ?_, by simp, ?_⟩
    · rcases List.mem_cons.mp hentry with rfl | hentry
      · simp
      · exact h entry hentry
    · enc_len [encSchnorrForkState_apply, encSchnorrForkEntry_apply, encPbsCommitPairWord_apply]
  | some tr =>
    have hmem := length_le_encList_of_mem encPbsForkTranscript (List.mem_of_getElem? hget)
    simp only [Option.getD_some]
    obtain ⟨cm, tag, ch, sig⟩ := tr
    refine ⟨fun entry hentry => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hentry with rfl | hentry
      · enc_len [encPbsForkTranscript_apply] at hmem ⊢
      · exact h entry hentry
    · enc_len [encPbsForkTranscript_apply] at hmem ⊢
    · enc_len [encSchnorrForkState_apply, encSchnorrForkEntry_apply, encPbsForkTranscript_apply,
        encPbsCommitPairWord_apply] at hmem ⊢

/-- Step invariant and encoded state growth bound for `pbsForkStep`. -/
theorem forkInvariant_pbsForkStep (banks : PbsForkBanks) (request : Bool × List Bool)
    (state : SchnorrForkState) (h : PbsForkInvariant banks state) :
    PbsForkInvariant banks (pbsForkStep banks request state).2 ∧
      (pbsForkStep banks request state).1.length ≤
        2 * (encPbsForkBanks banks).length + 1 ∧
      (encSchnorrForkState (pbsForkStep banks request state).2).length ≤
        (encSchnorrForkState state).length +
          60 * ((encPbsForkBanks banks).length + request.2.length + 1) := by
  obtain ⟨hash, word⟩ := request
  cases hash with
  | false => exact forkInvariant_pbsForkStep_sign banks word state h
  | true =>
    obtain ⟨transcripts, answers⟩ := banks
    obtain ⟨table, log, count, used⟩ := state
    have hbanks : (encList encBits answers).length ≤
        (encPbsForkBanks ⟨transcripts, answers⟩).length := by
      enc_len [encPbsForkBanks_apply]
    simp only [pbsForkStep, schnorrForkStep, ite_true]
    cases hfind : table.find? (fun entry => entry.point == word) with
    | some entry =>
      have hch := h _ (List.mem_of_find?_eq_some hfind)
      refine ⟨h, ?_, ?_⟩
      · dsimp only at hch ⊢; omega
      · enc_len [encSchnorrForkState_apply]
    | none =>
      cases hget : answers[count]? with
      | none => exact ⟨h, by simp, by enc_len [encSchnorrForkState_apply]⟩
      | some ch =>
        have hch := length_le_encList_of_mem encBits (List.mem_of_getElem? hget)
        simp only [encBits_apply] at hch
        have hcount : count < answers.length := (List.getElem?_eq_some_iff.mp hget).1
        have hlen := length_le_length_encList encBits answers
        refine ⟨?_, ?_, ?_⟩
        · intro entry hentry
          rcases List.mem_cons.mp hentry with rfl | hentry
          · dsimp only; omega
          · exact h entry hentry
        · dsimp only; omega
        · enc_len [encSchnorrForkState_apply, encSchnorrForkEntry_apply] at hch ⊢

private theorem isPPTOn_pbsForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn encPbsForkPassInput (encProd (encProd encBits encBits) encSchnorrForkState)
      (pbsForkRun machine c e keyC keyD) := by
  have _ := computableInPolyTime_pbsForkStep
  refine (isOraclePPTOn_savedWordReplay machine c e keyC keyD).run_interpret_preprocess
    (input := encPbsForkPassInput) (operationEncoding := encBool)
    (stateEncoding := encSchnorrForkState)
    (handler := fun caller request state => pure (pbsForkStep caller.banks request state))
    (prepare := fun caller : PbsForkPassInput =>
      (caller.secParam, caller.publicKey, caller.tape))
    (initial := fun _ => (⟨[], [], 0, 0⟩ : SchnorrForkState))
    (resources := fun caller word =>
      60 * ((encPbsForkPassInput caller).length + word.length + 1))
    (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (fun caller state => PbsForkInvariant caller.banks state)
    (fun _ _ => by simp) (by fun_prop) ?_
  intro caller request state hstate result hresult
  supp_cases hresult
  obtain ⟨hinv, hreply, hgrowth⟩ :=
    forkInvariant_pbsForkStep caller.banks request state hstate
  have hbanks : (encPbsForkBanks caller.banks).length ≤
      (encPbsForkPassInput caller).length := by
    enc_len [encPbsForkPassInput_apply]
  exact ⟨hinv, by omega, by omega⟩

/-! ### Final check and native pass -/

/-- Final check of one Abe–Okamoto native forking pass: decode the output pair, reconstruct the
commitment and hash point, look up or draw the challenge, verify the signature on a fresh message,
and return the fork index code (`0` on failure), challenge, and signature word. -/
@[expose] def pbsForkFinish (F : PrimeOrderGroupFamily) (d : F.Desc) (pkz : List Bool)
    (answers : List (List Bool)) (out : (List Bool × List Bool) × SchnorrForkState) :
    ℕ × List Bool × PbsSignatureWord :=
  let ((msg, rawSig), state) := out
  let (pk, z) := (Decoder.bits.pair Decoder.bits).decode pkz
  let sigW := decoderPbsSignatureWord.decode rawSig
  let cmW := F.pbsReconCommitWord d pk z sigW
  let point := encPbsHashInput (cmW, z, msg)
  let (challenge, tag, queries) :=
    (state.table.find? (fun entry => entry.point == point)).elim
      (answers.getD state.count [], state.count + 1, state.count + 1)
      fun entry => (entry.challenge, entry.tag, state.count)
  let won := F.pbsVerifyWord d sigW challenge && !state.log.contains msg
  (if won && 0 < tag && tag ≤ answers.length && tag ≤ queries then tag else 0,
    challenge, sigW)

/-- One native pass of the Abe–Okamoto forking reduction. -/
@[expose] noncomputable def pbsForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (d : F.Desc) (input : PbsForkPassInput) : ProbComp (ℕ × List Bool × PbsSignatureWord) :=
  pbsForkFinish F d input.publicKey input.banks.answers <$>
    pbsForkRun machine c e keyC keyD input

/-- `pbsForkPass` is uniform strict PPT. -/
theorem isPPTOn_pbsForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd F.encDesc encPbsForkPassInput)
      (encProd encUnary (encProd encBits encPbsSignatureWord))
      (fun (d, input) => pbsForkPass F machine c e keyC keyD d input) := by
  have := isPPTOn_pbsForkRun machine c e keyC keyD
  realize_ppt [pbsForkPass, pbsForkFinish]

/-! ### Agreement with the typed forking program -/

section Agreement

open OracleComp

/-- Every call to `pbsForkStep` advances the step counter `used` by `1`. -/
theorem pbsForkStep_used (banks : PbsForkBanks) (req : Bool × List Bool)
    (st : SchnorrForkState) :
    (pbsForkStep banks req st).2.used = st.used + 1 := by
  obtain ⟨hash, word⟩ := req
  cases hash with
  | false => rfl
  | true =>
    simp only [pbsForkStep, schnorrForkStep, ite_true]
    cases st.table.find? (fun entry => entry.point == word) <;>
      cases banks.answers[st.count]? <;> rfl

/-- Typed forking state for `pbsWordSigma` and `pbsHashPointEmbedding`. -/
abbrev PbsTypedState (F : PrimeOrderGroupFamily) (m : ℕ) (d : F.Desc) :=
  ForkingReduction.State (List Bool) (BitString m) (List Bool)
    ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord)

private def positionTag : Option ℕ → ℕ
  | none => 0
  | some i => i + 1

private def nativeEntry {m : ℕ} : List Bool × BitString m × Option ℕ → SchnorrForkEntry
  | (x, c, position) => ⟨x, List.ofFn c, positionTag position⟩

private def nativeState {m : ℕ} {F : PrimeOrderGroupFamily} {d : F.Desc}
    (st : PbsTypedState F m d) (used : ℕ) : SchnorrForkState :=
  ⟨st.table.map nativeEntry, st.log, st.count, used⟩

/-- Adapter executing raw `RawWordSpec` channel calls against `ForkingReduction.handler`. -/
@[expose] noncomputable def pbsTypedRawStep {m : ℕ} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (request : Bool × List Bool) :
    StateT (PbsTypedState F m d) (OracleComp (fun _ : List Bool => BitString m)) (List Bool) :=
  interpret (ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d)))
    (interpret (sumHandler
      (fun msg => (fun s : (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord =>
          encPbsSignatureWord s.2) <$>
        OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (BitString m))
          (Sum.inl msg))
      (fun word => OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (BitString m))
          (Sum.inr word)))
      (wordQuery (encBitString m) request.1 request.2))

private theorem pbsTypedRawStep_false {m : ℕ} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (word : List Bool) :
    pbsTypedRawStep (m := m) F d (false, word) =
      (fun s : (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord =>
          encPbsSignatureWord s.2) <$>
        ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d))
          (Sum.inl word) := by
  simp only [pbsTypedRawStep, wordQuery, interp_norm]

private theorem pbsTypedRawStep_true {m : ℕ} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (word : List Bool) :
    pbsTypedRawStep (m := m) F d (true, word) =
      List.ofFn <$>
        ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d))
          (Sum.inr word) := by
  simp only [pbsTypedRawStep, wordQuery, interp_norm]
  rfl

private theorem find?_nativeTable {m : ℕ} (table : List (List Bool × BitString m × Option ℕ))
    (word : List Bool) :
    (table.map nativeEntry).find? (fun entry => entry.point == word) =
      (@List.lookup _ _ instBEqOfDecidableEq word table).map
        fun (c, position) => nativeEntry (word, c, position) := by
  induction table with
  | nil => rfl
  | cons entry table ih =>
    obtain ⟨x, c, position⟩ := entry
    by_cases hx : x = word
    · subst hx; simp [nativeEntry]
    · have hx' : @BEq.beq _ instBEqOfDecidableEq word x = false := by simpa using Ne.symm hx
      simp [nativeEntry, List.lookup_cons, hx, hx', ih]

private theorem pbsForkStep_nativeState {m : ℕ} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (answers : List (BitString m)) (default : BitString m) (st : PbsTypedState F m d) (used : ℕ)
    (hsamples : st.samples = trs.drop used) (hused : used < trs.length)
    (hcount : st.count < answers.length) (request : Bool × List Bool) :
    let run := runWithAnswers default ((pbsTypedRawStep F d request).run st)
      (answers.drop st.count)
    pbsForkStep ⟨trs.map (pbsTranscriptWords F d), answers.map List.ofFn⟩ request
        (nativeState st used) =
      (run.1.1, nativeState run.1.2 (used + 1)) ∧
      run.1.2.samples = trs.drop (used + 1) ∧
      run.1.2.count = st.count + run.2.length ∧ run.2.length ≤ 1 := by
  obtain ⟨tr, htr⟩ : ∃ tr, trs[used]? = some tr := ⟨trs[used], List.getElem?_eq_getElem hused⟩
  have hhead : st.samples.headD (FiatShamir.signer (F.pbsHashPointEmbedding d)).fallback = tr := by
    rw [hsamples, List.headD_eq_head?_getD, List.head?_drop, htr, Option.getD_some]
  have htail : st.samples.tail = trs.drop (used + 1) := by rw [hsamples, List.tail_drop]
  obtain ⟨answer, hanswer⟩ : ∃ answer, answers[st.count]? = some answer :=
    ⟨answers[st.count], List.getElem?_eq_getElem hcount⟩
  have hnext : (answers.drop st.count).headD default = answer := by
    rw [List.headD_eq_head?_getD, List.head?_drop, hanswer, Option.getD_some]
  obtain ⟨op, word⟩ := request
  obtain ⟨t, c, sigW⟩ := tr
  cases op with
  | false =>
    have hget : (trs.map (pbsTranscriptWords F d)).getD used Inhabited.default =
        pbsTranscriptWords F d (t, c, sigW) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, htr]; rfl
    simp only [pbsTypedRawStep_false, StateT.run_map, OracleComp.runWithAnswers_map]
    simp only [ForkingReduction.handler, StateT.run, runWithAnswers_pure, hhead]
    simp only [FiatShamir.signer, ForkingReduction.State.record]
    refine ⟨?_, htail, by simp, by simp⟩
    simp only [pbsForkStep, Bool.false_eq_true, ite_false, nativeState, hget,
      List.map_cons, nativeEntry, positionTag, pbsTranscriptWords, pbsHashPointEmbedding]
    rfl
  | true =>
    simp only [pbsTypedRawStep_true, StateT.run_map, OracleComp.runWithAnswers_map]
    have hfind := find?_nativeTable st.table word
    cases hlookup : @List.lookup _ _ instBEqOfDecidableEq word st.table with
    | some entry =>
      obtain ⟨c', position⟩ := entry
      have hrun : (ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d))
          (Sum.inr word)).run st = pure (c', { st with samples := st.samples.tail }) := by
        simp only [ForkingReduction.handler, StateT.run, hlookup]
      rw [hrun, runWithAnswers_pure]
      refine ⟨?_, htail, by simp, by simp⟩
      rw [hlookup] at hfind
      simp only [pbsForkStep, schnorrForkStep, ite_true, nativeState, hfind,
        Option.map_some, nativeEntry]
    | none =>
      have hrun : (ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d))
          (Sum.inr word)).run st =
          (fun c => (c, ⟨(word, c, some st.count) :: st.table, st.log, st.count + 1,
            st.samples.tail⟩)) <$> OracleComp.query word := by
        simp only [ForkingReduction.handler, StateT.run, hlookup]
      rw [hrun, runWithAnswers_map_query, hnext]
      refine ⟨?_, htail, by simp, by simp⟩
      rw [hlookup] at hfind
      have hget : (answers.map List.ofFn)[st.count]? = some (List.ofFn answer) := by
        rw [List.getElem?_map, hanswer]; rfl
      simp only [pbsForkStep, schnorrForkStep, ite_true, nativeState, hfind, Option.map_none, hget,
        List.map_cons, nativeEntry, positionTag]

/-- Stateful native handler wrapping `pbsForkStep` for `OracleComp.interpret`. -/
noncomputable abbrev pbsForkHandler (banks : PbsForkBanks) (request : Bool × List Bool) :
    StateT SchnorrForkState ProbComp (List Bool) :=
  fun state => pure (pbsForkStep banks request state)

private theorem run_nativeHandler {m : ℕ} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (answers : List (BitString m)) (default : BitString m) {α : Type}
    {program : OracleComp RawWordSpec α} {k : ℕ} (hk : IsQueryBounded program k)
    (st : PbsTypedState F m d) (used : ℕ) (hsamples : st.samples = trs.drop used)
    (hused : used + k ≤ trs.length) (hcount : st.count + k ≤ answers.length) :
    let run := runWithAnswers default ((interpret (pbsTypedRawStep F d) program).run st)
      (answers.drop st.count)
    ∃ used', ProbComp.eval ((interpret (pbsForkHandler ⟨trs.map (pbsTranscriptWords F d),
        answers.map List.ofFn⟩) program).run (nativeState st used)) =
        PMF.pure (run.1.1, nativeState run.1.2 used') ∧
      run.1.2.samples = trs.drop used' ∧ run.1.2.count = st.count + run.2.length ∧
      run.2.length ≤ k := by
  induction hk generalizing st used with
  | pure a n =>
    refine ⟨used, ?_, hsamples, by simp, by simp⟩
    simp [ProbComp.eval_pure]
  | liftBind q cont n hcont ih =>
    obtain ⟨hstep, hsamples₁, hcount₁, hlen₁⟩ := pbsForkStep_nativeState F d trs answers default
      st used hsamples (by omega) (by omega) q
    generalize hrun₁ : runWithAnswers default ((pbsTypedRawStep F d q).run st)
      (answers.drop st.count) = run₁ at hstep hsamples₁ hcount₁ hlen₁
    obtain ⟨⟨reply, st₁⟩, queries₁⟩ := run₁
    dsimp only at hstep hsamples₁ hcount₁ hlen₁
    obtain ⟨used', heval, hsamples', hcount', hlen'⟩ := ih reply st₁ (used + 1) hsamples₁
      (by omega) (by omega)
    refine ⟨used', ?_, ?_, ?_, ?_⟩
    · have hq : (pbsForkHandler ⟨trs.map (pbsTranscriptWords F d), answers.map List.ofFn⟩ q).run
          (nativeState st used) = pure (reply, nativeState st₁ (used + 1)) := by
        rw [← hstep]; rfl
      simp only [interp_norm, pmf_norm, hq]
      rw [heval]
      simp only [runWithAnswers_bind, hrun₁, List.drop_drop, hcount₁]
    · simpa only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, hcount₁,
        Nat.add_comm] using hsamples'
    · simp only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, List.length_append]
      rw [Nat.add_comm queries₁.length, ← hcount₁, hcount']; omega
    · simp only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, List.length_append]
      rw [Nat.add_comm queries₁.length, ← hcount₁]; omega

private abbrev rawReplay {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (input : ℕ × List Bool × List Bool) : OracleComp RawWordSpec (List Bool × List Bool) :=
  savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    c e keyC keyD input

private theorem run_interpret_handler_forge {m k : ℕ} {Control : Type}
    (F : PrimeOrderGroupFamily)
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ) (d : F.Desc)
    (y : F.Carrier d × F.Carrier d) (coins : List Bool) (st : PbsTypedState F m d) :
    (interpret (ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d)))
      ((F.pbsDecodedForger d (savedCoinForger machine (encBitString m)
        c e keyC keyD n)).forge y coins)).run st =
      Prod.map (Prod.map id (fun rawSig =>
        let sigW := decoderPbsSignatureWord.decode rawSig
        ((y.2, reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW)), sigW))) id <$>
        (interpret (pbsTypedRawStep F d)
          (rawReplay machine c e keyC keyD (n, encPbsKeyPairWord (F.encode d y.1, F.encode d y.2),
            coins))).run st := by
  simp only [pbsDecodedForger, savedCoinForger, rawReplay]
  rw [savedWordReplay_eq_interpret, interpret_interpret, interpret_map, interpret_interpret,
    StateT.run_map]
  rfl

private theorem pbsForkFinish_nativeState {m : ℕ} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) (answers : List (BitString m))
    (default : BitString m) (msg rawSig : List Bool) (st : PbsTypedState F m d) (used : ℕ)
    (queries : List (List Bool)) (hcount : st.count = queries.length)
    (hlt : st.count < answers.length) :
    let sigW := decoderPbsSignatureWord.decode rawSig
    let t := (y.2, reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW))
    let fin := OracleComp.runWithAnswers default
      (ForkingReduction.finish (FiatShamir.check (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
        y) ((msg, t, sigW), st)) (answers.drop queries.length)
    pbsForkFinish F d (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2))
        (answers.map List.ofFn) ((msg, rawSig), nativeState st used) =
      (forkIndexCode (OracleComp.validIndex answers.length (queries ++ fin.2).length fin.1.1),
        List.ofFn fin.1.2.challenge, fin.1.2.response) := by
  have hcontains (log : List (List Bool)) :
      @List.contains _ instBEqOfDecidableEq log msg = log.contains msg :=
    Bool.eq_iff_iff.mpr (by simp)
  have hpkz : (Decoder.bits.pair Decoder.bits).decode
      (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) = (F.encode d y.1, F.encode d y.2) :=
    Decoder.decode_enc (Decoder.bits.pair Decoder.bits) (F.encode d y.1, F.encode d y.2)
  dsimp only
  simp only [pbsForkFinish, hpkz, nativeState, F.pbsReconCommitWord_encode]
  generalize decoderPbsSignatureWord.decode rawSig = sigW
  rw [show encPbsHashInput (F.toPbsCommitPairWord d (reconCommit (F.generator d) y.1 y.2
      (F.decodePbsSignature d sigW)), F.encode d y.2, msg) =
      F.pbsHashPointEmbedding d (msg, (y.2, reconCommit (F.generator d) y.1 y.2
        (F.decodePbsSignature d sigW))) from rfl]
  generalize ht : (y.2, reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW)) = t
  have hver (ch : BitString m) : (F.pbsWordSigma d hm).verify y t ch sigW =
      F.pbsVerifyWord d sigW (List.ofFn ch) := by
    have hce : F.challengeEmbedding d hm ch = (ofBits (List.ofFn ch) : ZMod (F.order d)) := rfl
    rw [Bool.eq_iff_iff, F.pbsVerifyWord_eq_true_iff]
    simp only [pbsWordSigma, ← ht, decide_eq_true_eq, true_and, hce]
  have hfind := find?_nativeTable st.table (F.pbsHashPointEmbedding d (msg, t))
  cases hlookup : @List.lookup _ _ instBEqOfDecidableEq
      (F.pbsHashPointEmbedding d (msg, t)) st.table with
  | some entry =>
    obtain ⟨ch, position⟩ := entry
    rw [hlookup] at hfind
    have hrun : ForkingReduction.finish (FiatShamir.check (F.pbsHashPointEmbedding d)
        (F.pbsWordSigma d hm) y) ((msg, t, sigW), st) =
        pure (ForkingReduction.verdict (FiatShamir.check (F.pbsHashPointEmbedding d)
          (F.pbsWordSigma d hm) y) ((msg, t, sigW), st) ch position) := by
      simp only [ForkingReduction.finish, FiatShamir.check, hlookup]
    simp only [hfind, Option.map_some, Option.elim_some, nativeEntry, hrun,
      OracleComp.runWithAnswers_pure, List.append_nil]
    simp only [ForkingReduction.verdict, FiatShamir.check, hver, hcontains]
    cases position with
    | none => simp [positionTag, forkIndexCode, OracleComp.validIndex]
    | some j =>
      simp only [positionTag, List.length_map, ← hcount, forkIndexCode_validIndex]
      congr 4
  | none =>
    rw [hlookup] at hfind
    obtain ⟨answer, hanswer⟩ : ∃ answer, answers[st.count]? = some answer :=
      ⟨answers[st.count], List.getElem?_eq_getElem hlt⟩
    have hnext : (answers.drop queries.length).headD default = answer := by
      rw [← hcount, List.headD_eq_head?_getD, List.head?_drop, hanswer, Option.getD_some]
    have hget : (answers.map List.ofFn).getD st.count [] = List.ofFn answer := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hanswer]; rfl
    have hrun : ForkingReduction.finish (FiatShamir.check (F.pbsHashPointEmbedding d)
        (F.pbsWordSigma d hm) y) ((msg, t, sigW), st) =
        (fun c => ForkingReduction.verdict (FiatShamir.check (F.pbsHashPointEmbedding d)
          (F.pbsWordSigma d hm) y) ((msg, t, sigW), st) c (some st.count)) <$>
          OracleComp.query (F.pbsHashPointEmbedding d (msg, t)) := by
      simp only [ForkingReduction.finish, FiatShamir.check, hlookup]
    simp only [hfind, Option.map_none, Option.elim_none, hrun, OracleComp.runWithAnswers_map_query,
      hnext, hget]
    simp only [ForkingReduction.verdict, FiatShamir.check, hver, hcontains, List.length_map,
      List.length_append, List.length_singleton, ← hcount, forkIndexCode_validIndex]

end Agreement

/-- Generic native-to-typed forking pass agreement for any query-bounded raw program `rawProg`
whose typed-handler execution matches `A.forge y coins` modulo the signature word decoder. -/
theorem eval_pbsForkPass_of_raw (F : PrimeOrderGroupFamily) {m B : ℕ} (d : F.Desc)
    (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (y : F.Carrier d × F.Carrier d) (coins : A.Coins)
    (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (htrs : B ≤ trs.length)
    (answers : Fin (B + 1) → BitString m) (default : BitString m)
    (rawProg : OracleComp RawWordSpec (List Bool × List Bool))
    (hR : OracleComp.IsQueryBounded rawProg B)
    (hforge : ∀ st : PbsTypedState F m d,
      (OracleComp.interpret
          (ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d)))
          (A.forge y coins)).run st =
        Prod.map (Prod.map id (fun rawSig =>
          let sigW := decoderPbsSignatureWord.decode rawSig
          ((y.2, reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW)), sigW))) id <$>
          (OracleComp.interpret (pbsTypedRawStep F d) rawProg).run st) :
    ProbComp.eval (pbsForkFinish F d (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2))
        ((List.ofFn answers).map List.ofFn) <$>
        (OracleComp.interpret (pbsForkHandler
            ⟨trs.map (pbsTranscriptWords F d), (List.ofFn answers).map List.ofFn⟩)
          rawProg).run ⟨[], [], 0, 0⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default (B + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A)
        (y, coins, trs) answers)) := by
  let pkz := encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)
  let st₀ : PbsTypedState F m d := ⟨[], [], 0, trs⟩
  obtain ⟨used, heval, -, hcount, hlen⟩ := run_nativeHandler F d trs (List.ofFn answers) default hR
    st₀ 0 (by simp [st₀]) (by simpa using htrs) (by simp [st₀])
  generalize hrun : OracleComp.runWithAnswers default
    ((OracleComp.interpret (pbsTypedRawStep F d) rawProg).run st₀)
    ((List.ofFn answers).drop st₀.count) = run at heval hcount hlen
  obtain ⟨⟨⟨msg, rawSig⟩, st⟩, queries⟩ := run
  dsimp only at heval hcount hlen
  have hnative : ProbComp.eval (pbsForkFinish F d pkz ((List.ofFn answers).map List.ofFn) <$>
      (OracleComp.interpret (pbsForkHandler
          ⟨trs.map (pbsTranscriptWords F d), (List.ofFn answers).map List.ofFn⟩)
        rawProg).run ⟨[], [], 0, 0⟩) =
      PMF.pure (pbsForkFinish F d pkz ((List.ofFn answers).map List.ofFn)
        ((msg, rawSig), nativeState st used)) := by
    rw [ProbComp.eval_map, show (⟨[], [], 0, 0⟩ : SchnorrForkState) = nativeState st₀ 0 from rfl,
      heval, PMF.pure_map]
  rw [hnative]
  simp only [OracleComp.forkingAlgorithm, FiatShamir.forkingProgram, ForkingReduction.program,
    OracleComp.runWithAnswers_bind, hforge, OracleComp.runWithAnswers_map]
  simp only [st₀, List.drop_zero] at hrun
  rw [hrun]
  simp only [st₀, Nat.zero_add] at hcount
  have hfinish := pbsForkFinish_nativeState F d hm y (List.ofFn answers) default msg rawSig st
    used queries hcount (by rw [List.length_ofFn]; omega)
  rw [List.length_ofFn] at hfinish
  rw [hfinish]
  simp only [Prod.map, id, OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput,
    forkRunWords]

/-- One native pass of `pbsForkPass` agrees exactly with `forkRunWords` of
`OracleComp.forkingAlgorithm` on `FiatShamir.forkingProgram` for `pbsWordSigma` and
`pbsDecodedForger`. -/
theorem eval_pbsForkPass (F : PrimeOrderGroupFamily) {m k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) (coins : List Bool)
    (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m) (default : BitString m) :
    ProbComp.eval (pbsForkPass F machine c e keyC keyD d
        ⟨n, encPbsKeyPairWord (F.encode d y.1, F.encode d y.2), coins,
          ⟨trs.map (pbsTranscriptWords F d), (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default
        (savedCoinBudget c e keyC keyD n + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
          (F.pbsDecodedForger d (savedCoinForger machine (encBitString m)
            c e keyC keyD n))) (y, coins, trs) answers)) := by
  let pkz := encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)
  have hR := isQueryBounded_savedWordReplay machine
    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    (fun _ _ => OracleComp.IsCostBounded.query _) c e keyC keyD n pkz coins
  simpa only [pbsForkPass, pbsForkRun, interpret_sumHandler_savedWordReplay] using
    eval_pbsForkPass_of_raw F d hm
      (F.pbsDecodedForger d (savedCoinForger machine (encBitString m) c e keyC keyD n))
      y coins trs htrs answers default (rawReplay machine c e keyC keyD (n, pkz, coins)) hR
      (run_interpret_handler_forge F machine c e keyC keyD n d y coins)

end Cslib.Crypto.PrimeOrderGroupFamily
