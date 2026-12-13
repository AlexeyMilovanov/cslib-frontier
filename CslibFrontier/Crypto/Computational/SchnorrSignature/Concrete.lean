/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete ROM forking reductions and bounds for Schnorr signatures

This module proves explicit-time concrete security reductions and finite-query ROM EUF-CMA bounds
for `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNativeROMScheme` against discrete logarithms.

Given a fixed native oracle machine `machine`, a private coin and step clock `clock`, a total
signing-plus-hash query budget `q`, and a public-key length bound `pkLen` covering all canonical
group-element encodings `F.encode d u`, we define the explicit concrete forking solver
`Cslib.Crypto.PrimeOrderGroupFamily.schnorrConcreteForkingAdversary` (which samples `clock` private
bits, `2 * q` simulated transcripts, and two banks of `q + 1` uniform challenges) and establish:

* `exists_computesInTimeOn_schnorrConcreteForkingAdversary`: parameter-independent constants
  `(C, D)` depending only on `(machine, F, width)` such that `schnorrConcreteForkingAdversary`
  halts within `C * (n + (F.encDesc d).length + pk.length + clock + q + pkLen + 1) ^ D` steps.
* `isPPTOn_schnorrConcreteForkingAdversary`: uniform `IsPPTOn` certificate for any fixed
  `(clock, q, pkLen)`.
* `succProbability_wordEufCmaGame_schnorrNativeROMScheme_le`: explicit concrete advantage bound
  `schnorrConcreteError q n (width n) (Game.succProbability (F.discreteLogGame ...))` for any word
  forger realized by `machine.runOracle clock` on keys up to `pkLen`.
* `exists_schnorrConcreteForkingReduction_of_computesOracleInTime`: unpacked reduction certificate
  from `ComputesOracleInTime`, fixing one machine and uniform constants `(C, D)` across all `n` and
  all clocks bounding the adversary's halting schedule up to `pkLen n`.

Note on resource model (tracked under `#5285`): `ComputesOracleInTime` and `ComputesInTimeOn`
charge halting step counts on an explicit `MultiTapePTM` without bounding finite-control size
`(k, |Control|)`. Accordingly, this module states explicit-time concrete reduction certificates and
advantage inequalities rather than quantifying over `Game.SuccWithin` resource predicates.
Asymptotic `ROMSignature.EUFCMA` under `F.DiscreteLog` is proved in
`CslibFrontier.Crypto.Computational.SchnorrSignature.Security`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrConcreteForkingAdversary`: concrete forking solver.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrConcreteError`: concrete `(q, n, m, ε_DL)` error term.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.exists_computesInTimeOn_schnorrConcreteForkingAdversary`
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_schnorrConcreteForkingAdversary`
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_wordEufCmaGame_schnorrNativeROMScheme_le`
* `PrimeOrderGroupFamily.exists_schnorrConcreteForkingReduction_of_computesOracleInTime`

## References

* [D. Pointcheval, J. Stern,
  *Security Arguments for Digital Signatures and Blind Signatures*][PointchevalStern2000]
* [M. Bellare, G. Neven,
  *Multi-Signatures in the Plain Public-Key Model and a General Forking Lemma*][BellareNeven2006]
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.Protocols.SigmaProtocol
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-- Input bundle for a single concrete Schnorr forking pass. -/
private structure SchnorrConcretePassInput where
  /-- Security parameter `n` (encoded in unary). -/
  security : ℕ
  /-- Private-coin and step clock bound (encoded in unary). -/
  clock : ℕ
  /-- Total signing-plus-hash query budget (encoded in unary). -/
  queryBound : ℕ
  /-- Maximum encoded public-key length (encoded in unary). -/
  pkLen : ℕ
  /-- Encoded public key bits. -/
  pk : List Bool
  /-- Pre-sampled private random tape bits. -/
  tape : List Bool
  /-- Pre-sampled challenge and transcript banks. -/
  banks : SchnorrForkBanks

/-- Binary encoding of `SchnorrConcretePassInput`, encoding
`(security, clock, queryBound, pkLen, pk, tape, banks)` in field order as right-nested `encProd`:
the four natural bounds in unary (`encUnary`), `pk` and `tape` via `encBits`, and `banks` via
`encSchnorrForkBanks`. -/
private enc_structure encSchnorrConcretePassInput : SchnorrConcretePassInput where
  security : encUnary,
  clock : encUnary,
  queryBound : encUnary,
  pkLen : encUnary,
  pk : encBits,
  tape : encBits,
  banks : encSchnorrForkBanks

section ConcreteForkPass

private def schnorrConcreteForkStep (q : ℕ) (banks : SchnorrForkBanks)
    (request : Bool × List Bool) (state : SchnorrForkState) : List Bool × SchnorrForkState :=
  if state.used < q then schnorrForkStep banks request state else ([], state)

private theorem computableInPolyTime_schnorrConcreteForkStep :
    ComputableInPolyTime
      (fun x : (ℕ × SchnorrForkBanks) × (Bool × List Bool) × SchnorrForkState =>
        schnorrConcreteForkStep x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encUnary encSchnorrForkBanks)
        (encProd (encProd encBool encBits) encSchnorrForkState))
      (encProd encBits encSchnorrForkState) := by
  have _ := computableInPolyTime_schnorrForkStep
  realize_ppt [schnorrConcreteForkStep]

private noncomputable def schnorrConcreteForkRun {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (input : SchnorrConcretePassInput) :
    ProbComp ((List Bool × List Bool) × SchnorrForkState) :=
  if input.pk.length ≤ input.pkLen then
    let run := (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        fun req st => pure (schnorrConcreteForkStep input.queryBound input.banks req st))
      (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
        (input.tape.take input.clock) (encProd encUnary encBits (input.security, input.pk)))).run
      { table := [], log := [], count := 0, used := 0 }
    (fun (raw, st) => ((Decoder.bits.pair Decoder.bits).decode raw, st)) <$> run
  else pure (([], []), { table := [], log := [], count := 0, used := 0 })

private noncomputable def schnorrConcreteForkPass (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (d : F.Desc)
    (input : SchnorrConcretePassInput) : ProbComp (ℕ × List Bool × List Bool) :=
  F.schnorrForkFinish d input.pk input.banks.answers <$>
    schnorrConcreteForkRun machine input

private theorem forkInvariant_schnorrConcreteForkStep (q : ℕ) (banks : SchnorrForkBanks)
    (request : Bool × List Bool) (state : SchnorrForkState) (h : ForkInvariant banks state) :
    ForkInvariant banks (schnorrConcreteForkStep q banks request state).2 ∧
      (schnorrConcreteForkStep q banks request state).1.length ≤
        2 * (encSchnorrForkBanks banks).length + 1 ∧
      (encSchnorrForkState (schnorrConcreteForkStep q banks request state).2).length ≤
        (encSchnorrForkState state).length +
          40 * ((encSchnorrForkBanks banks).length + request.2.length + 1) := by
  by_cases hlt : state.used < q
  · simp only [schnorrConcreteForkStep, hlt, ite_true]
    exact forkInvariant_schnorrForkStep banks request state h
  · simp only [schnorrConcreteForkStep, hlt, ite_false]
    exact ⟨h, by simp, by simp⟩

private theorem isPPTOn_schnorrConcreteForkRunRaw {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) :
    IsPPTOn encSchnorrConcretePassInput (encProd encBits encSchnorrForkState)
      (fun input : SchnorrConcretePassInput =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            fun req st => pure (schnorrConcreteForkStep input.queryBound input.banks req st))
          (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
            (input.tape.take input.clock)
            (encProd encUnary encBits (input.security, input.pk)))).run
          { table := [], log := [], count := 0, used := 0 }) := by
  have _ := computableInPolyTime_schnorrConcreteForkStep
  exact machine.isOraclePPTOn_runCoins.run_interpret_preprocess
    (input := encSchnorrConcretePassInput) (operationEncoding := encBool)
    (stateEncoding := encSchnorrForkState)
    (handler := fun caller request state =>
      pure (schnorrConcreteForkStep caller.queryBound caller.banks request state))
    (prepare := fun caller : SchnorrConcretePassInput =>
      (caller.tape.take caller.clock,
        encProd encUnary encBits (caller.security, caller.pk)))
    (initial := fun _ => (⟨[], [], 0, 0⟩ : SchnorrForkState))
    (resources := fun caller word =>
      40 * ((encSchnorrConcretePassInput caller).length + word.length + 1))
    (by realize_ppt) (by realize_ppt) (ComputableInPolyTime.const _)
    (fun caller state => ForkInvariant caller.banks state) (fun _ _ => by simp)
    (by fun_prop) fun caller request state hstate result hresult => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
      subst hresult
      obtain ⟨hinv, hreply, hgrowth⟩ := forkInvariant_schnorrConcreteForkStep caller.queryBound
        caller.banks request state hstate
      have hbanks := encSchnorrConcretePassInput_banks_length_le caller
      exact ⟨hinv, by omega, by omega⟩

private theorem isPPTOn_schnorrConcreteForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) :
    IsPPTOn encSchnorrConcretePassInput (encProd (encProd encBits encBits) encSchnorrForkState)
      (schnorrConcreteForkRun machine) := by
  have _ := isPPTOn_schnorrConcreteForkRunRaw machine
  realize_ppt [schnorrConcreteForkRun]

private theorem isPPTOn_schnorrConcreteForkPass (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool) :
    IsPPTOn (encProd F.encDesc encSchnorrConcretePassInput)
      (encProd encUnary (encProd encBits encBits))
      (fun (d, input) => F.schnorrConcreteForkPass machine d input) := by
  have _ := isPPTOn_schnorrConcreteForkRun machine
  have _ := F.computableInPolyTime_schnorrForkFinish
  realize_ppt [schnorrConcreteForkPass]

end ConcreteForkPass

section Agreement

open OracleComp

private theorem schnorrForkStep_used (banks : SchnorrForkBanks) (req : Bool × List Bool)
    (st : SchnorrForkState) :
    (schnorrForkStep banks req st).2.used = st.used + 1 := by
  obtain ⟨hash, word⟩ := req
  cases hash with
  | false => rfl
  | true =>
    simp only [schnorrForkStep, ite_true]
    cases st.table.find? (fun entry => entry.point == word) <;>
      cases banks.answers[st.count]? <;> rfl

private theorem run_interpret_schnorrConcreteForkStep_eq_capRawWord {α : Type}
    (q : ℕ) (banks : SchnorrForkBanks) (p : OracleComp RawWordSpec α) (st : SchnorrForkState) :
    (OracleComp.interpret (m := StateT SchnorrForkState ProbComp)
        (fun req s => pure (schnorrConcreteForkStep q banks req s)) p).run st =
      (OracleComp.interpret (m := StateT SchnorrForkState ProbComp)
        (schnorrForkHandler banks) (capRawWord (q - st.used) p)).run st := by
  induction p generalizing st with
  | pure a => rfl
  | liftBind req cont ih =>
    have hql : ∀ (r : Bool × List Bool) (k : List Bool → OracleComp RawWordSpec α),
        (PFunctor.FreeM.liftBind r k : OracleComp RawWordSpec α) = OracleComp.query r >>= k :=
      fun _ _ => rfl
    by_cases hlt : st.used < q
    · have hsub : q - st.used = (q - (st.used + 1)) + 1 := by omega
      have hhead : schnorrConcreteForkStep q banks req st = schnorrForkStep banks req st := by
        rw [schnorrConcreteForkStep, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      rw [hsub, capRawWord, hql, hql]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      change ((pure (schnorrConcreteForkStep q banks req st) : ProbComp _).bind fun p => _) =
        ((pure (schnorrForkStep banks req st) : ProbComp _).bind fun p => _)
      rw [hhead, ← schnorrForkStep_used banks req st]
      exact ih _ _
    · have hzero : q - st.used = 0 := by omega
      have hhead : schnorrConcreteForkStep q banks req st = ([], st) := by
        rw [schnorrConcreteForkStep, ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      rw [hzero, capRawWord, hql]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      change ((pure (schnorrConcreteForkStep q banks req st) : ProbComp _).bind fun p => _) = _
      rw [hhead, ← hzero]
      exact ih [] st

private theorem run_interpret_handler_concreteForge (F : PrimeOrderGroupFamily) {m k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (pkLen clock q n : ℕ)
    (d : F.Desc) (y : F.Carrier d) (coins : List Bool) (hpk : (F.encode d y).length ≤ pkLen)
    (st : SchnorrTypedState m) :
    (OracleComp.interpret (ForkingReduction.handler (FiatShamir.signer (Z := List Bool)
        (encProd encBits encBits)))
      ((F.schnorrDecodedForger d (concreteCoinForger machine (encBitString m)
        pkLen clock q n)).forge y coins)).run st =
      Prod.map (Prod.map id (Decoder.bits.pair Decoder.bits).decode) id <$>
        (OracleComp.interpret schnorrTypedRawStep ((Decoder.bits.pair Decoder.bits).decode <$>
          capRawWord q (machine.runCoins (fun op word =>
            OracleComp.query (spec := RawWordSpec) (op, word))
            coins (encProd encUnary encBits (n, F.encode d y))))).run st := by
  unfold schnorrTypedRawStep
  simp only [schnorrDecodedForger, concreteCoinForger, hpk, ↓reduceIte,
    OracleComp.interpret_map, OracleComp.interpret_interpret, StateT.run_map, Functor.map_map]
  rfl

private theorem eval_schnorrConcreteForkPass (F : PrimeOrderGroupFamily) {m k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (pkLen clock q n : ℕ) (d : F.Desc)
    (y : F.Carrier d) (tape : List Bool) (htape : tape.length = clock)
    (hpk : (F.encode d y).length ≤ pkLen)
    (trs : List (List Bool × BitString m × List Bool)) (htrs : q ≤ trs.length)
    (answers : Fin (q + 1) → BitString m) (default : BitString m) :
    ProbComp.eval (F.schnorrConcreteForkPass machine d
        ⟨n, clock, q, pkLen, F.encode d y, tape,
          ⟨trs.map transcriptWords, (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default (q + 1)
        (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d m)
          (F.schnorrDecodedForger d (concreteCoinForger machine (encBitString m)
            pkLen clock q n))) (y, tape, trs) answers)) := by
  let banks : SchnorrForkBanks := ⟨trs.map transcriptWords, (List.ofFn answers).map List.ofFn⟩
  let rawCoins := capRawWord q (machine.runCoins (fun op word =>
    OracleComp.query (spec := RawWordSpec) (op, word))
    tape (encProd encUnary encBits (n, F.encode d y)))
  let rawProg : OracleComp RawWordSpec (List Bool × List Bool) :=
    (Decoder.bits.pair Decoder.bits).decode <$> rawCoins
  have htake : tape.take clock = tape := List.take_of_length_le htape.le
  have hrun : ProbComp.eval (schnorrConcreteForkRun machine
      ⟨n, clock, q, pkLen, F.encode d y, tape, banks⟩) =
      ProbComp.eval ((OracleComp.interpret (schnorrForkHandler banks) rawProg).run
        ⟨[], [], 0, 0⟩) := by
    simp only [schnorrConcreteForkRun, hpk, ↓reduceIte, htake, ProbComp.eval_map,
      interpret_sumHandler_runCoins,
      run_interpret_schnorrConcreteForkStep_eq_capRawWord, Nat.sub_zero,
      rawProg, rawCoins, OracleComp.interpret_map, StateT.run_map]
  rw [schnorrConcreteForkPass, ProbComp.eval_map, hrun, ← ProbComp.eval_map]
  exact eval_schnorrForkPass_of_raw F d y
    (F.schnorrDecodedForger d (concreteCoinForger machine (encBitString m) pkLen clock q n))
    tape trs htrs answers default rawProg
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_capRawWord _ _))
    (F.run_interpret_handler_concreteForge machine pkLen clock q n d y tape hpk)

end Agreement

section ConcreteAdversary

private noncomputable def schnorrConcreteForkCore (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (input : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool)) : ProbComp (List Bool) := do
  let ((clock, queryBound, pkLen), (n, d, pk)) := input
  let tape ← BitString.sampleList clock
  let transcripts ← OracleComp.replicate (queryBound + queryBound)
    (F.schnorrSimulatedTranscript n d pk (width n))
  let answers ← OracleComp.replicate (queryBound + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (queryBound + 1) (BitString.sampleList (width n))
  let first ← F.schnorrConcreteForkPass machine d
    ⟨n, clock, queryBound, pkLen, pk, tape, ⟨transcripts, answers⟩⟩
  let second ← F.schnorrConcreteForkPass machine d
    ⟨n, clock, queryBound, pkLen, pk, tape,
      ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩⟩
  return F.schnorrForkOutput d answers answers' first second

/-- Concrete `(clock, queryBound, pkLen)`-bounded discrete-logarithm forking adversary. -/
noncomputable def schnorrConcreteForkingAdversary (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (clock queryBound pkLen : ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  F.schnorrConcreteForkCore machine width ((clock, queryBound, pkLen), (n, input))

private theorem isPPTOn_schnorrConcreteForkCore (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Bool) {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd (encProd encUnary (encProd encUnary encUnary)) F.encDiscreteLogInput)
      encBits (F.schnorrConcreteForkCore machine width) := by
  have _ : IsPPTOn F.encDiscreteLogInput (encProd encBits (encProd encBits encBits))
      (fun p : ℕ × F.Desc × List Bool =>
        F.schnorrSimulatedTranscript p.1 p.2.1 p.2.2 (width p.1)) :=
    F.isPPTOn_schnorrSimulatedTranscript (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt)
  have _ := F.isPPTOn_schnorrConcreteForkPass machine
  have _ := F.computableInPolyTime_schnorrForkOutput
  realize_ppt [schnorrConcreteForkCore]

/-- **Explicit parameter-independent runtime bound** for `schnorrConcreteForkingAdversary`:
there exist constants `(C, D)` depending only on `(machine, F, width)` such that for every
`(clock, queryBound, pkLen)`, `schnorrConcreteForkingAdversary` halts within
`C * (n + (F.encDesc d).length + pk.length + clock + queryBound + pkLen + 1) ^ D` steps. -/
theorem exists_computesInTimeOn_schnorrConcreteForkingAdversary (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ C D : ℕ, ∀ clock queryBound pkLen : ℕ,
      ComputesInTimeOn F.encDiscreteLogInput encBits
        (fun (n, d, pk) =>
          C * (n + (F.encDesc d).length + pk.length + clock + queryBound + pkLen + 1) ^ D)
        (fun (n, d, pk) =>
          F.schnorrConcreteForkingAdversary machine width clock queryBound pkLen n (d, pk)) := by
  obtain ⟨Tcore, hTcore, hcore⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
      (F.isPPTOn_schnorrConcreteForkCore machine hwidth)
  obtain ⟨c₀, d₀, hle₀⟩ := hTcore.exists_le
  let D := max 1 d₀
  let C := 60 * (c₀ * 10 ^ D + 1)
  refine ⟨C, D, fun clock queryBound pkLen => ?_⟩
  let encP := encProd encUnary (encProd encUnary encUnary)
  let params := (clock, queryBound, pkLen)
  have hprep := ComputesInTimeOn.prependConst encP
    (encProd encUnary (encProd F.encDesc encBits)) params
  have hcomp := hprep.bind hcore fun _ _ hb => by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
    subst hb
    exact le_rfl
  refine (hcomp.congr fun (n, d, pk) => by rfl).mono fun (n, d, pk) => ?_
  let L := n + (F.encDesc d).length + pk.length + clock + queryBound + pkLen + 1
  have hfull : (encProd encP (encProd encUnary (encProd F.encDesc encBits))
      (params, (n, d, pk))).length + 1 ≤ 10 * L := by
    enc_len [encP, params]
  have henc_p : (encP params).length = 2 * clock + 2 * queryBound + pkLen + 2 := by
    enc_len [encP, params]
  have henc_b : (encProd encUnary (encProd F.encDesc encBits) (n, d, pk)).length =
      2 * n + 2 * (F.encDesc d).length + pk.length + 2 := by
    enc_len
  have hcore_le : Tcore (params, (n, d, pk)) ≤ c₀ * 10 ^ D * L ^ D := by
    refine (hle₀ (params, (n, d, pk))).trans ?_
    calc c₀ * ((encProd encP (encProd encUnary (encProd F.encDesc encBits))
            (params, (n, d, pk))).length + 1) ^ d₀
        ≤ c₀ * ((encProd encP (encProd encUnary (encProd F.encDesc encBits))
            (params, (n, d, pk))).length + 1) ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right 1 d₀))
      _ ≤ c₀ * (10 * L) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfull D)
      _ = c₀ * 10 ^ D * L ^ D := by rw [mul_pow, mul_assoc]
  have hL : 1 ≤ L ^ D := Nat.one_le_pow _ _ (by omega)
  have hLpow : L ≤ L ^ D := Nat.le_self_pow (by omega) L
  have hprep_le : 2 * (2 * (encP params).length + 3) + 2 +
      (2 * (encProd encUnary (encProd F.encDesc encBits) (n, d, pk)).length + 4) ≤ 25 * L := by
    rw [henc_p, henc_b]; omega
  have hmul : c₀ * 10 ^ D * L ^ D ≤ (c₀ * 10 ^ D + 1) * L ^ D :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h1 : 50 * L ≤ 50 * (c₀ * 10 ^ D + 1) * L ^ D := by nlinarith
  have h2 : 4 ≤ 4 * (c₀ * 10 ^ D + 1) * L ^ D := by nlinarith
  calc 2 * (2 * (2 * (encP params).length + 3) + 2 +
        (2 * (encProd encUnary (encProd F.encDesc encBits) (n, d, pk)).length + 4)) +
        Tcore (params, (n, d, pk)) + 4
      ≤ 50 * L + c₀ * 10 ^ D * L ^ D + 4 := by omega
    _ ≤ 50 * (c₀ * 10 ^ D + 1) * L ^ D + (c₀ * 10 ^ D + 1) * L ^ D +
        4 * (c₀ * 10 ^ D + 1) * L ^ D := by linarith
    _ ≤ C * L ^ D := by simp only [C]; nlinarith

end ConcreteAdversary

section ConcreteSecurity

/-- **The concrete forking adversary is uniform strict PPT** for any fixed
`(clock, queryBound, pkLen)`. -/
@[program_certificate]
theorem isPPTOn_schnorrConcreteForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (clock queryBound pkLen : ℕ) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun input => F.schnorrConcreteForkingAdversary machine width clock queryBound pkLen
        input.1 input.2) := by
  have _ := F.isPPTOn_schnorrConcreteForkCore machine hwidth
  realize_ppt [schnorrConcreteForkingAdversary]

/-- Concrete ROM EUF-CMA security error bound for Schnorr signatures with query budget `q`,
scalar-sampling parameter `n`, challenge bit-width `m`, and discrete-logarithm bound `ε_DL`:
`√((q + 1) * ε_DL) + (3 * q + 1) / 2 ^ n + (2 * q ^ 2 + q + 1) / 2 ^ m`. -/
@[expose] noncomputable def schnorrConcreteError (q n m : ℕ) (ε_DL : ℝ≥0) : ℝ≥0 :=
  NNReal.sqrt ((q + 1 : ℝ≥0) * ε_DL) +
    ((3 * q + 1 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) +
    ((2 * q ^ 2 + q + 1 : ℕ) : ℝ≥0) / (2 ^ m : ℝ≥0)

private theorem coe_schnorrConcreteError (q n m : ℕ) (ε_DL : ℝ≥0) :
    (schnorrConcreteError q n m ε_DL : ℝ) =
      √(((q + 1 : ℕ) : ℝ) * (ε_DL : ℝ)) +
        ((3 * q + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) +
        ((2 * q ^ 2 + q + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) := by
  have hsq : (NNReal.sqrt ((q + 1 : ℝ≥0) * ε_DL) : ℝ) =
      √(((q + 1 : ℕ) : ℝ) * (ε_DL : ℝ)) := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (NNReal.coe_nonneg _), ← NNReal.coe_pow,
      NNReal.sq_sqrt]
    push_cast
    rfl
  simp only [schnorrConcreteError, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_ofNat, hsq]

private theorem map_eval_schnorrConcreteForkingAdversary (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (n clock q pkLen : ℕ) (d : F.Desc)
    (u : F.Carrier d) (hpk : (F.encode d u).length ≤ pkLen) :
    (ProbComp.eval (F.schnorrConcreteForkingAdversary machine width clock q pkLen n
        (d, F.encode d u))).map (fun guess => (ofBits guess : ZMod (F.order d))) =
      FiatShamir.reduction (encProd encBits encBits) (F.schnorrWordSigma d (width n))
        (schnorrSampledSimulate n d) (F.schnorrWordExtract d) 0
        (F.schnorrDecodedForger d (concreteCoinForger machine (encBitString (width n))
          pkLen clock q n))
        q q u := by
  simp only [schnorrConcreteForkingAdversary, schnorrConcreteForkCore, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, eval_replicate_schnorrSimulatedTranscript,
    ProbComp.eval_replicate_sampleList, PMF.bind_map, FiatShamir.reduction,
    Probability.Forking.fork, FiatShamir.coins]
  simp only [pmf_norm, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tape htape => ?_
  have hlen : tape.length = clock := BitString.length_of_mem_support_uniformList htape
  refine congrArg _ (funext fun transcripts =>
    congrArg _ (funext fun answers => congrArg _ (funext fun answers' => ?_)))
  rw [eval_schnorrTwoPassFork_of_pass d
    (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n))) (q + 1)
      (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d (width n))
        (F.schnorrDecodedForger d (concreteCoinForger machine (encBitString (width n))
          pkLen clock q n))))
    (u, tape, List.ofFn transcripts) answers answers'
    (fun bank : List (List Bool) => F.schnorrConcreteForkPass machine d
      ⟨n, clock, q, pkLen, F.encode d u, tape,
        ⟨(List.ofFn transcripts).map transcriptWords, bank⟩⟩)
    (fun ans => F.eval_schnorrConcreteForkPass machine pkLen clock q n d u tape hlen hpk
      (List.ofFn transcripts) (by simp) ans (Classical.arbitrary _))]
  cases Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n))) (q + 1)
        (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d (width n))
          (F.schnorrDecodedForger d (concreteCoinForger machine (encBitString (width n))
            pkLen clock q n))))
      (u, tape, List.ofFn transcripts) answers answers' <;>
    rfl

private theorem discreteLogGame_schnorrConcreteForkingAdversary (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (n clock q pkLen : ℕ) (d : F.Desc)
    (hpk : ∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen) :
    F.discreteLogGame (fun _ => PMF.pure d)
        (F.schnorrConcreteForkingAdversary machine width clock q pkLen) n =
      oneWayGame (schnorrKeyGen (F.generator d)) (fun α u => α • F.generator d = u)
        (FiatShamir.reduction (encProd encBits encBits) (F.schnorrWordSigma d (width n))
          (schnorrSampledSimulate n d) (F.schnorrWordExtract d) 0
          (F.schnorrDecodedForger d (concreteCoinForger machine (encBitString (width n))
            pkLen clock q n))
          q q) := by
  rw [oneWayGame_schnorrKeyGen_eq]
  simp only [discreteLogGame, pmf_norm]
  refine congrArg _ (funext fun α => ?_)
  rw [← F.map_eval_schnorrConcreteForkingAdversary machine width n clock q pkLen d
      (α • F.generator d) (hpk _),
    PMF.map_comp, ← PMF.bind_pure_comp]
  rfl

private theorem keyGen_length_le_of_encode_le (F : PrimeOrderGroupFamily) (n m pkLen : ℕ)
    (d : F.Desc) (hpk : ∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen) :
    ∀ keys ∈ (F.schnorrNativeROMScheme n d m).keyGen.support, keys.1.length ≤ pkLen := by
  intro keys hkeys
  change keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support at hkeys
  rw [F.eval_schnorrSigKeyGen] at hkeys
  obtain ⟨α, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hkeys
  exact hpk (α • F.generator d)

/-- **Concrete finite-query ROM EUF-CMA reduction for Schnorr signatures.** For any native word
forger `adv` realized on public keys of length at most `pkLen` by `machine.runOracle clock` and
making at most `q` queries, its success probability against `F.schnorrNativeROMScheme n d (width n)`
is bounded by `schnorrConcreteError q n (width n)` applied to the discrete-logarithm advantage of
`F.schnorrConcreteForkingAdversary machine width clock q pkLen` (certified uniform strict PPT by
`isPPTOn_schnorrConcreteForkingAdversary`). -/
theorem succProbability_wordEufCmaGame_schnorrNativeROMScheme_le (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (width : ℕ → ℕ) (n clock q pkLen : ℕ) (d : F.Desc) (hm : 2 ^ width n ≤ F.order d)
    (hpk : ∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen)
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hq : ∀ pk : List Bool, pk.length ≤ pkLen → (adv pk).IsQueryBounded q)
    (hadv : ∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv pk) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle clock (encProd encUnary encBits (n, pk))) s) :
    Game.succProbability (wordEufCmaGame (encBitString (width n))
        (F.schnorrNativeROMScheme n d (width n)) adv) ≤
      schnorrConcreteError q n (width n) (Game.succProbability
        (F.discreteLogGame (fun _ => PMF.pure d)
          (F.schnorrConcreteForkingAdversary machine width clock q pkLen) n)) := by
  let A := concreteCoinForger machine (encBitString (width n)) pkLen clock q n
  have heq := wordEufCmaGame_eq_concreteCoinForger (encBitString (width n))
    (F.schnorrNativeROMScheme n d (width n)) machine
    (keyGen_length_le_of_encode_le F n (width n) pkLen d hpk) hq hadv
  have hcall := callBounded_concreteCoinForger machine (encBitString (width n)) pkLen clock q n
  have hworld := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (Game.closeTo_iff_advantage_le.mp
      (F.closeTo_eufCmaGame_schnorrNativeROMScheme d n (width n) A hcall)))
  have hsampled := F.succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le n d hm
    (F.schnorrDecodedForger d A) (F.callBounded_schnorrDecodedForger d hcall)
  rw [← F.discreteLogGame_schnorrConcreteForkingAdversary machine width n clock q pkLen d hpk]
    at hsampled
  have hord : ((q * (q + q) : ℕ) : ℝ) / (F.order d : ℝ) ≤
      ((2 * q ^ 2 : ℕ) : ℝ) / (2 ^ width n : ℝ) := by
    have hq_le : ((q * (q + q) : ℕ) : ℝ) ≤ ((2 * q ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast (show q * (q + q) ≤ 2 * q ^ 2 by nlinarith)
    exact div_le_div₀ (by positivity) hq_le (by positivity) (by exact_mod_cast hm)
  push_cast at hord
  have hδ : ((((q + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ) =
      (q + 1 : ℕ) / (2 ^ n : ℝ) := by
    push_cast; ring
  rw [← NNReal.coe_le_coe, heq, coe_schnorrConcreteError]
  dsimp only [A] at hworld hsampled
  rw [hδ] at hworld
  push_cast at hworld hsampled ⊢
  have hdiv_n : ((q : ℝ) + (q : ℝ)) / (2 ^ n : ℝ) + ((q : ℝ) + 1) / (2 ^ n : ℝ) =
      (3 * (q : ℝ) + 1) / (2 ^ n : ℝ) := by
    ring
  have hdiv_m : (2 * (q : ℝ) ^ 2) / (2 ^ width n : ℝ) + ((q : ℝ) + 1) / (2 ^ width n : ℝ) =
      (2 * (q : ℝ) ^ 2 + (q : ℝ) + 1) / (2 ^ width n : ℝ) := by
    ring
  linarith

/-- **Concrete reduction certificate from `ComputesOracleInTime`.** Unpacking
`ComputesOracleInTime` once yields a single machine and uniform runtime constants `(C, D)` valid
for all security parameters `n` and all clocks `clock` bounding the adversary's schedule `t n` on
keys up to `pkLen n`, simultaneously certifying explicit `ComputesInTimeOn` runtime, `IsPPTOn`,
and the concrete ROM EUF-CMA inequality. -/
theorem exists_schnorrConcreteForkingReduction_of_computesOracleInTime
    (F : PrimeOrderGroupFamily) {description : ℕ → F.Desc} {width q pkLen : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {t : ℕ → ℕ → ℕ} {adv : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hcomp : ComputesOracleInTime (encProd encBits encBits) t adv)
    (hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n → (adv n pk).IsQueryBounded (q n)) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Bool) (C D : ℕ),
      ∀ n clock : ℕ, (∀ m ≤ pkLen n, t n m ≤ clock) →
        ComputesInTimeOn F.encDiscreteLogInput encBits
          (fun (n', d', pk') =>
            C * (n' + (F.encDesc d').length + pk'.length + clock + q n + pkLen n + 1) ^ D)
          (fun (n', d', pk') =>
            F.schnorrConcreteForkingAdversary machine width clock (q n) (pkLen n) n' (d', pk')) ∧
        IsPPTOn F.encDiscreteLogInput encBits
          (fun input =>
            F.schnorrConcreteForkingAdversary machine width clock (q n) (pkLen n) input.1 input.2) ∧
        Game.succProbability (wordEufCmaGame (encBitString (width n))
            (F.schnorrNativeROMScheme n (description n) (width n)) (adv n)) ≤
          schnorrConcreteError (q n) n (width n) (Game.succProbability
            (F.discreteLogGame (fun _ => PMF.pure (description n))
              (F.schnorrConcreteForkingAdversary machine width clock (q n) (pkLen n)) n)) := by
  obtain ⟨_, k, Control, hfin, machine, hmach⟩ := hcomp
  obtain ⟨C, D, htime⟩ := F.exists_computesInTimeOn_schnorrConcreteForkingAdversary machine hwidth
  refine ⟨k, Control, hfin, machine, C, D, fun n clock hclock => ?_⟩
  refine ⟨htime clock (q n) (pkLen n),
    F.isPPTOn_schnorrConcreteForkingAdversary machine hwidth clock (q n) (pkLen n),
    F.succProbability_wordEufCmaGame_schnorrNativeROMScheme_le machine width n clock (q n)
      (pkLen n) (description n) (hwq n) (hpk n) (adv n) (hq n)
      fun pk hpk_len State oracle s => ?_⟩
  obtain ⟨hlaw, hhalt⟩ := hmach (n, pk) State oracle s
  have hcfg := run_interpret_runOracleConfigFrom_eq_of_halted machine oracle
    (machine.initialConfig (encProd encUnary encBits (n, pk))) (hclock pk.length hpk_len) s hhalt
  rw [hlaw, MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, hcfg]

end ConcreteSecurity

end Cslib.Crypto.PrimeOrderGroupFamily
