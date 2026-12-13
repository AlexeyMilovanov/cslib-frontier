/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.ChouOrlandiOT.Scheme
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.SquareDH
public import CslibFrontier.Crypto.Game
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.CloseTo -- shake: keep
import CslibFrontier.Crypto.Game.Order -- shake: keep
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag -- shake: keep
import CslibFrontier.Probability.BitString.List -- shake: keep
import CslibFrontier.Probability.PMF.Bind -- shake: keep
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Computational sender privacy for Chou–Orlandi oblivious transfer in the ROM

This module proves computational sender privacy of the word-level 1-out-of-2 Chou–Orlandi
oblivious transfer protocol (`ChouOrlandiOT.Scheme`) in the random-oracle model under the
computational Diffie–Hellman (`CDH`) and decisional Diffie–Hellman (`DDH`) assumptions of the
underlying `DecodablePrimeOrderGroupFamily`, reusing the word-level Square-DH → CDH reduction from
`CslibFrontier.Crypto.Computational.DiffieHellman.SquareDH`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coIdealOTHandler`: single-query ideal 1-out-of-2 OT
  oracle returning `if req.2 == [true] then m₁ else m₀` on its first call.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coSenderRealGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coSenderIdealGame`: real-world (shared lazy ROM) and
  ideal-world (single-query `IdealOT`) sender-privacy experiments against uniform oracle-PPT
  malicious receivers.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.COSenderPrivacy`: simulation-based ROM sender
  privacy against every uniform oracle-PPT malicious receiver and every uniform strict-PPT
  message-pair sampler.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coSim`: universal uniform strict oracle-PPT
  simulator programming the lazy RO lazily at the first queried key `K_c` via a single `IdealOT`
  query.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coToSqDH`: certified uniform strict-PPT reduction
  from the both-keys-queried bad event to `PrimeOrderGroupFamily.sqDHWordGame`.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isOraclePPTOn_coSim`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_coToSqDH`: uniform strict (oracle-)PPT
  certificates for `coSim` and `coToSqDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_coSenderReal_coSenderIdeal_le`:
  quantitative ROM sender-privacy advantage bound in terms of `coSim`, `coToSqDH`, and
  `sqDHWordGame`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.CDH.coSenderPrivacy`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.CDH.coSenderPrivacy_pure`: computational ROM
  sender privacy under `F.CDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.coSenderPrivacy`: corollary under `F.DDH`
  when `1 / order` is negligibly bounded.

## Scope

The protocol is inspired by [ChouOrlandi2015]; the primary paper PDF was not consulted at source
(bibliographic metadata only), so the definitions and theorems here are standalone word-level
random-oracle results rather than cited-paper locator claims. `COSenderPrivacy` models
single-instance static non-UC sender privacy where the malicious receiver `R` outputs a single
`Bool` without auxiliary input `z` or a post-execution distinguisher seeing `(m₀, m₁)` jointly
with `R`'s output, and `coSenderEncOracle` hashes `k_i` alone rather than `(A, B, k_i)`.

## References

* [ChouOrlandi2015] T. Chou and C. Orlandi, *The Simplest Protocol for Oblivious Transfer*,
  LATINCRYPT 2015.
-/

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols.BellareMicaliOT PrimeOrderGroupFamily
open scoped NNReal ENNReal

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

public section

/-! ### Real-world and ideal-world ROM sender privacy games -/

/-- Encoding of a Chou–Orlandi lazy random-oracle cache mapping bit-string queries to digests. -/
private abbrev encCOROCache : List (List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits encBits)

/-- State of the real-world ROM sender-privacy challenger: shared lazy random-oracle cache and a
flag recording whether the single OT ciphertext query has already been answered. -/
structure CORealState where
  /-- Cached random-oracle entries `(query, digest)`. -/
  roCache : List (List Bool × List Bool)
  /-- Whether the single OT encryption call has already occurred. -/
  otUsed : Bool

/-- Single-query ideal 1-out-of-2 OT oracle: answers the first query `[true]` with `m₁` (and any
other word with `m₀`), then returns `[]` on all subsequent calls. -/
@[expose] noncomputable def coIdealOTHandler (m0 m1 : List Bool) (req : Unit × List Bool)
    (used : Bool) : ProbComp (List Bool × Bool) :=
  -- Treat only the canonical encoding `[true]` as choice 1.
  if used then pure ([], true)
  else pure (if req.2 == [true] then m1 else m0, true)

/-- Ideal-world ROM sender-privacy game: message pair `(m₀, m₁) ← gen n d` is placed behind the
single-query ideal OT oracle `coIdealOTHandler`, and simulator `sim n d` interacts only with it. -/
@[expose] noncomputable def coSenderIdealGame {Desc : Type} (setup : ℕ → PMF Desc)
    (gen : ℕ → Desc → ProbComp (List Bool × List Bool))
    (sim : ℕ → Desc → FunctionOracleComp Unit Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let msgs ← gen n d
    let res ← (ProbOracleComp.runState (sim n d)
      (coIdealOTHandler msgs.1 msgs.2)).run false
    return res.1

/-- Real-world oracle handler for a malicious receiver with channel `false` (OT message `B`) and
channel `true` (lazy random oracle `H`). -/
@[expose] noncomputable def coRealHandler (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (req : Bool × List Bool) (state : CORealState) :
    ProbComp (List Bool × CORealState) :=
  if req.1 then do
    let res ← coLazyROHandler msgLen ((), req.2) state.roCache
    return (res.1, ⟨res.2, state.otUsed⟩)
  else if state.otUsed then
    return ([], state)
  else do
    let otRes ← (ProbOracleComp.runState
      (F.coSenderEncOracle msgLen d keys m0 m1 req.2) (coLazyROHandler msgLen)).run state.roCache
    return (encSilentOption encCOCiphertextPair otRes.1, ⟨otRes.2, true⟩)

/-- Real-world ROM sender-privacy game for group setup `setup`, message length `msgLen`,
message-pair sampler `gen`, and malicious oracle receiver `R`. -/
@[expose] noncomputable def coSenderRealGame (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let msgs ← gen n d
    let keys ← F.coSetupProb n d
    let res ← (ProbOracleComp.runState
      (R n (encProd F.encDesc encBits (d, keys.publicKey)))
      (F.coRealHandler (msgLen n) d keys msgs.1 msgs.2)).run ⟨[], false⟩
    return res.1

/-- **Computational ROM sender privacy** for Chou–Orlandi OT: for every uniform oracle-PPT
malicious receiver `R`, there exists a uniform oracle-PPT simulator `sim` making only
`Unit`-indexed ideal OT queries such that for every uniform strict-PPT message-pair sampler `gen`
returning `msgLen n`-bit pairs, the ideal game is computationally indistinguishable from
`coSenderRealGame`. -/
@[expose] def COSenderPrivacy (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) : Prop :=
  ∀ (R : ℕ → List Bool → FunctionOracleComp Bool Bool),
    IsOraclePPT encBool R →
    ∃ sim : ℕ → F.Desc → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encProd encUnary F.encDesc) encBool (fun p => sim p.1 p.2) ∧
      ∀ (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool)),
        IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits) (fun p => gen p.1 p.2) →
        (∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
          m.1.length = msgLen n ∧ m.2.length = msgLen n) →
        Negligible fun n =>
          Game.advantage (F.coSenderRealGame setup msgLen gen R n)
            (coSenderIdealGame setup gen sim n)

/-! ### Universal oracle-PPT simulator `coSim` -/

private structure COSimState where
  roCache : List (List Bool × List Bool)
  otUsed : Bool
  pend0 : Option (List Bool × List Bool)
  pend1 : Option (List Bool × List Bool)
  otQueried : Bool

private enc_structure encCOSimState : COSimState where
  roCache : encCOROCache,
  otUsed : encBool,
  pend0 : (encSilentOption (encProd encBits encBits)),
  pend1 : (encSilentOption (encProd encBits encBits)),
  otQueried : encBool

private def coLookup (cache : List (List Bool × List Bool)) (w : List Bool) :
    Option (List Bool) :=
  (cache.find? (fun entry => entry.1 == w)).map Prod.snd

@[fun_prop]
private theorem computableInPolyTime_coLookup {α : Type} {enc : α ↪ List Bool}
    {cache : α → List (List Bool × List Bool)} {w : α → List Bool}
    (hc : ComputableInPolyTime cache enc encCOROCache)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => coLookup (cache a) (w a)) enc (encOption encBits) := by
  unfold coLookup
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun a (entry : List Bool × List Bool) => entry.1 == w a) hc (by fun_prop)
  fun_prop

private def simQueryOT (msgLen : ℕ) (c : Bool) : FunctionOracleComp Unit (List Bool) :=
  List.take msgLen <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), if c then [true] else [])

private noncomputable def liftSampleBits (w : ℕ) : FunctionOracleComp Unit (List Bool) :=
  ProbOracleComp.sample (Cslib.BitString.sampleList w)

private noncomputable def coSimROFresh (msgLen : ℕ) (w : List Bool) (state : COSimState) :
    FunctionOracleComp Unit (List Bool × COSimState) := do
  let ans ← liftSampleBits msgLen
  return (ans, ⟨(w, ans) :: state.roCache, state.otUsed, state.pend0, state.pend1,
    state.otQueried⟩)

private noncomputable def coSimROQueryPend (msgLen : ℕ) (w : List Bool) (state : COSimState)
    (c : Bool) (ct : List Bool) (p0 p1 : Option (List Bool × List Bool)) :
    FunctionOracleComp Unit (List Bool × COSimState) := do
  let mc ← simQueryOT msgLen c
  let ans := Cslib.BitString.listXor msgLen [ct, mc]
  return (ans, ⟨(w, ans) :: state.roCache, state.otUsed, p0, p1, true⟩)

private noncomputable def coSimROStep (msgLen : ℕ) (w : List Bool) (state : COSimState) :
    FunctionOracleComp Unit (List Bool × COSimState) :=
  (coLookup state.roCache w).elim
    (if state.otUsed && !state.otQueried then
      state.pend0.elim
        (state.pend1.elim (coSimROFresh msgLen w state)
          (fun p1 => if w == p1.1 then
            coSimROQueryPend msgLen w state true p1.2 none none
          else coSimROFresh msgLen w state))
        (fun p0 => if w == p0.1 then
          coSimROQueryPend msgLen w state false p0.2 none state.pend1
        else
          state.pend1.elim (coSimROFresh msgLen w state)
            (fun p1 => if w == p1.1 then
              coSimROQueryPend msgLen w state true p1.2 state.pend0 none
            else coSimROFresh msgLen w state))
    else coSimROFresh msgLen w state)
    (fun ans => pure (ans, state))

private def coSimEncCt (ct0 ct1 : List Bool) : List Bool :=
  encSilentOption encCOCiphertextPair (some ⟨ct0, ct1⟩)

@[fun_prop]
private theorem computableInPolyTime_coSimEncCt {α : Type} {enc : α ↪ List Bool}
    {ct0 ct1 : α → List Bool}
    (h0 : ComputableInPolyTime ct0 enc encBits)
    (h1 : ComputableInPolyTime ct1 enc encBits) :
    ComputableInPolyTime (fun a => coSimEncCt (ct0 a) (ct1 a)) enc encBits := by
  unfold coSimEncCt
  exact (ComputableInPolyTime.optionSome encCOCiphertextPair |>.comp (by fun_prop)).encoding_comp

private noncomputable def coSimOTFresh (msgLen : ℕ) (k0 k1 : List Bool) (state : COSimState) :
    FunctionOracleComp Unit (List Bool × COSimState) := do
  let ct0 ← liftSampleBits msgLen
  let ct1 ← liftSampleBits msgLen
  return (coSimEncCt ct0 ct1,
    ⟨state.roCache, true, some (k0, ct0), some (k1, ct1), false⟩)

private noncomputable def coSimOTPend (choose1 : Bool) (msgLen : ℕ) (kFresh eKnown : List Bool)
    (state : COSimState) : FunctionOracleComp Unit (List Bool × COSimState) := do
  let m ← simQueryOT msgLen choose1
  let ctFresh ← liftSampleBits msgLen
  let ctKnown := Cslib.BitString.listXor msgLen [eKnown, m]
  return (coSimEncCt (if choose1 then ctFresh else ctKnown) (if choose1 then ctKnown else ctFresh),
    ⟨state.roCache, true, if choose1 then some (kFresh, ctFresh) else none,
      if choose1 then none else some (kFresh, ctFresh), true⟩)

private noncomputable def coSimOTBothCached (msgLen : ℕ) (e0 e1 : List Bool) (state : COSimState) :
    FunctionOracleComp Unit (List Bool × COSimState) := do
  let m0 ← simQueryOT msgLen false
  let ct0 := Cslib.BitString.listXor msgLen [e0, m0]
  let ct1 := Cslib.BitString.listXor msgLen [e1, []]
  return (coSimEncCt ct0 ct1, ⟨state.roCache, true, none, none, true⟩)

private noncomputable def coSimOTStep (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (msgWord : List Bool) (state : COSimState) :
    FunctionOracleComp Unit (List Bool × COSimState) :=
  if state.otUsed then
    pure ([], state)
  else if F.isElem (d, msgWord) then
    let a := ofBits keys.secretKey
    let k0 := F.smul (d, a, msgWord)
    let k1 := F.smul (d, a, F.wordSub d msgWord keys.publicKey)
    (coLookup state.roCache k0).elim
      ((coLookup state.roCache k1).elim
        (coSimOTFresh msgLen k0 k1 state)
        (fun e1 => coSimOTPend true msgLen k0 e1 state))
      (fun e0 =>
        (coLookup state.roCache k1).elim
          (coSimOTPend false msgLen k1 e0 state)
          (fun e1 => coSimOTBothCached msgLen e0 e1 state))
  else
    pure ([], ⟨state.roCache, true, none, none, state.otQueried⟩)

private noncomputable def coSimStep (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (req : Bool × List Bool) (state : COSimState) :
    FunctionOracleComp Unit (List Bool × COSimState) :=
  if req.1 then coSimROStep msgLen req.2 state
  else F.coSimOTStep msgLen d keys req.2 state

/-- Universal ROM simulator for malicious Chou–Orlandi receivers `R`. -/
noncomputable def coSim (msgLen : ℕ → ℕ)
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) (d : F.Desc) :
    FunctionOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample (F.coSetupProb n d)
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (F.coSimStep (msgLen n) d keys))
    (R n (encProd F.encDesc encBits (d, keys.publicKey)))).run ⟨[], false, none, none, false⟩
  return res.1

private abbrev SimCaller (F : DecodablePrimeOrderGroupFamily) := (ℕ × F.Desc) × COKeyPair

private abbrev encSimCaller (F : DecodablePrimeOrderGroupFamily) :
    SimCaller F ↪ List Bool :=
  encProd (encProd encUnary F.encDesc) encCOKeyPair

private theorem isOraclePPTOn_coSimStep {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    IsOraclePPTOn (encHandlerCall (encSimCaller F) encBool encCOSimState)
      (encProd encBits encCOSimState)
      (fun ⟨caller, req, state⟩ =>
        F.coSimStep (msgLen caller.1.1) caller.1.2 caller.2 req state) := by
  unfold coSimStep coSimROStep coSimROFresh coSimROQueryPend coSimOTStep coSimOTFresh
    coSimOTPend coSimOTBothCached simQueryOT liftSampleBits
  realize_ppt

private theorem encCOSimState_length_eq (s : COSimState) :
    (encCOSimState s).length =
      2 * (encList (encProd encBits encBits) s.roCache).length +
        2 * (encSilentOption (encProd encBits encBits) s.pend0).length +
        2 * (encSilentOption (encProd encBits encBits) s.pend1).length + 7 := by
  rcases s with ⟨c, u, p0, p1, q⟩
  enc_len [encCOSimState_apply, encCOROCache]

private theorem length_mem_support_liftSampleBits {w : ℕ} {ans : List Bool}
    (h : ans ∈ OracleComp.support (liftSampleBits w)) : ans.length = w := by
  obtain ⟨_, _, _, hpmf⟩ := ProbOracleComp.mem_support_iff_exists.mp h
  simp only [liftSampleBits, ProbOracleComp.run_interpret_sample,
    BitString.eval_sampleList, _root_.PMF.mem_support_map_iff] at hpmf
  rcases hpmf with ⟨_, y, hy, heq⟩
  obtain rfl := congrArg Prod.fst heq
  exact BitString.length_of_mem_support_uniformList hy

private theorem encSimStateGrowth_ro (msgLen : ℕ) (w ans : List Bool) (state : COSimState)
    (hans : ans.length = msgLen) {p0 p1 : Option (List Bool × List Bool)}
    (hp0 : p0 = state.pend0 ∨ p0 = none) (hp1 : p1 = state.pend1 ∨ p1 = none)
    (u q : Bool) :
    (encCOSimState ⟨(w, ans) :: state.roCache, u, p0, p1, q⟩).length ≤
      (encCOSimState state).length + 2 * (2 * (2 * w.length + 2 + msgLen) + 2) := by
  have hlenOpt {o o' : Option (List Bool × List Bool)} (h : o' = o ∨ o' = none) :
      (encSilentOption (encProd encBits encBits) o').length ≤
        (encSilentOption (encProd encBits encBits) o).length := by
    rcases h with rfl | rfl
    · exact le_rfl
    · simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
  have h0 := hlenOpt hp0
  have h1 := hlenOpt hp1
  rw [encCOSimState_length_eq, encCOSimState_length_eq]
  dsimp only
  have hcache : (encList (encProd encBits encBits) ((w, ans) :: state.roCache)).length =
      (encList (encProd encBits encBits) state.roCache).length +
        2 * (2 * w.length + 1 + ans.length) + 1 := by
    enc_len [encList_cons, encProd_apply]
  omega

private theorem encSimStateGrowth_ot (msgLen : ℕ) (k0 k1 : List Bool) (state : COSimState)
    (p0 p1 : Option (List Bool × List Bool))
    (hp0 : p0 = none ∨ ∃ ct0, ct0.length = msgLen ∧ p0 = some (k0, ct0))
    (hp1 : p1 = none ∨ ∃ ct1, ct1.length = msgLen ∧ p1 = some (k1, ct1))
    (u q : Bool) :
    (encCOSimState ⟨state.roCache, u, p0, p1, q⟩).length ≤
      (encCOSimState state).length +
        2 * (2 * k0.length + 2 + msgLen + 1) + 2 * (2 * k1.length + 2 + msgLen + 1) := by
  have hlenOpt {k : List Bool} {p : Option (List Bool × List Bool)}
      (hp : p = none ∨ ∃ ct, ct.length = msgLen ∧ p = some (k, ct)) :
      (encSilentOption (encProd encBits encBits) p).length ≤ 2 * k.length + 2 + msgLen + 1 := by
    rcases hp with rfl | ⟨ct, hc, rfl⟩
    · simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
    · rw [encSilentOption_some]
      enc_len [encProd_apply]
  have h0 := hlenOpt hp0
  have h1 := hlenOpt hp1
  rw [encCOSimState_length_eq, encCOSimState_length_eq]
  dsimp only
  omega

private theorem coSimROFresh_preserve (msgLen : ℕ) (w : List Bool) (state : COSimState)
    (result : List Bool × COSimState)
    (hres : result ∈ OracleComp.support (coSimROFresh msgLen w state)) :
    (encCOSimState result.2).length ≤
      (encCOSimState state).length + 2 * (2 * (2 * w.length + 2 + msgLen) + 2) := by
  unfold coSimROFresh at hres
  supp_cases hres with ⟨ans, hmem, rfl⟩
  exact encSimStateGrowth_ro msgLen w ans state
    (length_mem_support_liftSampleBits hmem) (Or.inl rfl) (Or.inl rfl) _ _

private theorem coSimROQueryPend_preserve (msgLen : ℕ) (w : List Bool) (state : COSimState)
    (c : Bool) (ct : List Bool) {p0 p1 : Option (List Bool × List Bool)}
    (hp0 : p0 = state.pend0 ∨ p0 = none) (hp1 : p1 = state.pend1 ∨ p1 = none)
    (result : List Bool × COSimState)
    (hres : result ∈ OracleComp.support (coSimROQueryPend msgLen w state c ct p0 p1)) :
    (encCOSimState result.2).length ≤
      (encCOSimState state).length + 2 * (2 * (2 * w.length + 2 + msgLen) + 2) := by
  unfold coSimROQueryPend at hres
  supp_cases hres
  exact encSimStateGrowth_ro msgLen w _ state (BitString.length_listXor _ _) hp0 hp1 _ _

private theorem coSimROStep_preserve (msgLen : ℕ) (w : List Bool) (state : COSimState)
    (result : List Bool × COSimState)
    (hres : result ∈ OracleComp.support (coSimROStep msgLen w state)) :
    (encCOSimState result.2).length ≤
      (encCOSimState state).length + 2 * (2 * (2 * w.length + 2 + msgLen) + 2) := by
  unfold coSimROStep at hres
  rcases hlook : coLookup state.roCache w with _ | ans
  · simp only [hlook, Option.elim_none] at hres
    by_cases hcond : state.otUsed && !state.otQueried
    · simp only [hcond, ↓reduceIte] at hres
      rcases Option.eq_none_or_eq_some state.pend0 with hp0 | ⟨p0, hp0⟩
      · simp only [hp0, Option.elim_none] at hres
        rcases Option.eq_none_or_eq_some state.pend1 with hp1 | ⟨p1, hp1⟩
        · simp only [hp1, Option.elim_none] at hres
          exact coSimROFresh_preserve msgLen w state result hres
        · simp only [hp1, Option.elim_some] at hres
          split_ifs at hres
          · exact coSimROQueryPend_preserve msgLen w state _ _ (Or.inr rfl) (Or.inr rfl) result hres
          · exact coSimROFresh_preserve msgLen w state result hres
      · simp only [hp0, Option.elim_some] at hres
        split_ifs at hres
        · exact coSimROQueryPend_preserve msgLen w state _ _ (Or.inr rfl) (Or.inl rfl) result hres
        · rcases Option.eq_none_or_eq_some state.pend1 with hp1 | ⟨p1, hp1⟩
          · simp only [hp1, Option.elim_none] at hres
            exact coSimROFresh_preserve msgLen w state result hres
          · simp only [hp1, Option.elim_some] at hres
            split_ifs at hres
            · exact coSimROQueryPend_preserve msgLen w state _ _ (Or.inl hp0.symm) (Or.inr rfl)
                result hres
            · exact coSimROFresh_preserve msgLen w state result hres
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hres
      exact coSimROFresh_preserve msgLen w state result hres
  · simp only [hlook, Option.elim_some] at hres
    supp_cases hres
    dsimp only
    omega

private theorem coSimOTStep_preserve (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (w : List Bool) (state : COSimState) (result : List Bool × COSimState)
    (hres : result ∈ OracleComp.support (F.coSimOTStep msgLen d keys w state)) :
    let k0 := F.smul (d, ofBits keys.secretKey, w)
    let k1 := F.smul (d, ofBits keys.secretKey, F.wordSub d w keys.publicKey)
    (encCOSimState result.2).length ≤ (encCOSimState state).length +
      2 * (2 * k0.length + 2 + msgLen + 1) + 2 * (2 * k1.length + 2 + msgLen + 1) := by
  unfold coSimOTStep at hres
  dsimp only at hres ⊢
  set k0 := F.smul (d, ofBits keys.secretKey, w)
  set k1 := F.smul (d, ofBits keys.secretKey, F.wordSub d w keys.publicKey)
  split_ifs at hres
  · supp_cases hres
    dsimp only
    omega
  · cases hl0 : coLookup state.roCache k0 <;> cases hl1 : coLookup state.roCache k1 <;>
      simp only [hl0, hl1, Option.elim_none, Option.elim_some, coSimOTFresh, coSimOTPend,
        coSimOTBothCached, ite_true, Bool.false_eq_true, ite_false] at hres
    · supp_cases hres with ⟨ct0, hmem0, ct1, hmem1, rfl⟩
      exact encSimStateGrowth_ot msgLen k0 k1 state _ _
        (Or.inr ⟨ct0, length_mem_support_liftSampleBits hmem0, rfl⟩)
        (Or.inr ⟨ct1, length_mem_support_liftSampleBits hmem1, rfl⟩) _ _
    · supp_cases hres with ⟨_, _, ct0, hmem0, rfl⟩
      exact encSimStateGrowth_ot msgLen k0 k1 state _ _
        (Or.inr ⟨ct0, length_mem_support_liftSampleBits hmem0, rfl⟩) (Or.inl rfl) _ _
    · supp_cases hres with ⟨_, _, ct1, hmem1, rfl⟩
      exact encSimStateGrowth_ot msgLen k0 k1 state _ _
        (Or.inl rfl) (Or.inr ⟨ct1, length_mem_support_liftSampleBits hmem1, rfl⟩) _ _
    · supp_cases hres
      exact encSimStateGrowth_ot msgLen k0 k1 state _ _ (Or.inl rfl) (Or.inl rfl) _ _
  · supp_cases hres
    exact encSimStateGrowth_ot msgLen k0 k1 state _ _ (Or.inl rfl) (Or.inl rfl) _ _

private noncomputable def coSimGrowth (msgLen : ℕ → ℕ) (caller : SimCaller F) (w : List Bool) : ℕ :=
  let k0 := F.smul (caller.1.2, ofBits caller.2.secretKey, w)
  let k1 := F.smul (caller.1.2, ofBits caller.2.secretKey,
    F.wordSub caller.1.2 w caller.2.publicKey)
  2 * (2 * (2 * w.length + 2 + msgLen caller.1.1) + 2) +
    2 * (2 * k0.length + 2 + msgLen caller.1.1 + 1) +
    2 * (2 * k1.length + 2 + msgLen caller.1.1 + 1)

private theorem coSimGrowth_polyBounded {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    PolyBounded (fun p : SimCaller F × List Bool => (encProd (encSimCaller F) encBits p).length)
      (fun p => F.coSimGrowth msgLen p.1 p.2) := by
  have hp : ComputableInPolyTime (fun p : SimCaller F × List Bool => F.coSimGrowth msgLen p.1 p.2)
      (encProd (encSimCaller F) encBits) encUnary := by
    unfold coSimGrowth
    realize_ppt
  simpa only [encUnary_apply, List.length_replicate] using hp.polyBounded_length

/-- The universal simulator `coSim` is uniformly strict oracle PPT whenever `msgLen` is
computable in unary polynomial time and `R` is uniform oracle PPT. -/
theorem isOraclePPTOn_coSim {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary)
    {R : ℕ → List Bool → FunctionOracleComp Bool Bool} (hR : IsOraclePPT encBool R) :
    IsOraclePPTOn (encProd encUnary F.encDesc) encBool (fun p => F.coSim msgLen R p.1 p.2) := by
  let initState : COSimState :=
    { roCache := [], otUsed := false, pend0 := none, pend1 := none, otQueried := false }
  have hrun := hR.run_interpret_preprocess_open_of_bounded_growth
    (External := Unit) (Caller := SimCaller F) (State := COSimState)
    (input := encSimCaller F) (operationEncoding := encBool) (stateEncoding := encCOSimState)
    (handler := fun caller => F.coSimStep (msgLen caller.1.1) caller.1.2 caller.2)
    (prepare := fun caller =>
      (caller.1.1, encProd F.encDesc encBits (caller.1.2, caller.2.publicKey)))
    (initial := fun _ => initState) (growth := F.coSimGrowth msgLen)
    (by fun_prop) (F.isOraclePPTOn_coSimStep hlen) (.const initState)
    (fun _ _ => True) (fun _ => trivial) (F.coSimGrowth_polyBounded hlen) ?_
  · have hsetup := F.isPPTOn_coSetupProb
    unfold coSim
    realize_ppt
  · intro caller req state _ result hres
    refine ⟨trivial, ?_⟩
    unfold coSimStep at hres
    dsimp only [coSimGrowth]
    split_ifs at hres with hro
    · have h := coSimROStep_preserve (msgLen caller.1.1) req.2 state result hres
      omega
    · have h := F.coSimOTStep_preserve (msgLen caller.1.1) caller.1.2 caller.2 req.2 state
        result hres
      dsimp only at h
      omega

/-! ### Game equivalence up to `BothQueried` -/

private noncomputable def coKeysOfExp (d : F.Desc) (a : ZMod (F.order d)) : COKeyPair :=
  ⟨F.encode d (a • F.generator d), encNat a.val⟩

private theorem smul_ofBits_encNat_eq (d : F.Desc) {k₁ k₂ : ℕ}
    (hk : (k₁ : ZMod (F.order d)) = (k₂ : ZMod (F.order d))) {w : List Bool}
    (hw : F.isElem (d, w) = true) :
    F.smul (d, ofBits (encNat k₁), w) = F.smul (d, ofBits (encNat k₂), w) := by
  rcases F.exists_decode_eq_some_of_isElem hw with ⟨B, _, hB⟩
  rw [← hB]
  simp only [encNat_apply, ofBits_bits, F.smul_encode, hk]

private theorem wordSub_of_isElem (d : F.Desc) (A : F.Carrier d) {w : List Bool}
    (hw : F.isElem (d, w) = true) :
    F.isElem (d, F.wordSub d w (F.encode d A)) = true := by
  rcases F.exists_decode_eq_some_of_isElem hw with ⟨B, _, hB⟩
  rw [← hB, F.wordSub_encode]
  exact F.isElem_encode d _

private theorem coSenderKey_ne_of_ne_zero (d : F.Desc) {a : ZMod (F.order d)} (ha : a ≠ 0)
    {w : List Bool} (hw : F.isElem (d, w) = true) :
    F.smul (d, a.val, w) ≠
      F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d))) := by
  rcases F.exists_decode_eq_some_of_isElem hw with ⟨B, _, hB⟩
  rw [← hB, F.wordSub_encode, F.smul_encode, F.smul_encode, ZMod.natCast_zmod_val]
  intro heq
  have hgrp : a • B = a • (B - a • F.generator d) := F.encode_injective d heq
  have hzero : a • (a • F.generator d) = 0 := by
    rw [smul_sub] at hgrp
    have h1 := congrArg (a • B - ·) hgrp
    simpa [sub_sub_cancel, sub_self] using h1.symm
  have hsub : (a * a) • F.generator d = (0 : ZMod (F.order d)) • F.generator d := by
    rw [mul_smul, zero_smul, hzero]
  have ha2 : a * a = 0 := F.smul_generator_injective d hsub
  have hdvd : F.order d ∣ a.val * a.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using ha2
  have ha0 : a = 0 := by
    rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
    exact ((Nat.Prime.dvd_mul (F.prime_order d)).mp hdvd).elim id id
  exact ha ha0

private theorem coLookup_cons (w ans : List Bool) (cache : List (List Bool × List Bool)) :
    coLookup ((w, ans) :: cache) = Function.update (coLookup cache) w (some ans) := by
  funext x
  unfold coLookup
  by_cases hx : x = w
  · subst hx; simp
  · have hne : (w == x) = false := beq_false_of_ne (Ne.symm hx)
    simp [List.find?, hne, Function.update, hx]

private abbrev COFnState := (List Bool → Option (List Bool)) × Bool

private noncomputable def coFnLazyStep (msgLen : ℕ) (w : List Bool)
    (tbl : List Bool → Option (List Bool)) :
    PMF (List Bool × (List Bool → Option (List Bool))) :=
  match tbl w with
  | some ans => PMF.pure (ans, tbl)
  | none => (Cslib.BitString.uniformList msgLen).map fun ans =>
      (ans, Function.update tbl w (some ans))

private theorem run_coLazyROHandler_map (msgLen : ℕ) (w : List Bool)
    (cache : List (List Bool × List Bool)) :
    (ProbComp.eval (coLazyROHandler msgLen ((), w) cache)).map
        (fun (a, c') => (a, coLookup c')) =
      coFnLazyStep msgLen w (coLookup cache) := by
  unfold coLazyROHandler coFnLazyStep
  cases h : cache.find? (fun entry => entry.1 == w) with
  | none =>
    simp only [coLookup, h, Option.map_none, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rw [PMF.map]
    refine congrArg ((BitString.uniformList msgLen).bind ·) (funext fun ans => ?_)
    exact congrArg PMF.pure (Prod.ext rfl (coLookup_cons w ans cache))
  | some entry =>
    simp [coLookup, h, ProbComp.eval_pure]

private noncomputable def coFnRealHandler (msgLen : ℕ) (d : F.Desc) (a : ZMod (F.order d))
    (m0 m1 : List Bool) (req : Bool × List Bool) (st : COFnState) :
    PMF (List Bool × COFnState) :=
  if req.1 then
    (coFnLazyStep msgLen req.2 st.1).map fun p => (p.1, (p.2, st.2))
  else if st.2 then
    PMF.pure ([], st)
  else if F.isElem (d, req.2) then
    let k0 := F.smul (d, a.val, req.2)
    let k1 := F.smul (d, a.val, F.wordSub d req.2 (F.encode d (a • F.generator d)))
    (coFnLazyStep msgLen k0 st.1).bind fun (pad0, t1) =>
      (coFnLazyStep msgLen k1 t1).bind fun (pad1, t2) =>
        PMF.pure (coSimEncCt (Cslib.BitString.listXor msgLen [pad0, m0])
          (Cslib.BitString.listXor msgLen [pad1, m1]), (t2, true))
  else
    PMF.pure ([], (st.1, true))

private noncomputable def coRealUniformGame (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (gen n d)).bind fun msgs =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (ProbOracleComp.runWith (F.coFnRealHandler (msgLen n) d a msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
          (fun _ => none, false)).map Prod.fst

private theorem coLazyROHandler_len (msgLen : ℕ) (u : Unit × List Bool)
    (c : List (List Bool × List Bool)) (hc : ∀ e ∈ c, e.2.length = msgLen)
    {x : List Bool × List (List Bool × List Bool)}
    (hx : x ∈ (ProbComp.eval (coLazyROHandler msgLen u c)).support) :
    x.1.length = msgLen ∧ ∀ e ∈ x.2, e.2.length = msgLen := by
  unfold coLazyROHandler at hx
  cases hf : c.find? (fun entry => entry.1 == u.2) with
  | none =>
    simp only [hf] at hx
    supp_cases hx [BitString.eval_sampleList] with ⟨y, hy, rfl⟩
    refine ⟨BitString.length_of_mem_support_uniformList hy, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he'
    · exact BitString.length_of_mem_support_uniformList hy
    · exact hc e he'
  | some entry =>
    simp only [hf] at hx
    supp_cases hx
    exact ⟨hc entry (List.mem_of_find?_eq_some hf), hc⟩

private theorem coRealHandler_roLenInv (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (q : Bool × List Bool) (s : CORealState)
    (hs : ∀ e ∈ s.roCache, e.2.length = msgLen)
    (ans : List Bool) (s' : CORealState)
    (hmem : (ans, s') ∈ (ProbComp.eval (F.coRealHandler msgLen d keys m0 m1 q s)).support) :
    ∀ e ∈ s'.roCache, e.2.length = msgLen := by
  unfold coRealHandler at hmem
  split_ifs at hmem with h1 h2
  · supp_cases hmem with ⟨r, hr, _, rfl⟩
    exact (coLazyROHandler_len msgLen ((), q.2) s.roCache hs hr).2
  · supp_cases hmem
    exact hs
  · supp_cases hmem with ⟨otRes, hot, _, rfl⟩
    rw [ProbOracleComp.eval_runState, ProbOracleComp.runWith_eq_run_interpret] at hot
    exact ProbOracleComp.run_interpret_invariant _ _
      (fun u c hc a s' hx => (coLazyROHandler_len msgLen u c hc hx).2) _ _ hs otRes.1 otRes.2 hot

private theorem coRealHandler_sim_fn (msgLen : ℕ) (d : F.Desc) (aNat : ℕ) (m0 m1 : List Bool)
    (prog : FunctionOracleComp Bool Bool) :
    let keys : COKeyPair := ⟨F.smul (d, aNat, F.encode d (F.generator d)), encNat aNat⟩
    let a : ZMod (F.order d) := aNat
    (ProbOracleComp.runWith (fun q s => ProbComp.eval (F.coRealHandler msgLen d keys m0 m1 q s))
        prog ⟨[], false⟩).map Prod.fst =
      (ProbOracleComp.runWith (F.coFnRealHandler msgLen d a m0 m1) prog
        (fun _ => none, false)).map Prod.fst := by
  intro keys a
  let inv (s : CORealState) : Prop := ∀ e ∈ s.roCache, e.2.length = msgLen
  let proj (s : CORealState) : COFnState := (coLookup s.roCache, s.otUsed)
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _ proj inv
    (F.coRealHandler_roLenInv msgLen d keys m0 m1) ?_ prog ⟨[], false⟩ fun _ h => by simp at h
  intro q s hs
  unfold coRealHandler coFnRealHandler
  split_ifs with h1 h2 h3
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    have hsub := run_coLazyROHandler_map msgLen q.2 s.roCache
    have h2 := congrArg (PMF.map fun p : List Bool × (List Bool → Option (List Bool)) =>
      (p.1, (p.2, s.otUsed))) hsub
    simpa only [PMF.map_comp, PMF.map, PMF.bind_bind, PMF.pure_bind, proj,
      Function.comp_def] using h2
  · simp [proj, ProbComp.eval_pure]
  · simp only [coSenderEncOracle, h3, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_bind, PMF.pure_bind]
    have hk0 : F.smul (d, ofBits keys.secretKey, q.2) = F.smul (d, a.val, q.2) := by
      simpa only [keys, encNat_apply, ofBits_bits] using
        F.smul_ofBits_encNat_eq d (ZMod.natCast_zmod_val a).symm h3
    have hk1 : F.smul (d, ofBits keys.secretKey, F.wordSub d q.2 keys.publicKey) =
        F.smul (d, a.val, F.wordSub d q.2 (F.encode d (a • F.generator d))) := by
      have hpk : keys.publicKey = F.encode d (a • F.generator d) := by
        simp [keys, a, F.smul_encode]
      rw [hpk]
      simpa only [keys, encNat_apply, ofBits_bits] using F.smul_ofBits_encNat_eq d
        (ZMod.natCast_zmod_val a).symm (F.wordSub_of_isElem d (a • F.generator d) h3)
    rw [hk0, hk1]
    set k0 := F.smul (d, a.val, q.2)
    set k1 := F.smul (d, a.val, F.wordSub d q.2 (F.encode d (a • F.generator d)))
    rw [← run_coLazyROHandler_map msgLen k0 s.roCache]
    simp only [PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun x0 hx0 => ?_
    have hx0' := coLazyROHandler_len msgLen ((), k0) s.roCache hs hx0
    simp only [Function.comp_def, Prod.map, id_eq]
    rw [← run_coLazyROHandler_map msgLen k1 x0.2, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun x1 hx1 => ?_
    have hx1' := coLazyROHandler_len msgLen ((), k1) x0.2 hx0'.2 hx1
    simp [proj, coSimEncCt, List.take_of_length_le hx0'.1.le,
      List.take_of_length_le hx1'.1.le]
  · simp [proj, coSenderEncOracle, h3]

private theorem advantage_coSenderRealGame_coRealUniformGame_le (setup : ℕ → PMF F.Desc)
    (msgLen : ℕ → ℕ) (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) :
    Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (F.coRealUniformGame setup msgLen gen R n) ≤ 1 / 2 ^ n := by
  unfold coSenderRealGame coRealUniformGame coSetupProb Game.withSetup
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_runState, pmf_norm]
  peel_binds d msgs
  have hrew : (ProbComp.eval (F.sampleExp n d)).bind (fun a =>
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (F.coRealHandler (msgLen n) d
          ⟨F.smul (d, a, F.encode d (F.generator d)), encNat a⟩ msgs.1 msgs.2 q s))
        (R n (encProd F.encDesc encBits (d, F.smul (d, a, F.encode d (F.generator d)))))
        ⟨[], false⟩).bind fun res => PMF.pure res.1) =
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        (ProbOracleComp.runWith (F.coFnRealHandler (msgLen n) d (a : ZMod (F.order d))
          msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits (d, F.encode d ((a : ZMod (F.order d)) • F.generator d))))
          (fun _ => none, false)).map Prod.fst := by
    refine PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    have hsim := F.coRealHandler_sim_fn (msgLen n) d a msgs.1 msgs.2
      (R n (encProd F.encDesc encBits (d, F.smul (d, a, F.encode d (F.generator d)))))
    simpa only [F.smul_encode, PMF.map, Function.comp_def] using hsim
  rw [hrew]
  exact F.advantage_bind_sampleExp_le n d fun a =>
    (ProbOracleComp.runWith (F.coFnRealHandler (msgLen n) d a msgs.1 msgs.2)
      (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
      (fun _ => none, false)).map Prod.fst

/-! ### Simulator equivalence up to `coBad` (`BothQueried`) -/

private noncomputable def coSimJointHandler (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (req : Bool × List Bool) (st : COSimState × Bool) :
    PMF (List Bool × COSimState × Bool) :=
  (ProbOracleComp.runWith (fun q b => ProbComp.eval (coIdealOTHandler m0 m1 q b))
      (F.coSimStep msgLen d keys req st.1) st.2).map
    fun ⟨⟨r, s'⟩, b'⟩ => (r, (s', b'))

private noncomputable def coSimJointUniformGame (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (gen n d)).bind fun msgs =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (ProbOracleComp.runWith
          (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
          (⟨[], false, none, none, false⟩, false)).map Prod.fst

private theorem coSimStep_eq_coKeysOfExp (msgLen : ℕ) (d : F.Desc) (a : ℕ) :
    F.coSimStep msgLen d ⟨F.smul (d, a, F.encode d (F.generator d)), encNat a⟩ =
      F.coSimStep msgLen d (F.coKeysOfExp d (a : ZMod (F.order d))) := by
  funext q st
  rcases q with ⟨b, w⟩
  cases b
  · simp only [coSimStep, coSimOTStep, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : st.otUsed
    · simp [hu]
    · by_cases his : F.isElem (d, w)
      · have hk0 : F.smul (d, ofBits (encNat a), w) =
            F.smul (d, ofBits (encNat (a : ZMod (F.order d)).val), w) :=
          F.smul_ofBits_encNat_eq d (ZMod.natCast_zmod_val _).symm his
        have hpk : F.smul (d, a, F.encode d (F.generator d)) =
            (F.coKeysOfExp d (a : ZMod (F.order d))).publicKey := by
          simp [coKeysOfExp, F.smul_encode]
        have hk1 : F.smul (d, ofBits (encNat a),
              F.wordSub d w (F.smul (d, a, F.encode d (F.generator d)))) =
            F.smul (d, ofBits (encNat (a : ZMod (F.order d)).val),
              F.wordSub d w (F.coKeysOfExp d (a : ZMod (F.order d))).publicKey) := by
          rw [hpk]
          exact F.smul_ofBits_encNat_eq d (ZMod.natCast_zmod_val _).symm
            (F.wordSub_of_isElem d _ his)
        simp only [hu, Bool.false_eq_true, ↓reduceIte, his]
        dsimp only [coKeysOfExp] at hk1 ⊢
        rw [hk0, hk1]
      · simp [hu, his]
  · simp [coSimStep]

private theorem advantage_coSimJointUniform_coSenderIdeal_le (setup : ℕ → PMF F.Desc)
    (msgLen : ℕ → ℕ) (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) :
    Game.advantage (coSenderIdealGame setup gen (F.coSim msgLen R) n)
      (F.coSimJointUniformGame setup msgLen gen R n) ≤ 1 / 2 ^ n := by
  unfold coSenderIdealGame coSimJointUniformGame coSim coSetupProb Game.withSetup
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  peel_binds d msgs
  simp only [ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_run_interpret, ProbComp.eval_bind, ProbComp.eval_pure,
    pmf_norm, Function.comp_def]
  have hrew : (ProbComp.eval (F.sampleExp n d)).bind (fun a =>
      (ProbOracleComp.runWith
        (fun q state =>
          (ProbOracleComp.runWith
            (fun q_1 b => ProbComp.eval (coIdealOTHandler msgs.1 msgs.2 q_1 b))
            (F.coSimStep (msgLen n) d ⟨F.smul (d, a, F.encode d (F.generator d)), encNat a⟩
              q state.1) state.2).map
            fun x => (x.1.1, x.1.2, x.2))
        (R n (encProd F.encDesc encBits (d, F.smul (d, a, F.encode d (F.generator d)))))
        (⟨[], false, none, none, false⟩, false)).bind fun x => PMF.pure x.1) =
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        (ProbOracleComp.runWith
          (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d (a : ZMod (F.order d)))
            msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits
            (d, F.encode d ((a : ZMod (F.order d)) • F.generator d))))
          (⟨[], false, none, none, false⟩, false)).map Prod.fst := by
    refine PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    rw [F.coSimStep_eq_coKeysOfExp (msgLen n) d a, F.smul_encode, PMF.map]
    rfl
  dsimp only [StateT.run] at hrew ⊢
  rw [show (ProbComp.eval (F.sampleExp n d)).bind _ = _ from hrew]
  exact F.advantage_bind_sampleExp_le n d fun a =>
    (ProbOracleComp.runWith
      (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
      (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
      (⟨[], false, none, none, false⟩, false)).map Prod.fst

private def coBad (s : COSimState) : Prop :=
  s.otUsed = true ∧
    ((s.pend0 = none ∧ s.pend1 = none ∧ s.otQueried = true) ∨
     (∃ p, s.pend0 = some p ∧ (coLookup s.roCache p.1).isSome = true) ∨
     (∃ p, s.pend1 = some p ∧ (coLookup s.roCache p.1).isSome = true))

private def coBadBool (s : COSimState) : Bool :=
  s.otUsed && ((s.pend0.isNone && s.pend1.isNone && s.otQueried) ||
    (s.pend0.elim false fun p => (coLookup s.roCache p.1).isSome) ||
    (s.pend1.elim false fun p => (coLookup s.roCache p.1).isSome))

private theorem coBad_iff_coBadBool (s : COSimState) : coBad s ↔ coBadBool s = true := by
  unfold coBad coBadBool
  cases s.pend0 <;> cases s.pend1 <;> simp [Bool.and_eq_true, Bool.or_eq_true]

private noncomputable def coMatchedSimHandler (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (req : Bool × List Bool) (st : COSimState × Bool) :
    PMF (List Bool × COSimState × Bool) :=
  let s := st.1
  if req.1 then
    match coLookup s.roCache req.2 with
    | some ans => PMF.pure (ans, st)
    | none =>
      if s.otUsed && s.otQueried then
        match s.pend0 with
        | some p0 =>
          if req.2 == p0.1 then
            let ans := Cslib.BitString.listXor msgLen [p0.2, m0]
            PMF.pure (ans, (⟨(req.2, ans) :: s.roCache, s.otUsed, s.pend0, s.pend1, s.otQueried⟩,
              st.2))
          else
            match s.pend1 with
            | some p1 =>
              if req.2 == p1.1 then
                let ans := Cslib.BitString.listXor msgLen [p1.2, m1]
                PMF.pure (ans,
                  (⟨(req.2, ans) :: s.roCache, s.otUsed, s.pend0, s.pend1, s.otQueried⟩, st.2))
              else F.coSimJointHandler msgLen d keys m0 m1 req st
            | none => F.coSimJointHandler msgLen d keys m0 m1 req st
        | none =>
          match s.pend1 with
          | some p1 =>
            if req.2 == p1.1 then
              let ans := Cslib.BitString.listXor msgLen [p1.2, m1]
              PMF.pure (ans, (⟨(req.2, ans) :: s.roCache, s.otUsed, s.pend0, s.pend1, s.otQueried⟩,
                st.2))
            else F.coSimJointHandler msgLen d keys m0 m1 req st
          | none => F.coSimJointHandler msgLen d keys m0 m1 req st
      else F.coSimJointHandler msgLen d keys m0 m1 req st
  else if !s.otUsed ∧ F.isElem (d, req.2) then
    let a := ofBits keys.secretKey
    let k0 := F.smul (d, a, req.2)
    let k1 := F.smul (d, a, F.wordSub d req.2 keys.publicKey)
    match coLookup s.roCache k0, coLookup s.roCache k1 with
    | some e0, some e1 =>
      PMF.pure (coSimEncCt (Cslib.BitString.listXor msgLen [e0, m0])
        (Cslib.BitString.listXor msgLen [e1, m1]), (⟨s.roCache, true, none, none, true⟩, true))
    | _, _ => F.coSimJointHandler msgLen d keys m0 m1 req st
  else F.coSimJointHandler msgLen d keys m0 m1 req st

private def coSimInv (msgLen : ℕ) (st : COSimState × Bool) : Prop :=
  (∀ e ∈ st.1.roCache, e.2.length = msgLen) ∧
  (∀ p, st.1.pend0 = some p → p.2.length = msgLen) ∧
  (∀ p, st.1.pend1 = some p → p.2.length = msgLen) ∧
  (∀ p0 p1, st.1.pend0 = some p0 → st.1.pend1 = some p1 → p0.1 ≠ p1.1) ∧
  (st.1.otUsed = false → st.1.pend0 = none ∧ st.1.pend1 = none ∧ st.1.otQueried = false) ∧
  (st.1.otQueried = st.2)

private theorem coSimROFresh_otUsed_eq {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROFresh msgLen w s) b).support) :
    s'.otUsed = s.otUsed := by
  simp only [coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure] at hrun
  supp_cases hrun
  rfl

private theorem coSimROQueryPend_otUsed_eq {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {c : Bool} {ct : List Bool} {p0 p1 : Option (List Bool × List Bool)}
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROQueryPend msgLen w s c ct p0 p1) b).support) :
    s'.otUsed = s.otUsed := by
  cases b <;>
    simp only [coSimROQueryPend, simQueryOT, coIdealOTHandler, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
      PMF.support_pure, Set.mem_singleton_iff] at hrun <;>
    cases hrun <;> rfl

private theorem coSimROStep_otUsed_eq {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROStep msgLen w s) b).support) :
    s'.otUsed = s.otUsed := by
  unfold coSimROStep at hrun
  cases hl : coLookup s.roCache w with
  | some ans =>
    simp only [hl, Option.elim_some, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hrun
    cases hrun; rfl
  | none =>
    rw [hl, Option.elim_none] at hrun
    split_ifs at hrun
    · cases hp0 : s.pend0 <;> simp only [hp0, Option.elim_none, Option.elim_some] at hrun
      · cases hp1 : s.pend1 <;> simp only [hp1, Option.elim_none, Option.elim_some] at hrun
        · exact coSimROFresh_otUsed_eq hrun
        · split_ifs at hrun
          · exact coSimROQueryPend_otUsed_eq hrun
          · exact coSimROFresh_otUsed_eq hrun
      · split_ifs at hrun
        · exact coSimROQueryPend_otUsed_eq hrun
        · cases hp1 : s.pend1 <;> simp only [hp1, Option.elim_none, Option.elim_some] at hrun
          · exact coSimROFresh_otUsed_eq hrun
          · split_ifs at hrun
            · exact coSimROQueryPend_otUsed_eq hrun
            · exact coSimROFresh_otUsed_eq hrun
    · exact coSimROFresh_otUsed_eq hrun

private theorem coSimROFresh_pend_pres (isZero : Bool) {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    {p : List Bool × List Bool}
    (hp : (if isZero then s.pend0 else s.pend1) = some p) (hne : w ≠ p.1)
    (hsome : (coLookup s.roCache p.1).isSome = true)
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROFresh msgLen w s) b).support) :
    ∃ p, (if isZero then s'.pend0 else s'.pend1) = some p ∧
      (coLookup s'.roCache p.1).isSome = true := by
  simp only [coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure] at hrun
  supp_cases hrun
  exact ⟨p, hp, by simpa [coLookup_cons, hne.symm] using hsome⟩

private theorem coSimROStep_pend_pres (isZero : Bool) {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    (hp : ∃ p, (if isZero then s.pend0 else s.pend1) = some p ∧
      (coLookup s.roCache p.1).isSome = true)
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROStep msgLen w s) b).support) :
    ∃ p, (if isZero then s'.pend0 else s'.pend1) = some p ∧
      (coLookup s'.roCache p.1).isSome = true := by
  rcases hp with ⟨p, hp0, hsome⟩
  unfold coSimROStep at hrun
  cases hl : coLookup s.roCache w with
  | some ans =>
    simp only [hl, Option.elim_some, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hrun
    cases hrun; exact ⟨p, hp0, hsome⟩
  | none =>
    have hne : w ≠ p.1 := by intro heq; subst heq; simp [hl] at hsome
    rw [hl, Option.elim_none] at hrun
    split_ifs at hrun
    · cases h0 : s.pend0 with
      | none =>
        have h1 : s.pend1 = some p := by cases isZero <;> simp_all
        simp only [h0, h1, Option.elim_none, Option.elim_some, beq_false_of_ne hne,
          Bool.false_eq_true, ↓reduceIte] at hrun
        exact coSimROFresh_pend_pres isZero hp0 hne hsome hrun
      | some p0 =>
        simp only [h0, Option.elim_some] at hrun
        split_ifs at hrun with heq0
        · cases b <;>
            simp only [coSimROQueryPend, simQueryOT, coIdealOTHandler, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
              Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
              PMF.support_pure, Set.mem_singleton_iff] at hrun <;>
            cases hrun <;>
            · cases isZero
              · exact ⟨p, hp0, by simpa [coLookup_cons, hne.symm] using hsome⟩
              · rw [h0] at hp0; cases hp0; exact absurd (beq_iff_eq.mp heq0) hne
        · cases hp1 : s.pend1 <;> simp only [hp1, Option.elim_none, Option.elim_some] at hrun
          · exact coSimROFresh_pend_pres isZero hp0 hne hsome hrun
          · split_ifs at hrun with heq1
            · cases b <;>
                simp only [coSimROQueryPend, simQueryOT, coIdealOTHandler,
                  ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
                  ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, Bool.false_eq_true,
                  ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.support_pure,
                  Set.mem_singleton_iff] at hrun <;>
                cases hrun <;>
                · cases isZero
                  · rw [hp1] at hp0; cases hp0; exact absurd (beq_iff_eq.mp heq1) hne
                  · exact ⟨p, by simpa [h0] using hp0,
                      by simpa [coLookup_cons, hne.symm] using hsome⟩
            · exact coSimROFresh_pend_pres isZero hp0 hne hsome hrun
    · exact coSimROFresh_pend_pres isZero hp0 hne hsome hrun

private theorem coSimJointHandler_bad_absorb (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (q : Bool × List Bool) (st : COSimState × Bool) (hb : coBad st.1)
    {x : List Bool × COSimState × Bool}
    (hx : x ∈ (F.coSimJointHandler msgLen d keys m0 m1 q st).support) :
    coBad x.2.1 := by
  rcases hb with ⟨hu, hdisj⟩
  unfold coSimJointHandler coSimStep at hx
  simp only [PMF.mem_support_map_iff] at hx
  rcases hx with ⟨⟨⟨r, s'⟩, b'⟩, hrun, heq⟩
  cases heq
  by_cases hq : q.1 = true
  · simp only [hq, ↓reduceIte] at hrun
    have hu' : s'.otUsed = true := (coSimROStep_otUsed_eq hrun).trans hu
    rcases hdisj with ⟨hp0, hp1, hoq⟩ | hp0 | hp1
    · unfold coSimROStep at hrun
      cases hl : coLookup st.1.roCache q.2 with
      | some ans =>
        simp only [hl, Option.elim_some, ProbOracleComp.runWith_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hrun
        cases hrun; exact ⟨hu, Or.inl ⟨hp0, hp1, hoq⟩⟩
      | none =>
        have hcond : (st.1.otUsed && !st.1.otQueried) = false := by simp [hu, hoq]
        simp only [hl, Option.elim_none, hcond, Bool.false_eq_true, ↓reduceIte, coSimROFresh,
          liftSampleBits, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          BitString.eval_sampleList, ProbOracleComp.runWith_pure] at hrun
        supp_cases hrun
        exact ⟨hu', Or.inl ⟨hp0, hp1, hoq⟩⟩
    · exact ⟨hu', Or.inr (Or.inl (coSimROStep_pend_pres true hp0 hrun))⟩
    · exact ⟨hu', Or.inr (Or.inr (coSimROStep_pend_pres false hp1 hrun))⟩
  · simp only [hq, Bool.false_eq_true, ↓reduceIte, coSimOTStep, hu, ↓reduceIte,
      ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff] at hrun
    cases hrun; exact ⟨hu, hdisj⟩

private def coMatchedInv (msgLen : ℕ) (m0 m1 : List Bool) (st : COSimState × Bool) : Prop :=
  coSimInv msgLen st ∧
  (∀ p v, st.1.pend0 = some p → coLookup st.1.roCache p.1 = some v →
    v = Cslib.BitString.listXor msgLen [p.2, m0]) ∧
  (∀ p v, st.1.pend1 = some p → coLookup st.1.roCache p.1 = some v →
    v = Cslib.BitString.listXor msgLen [p.2, m1])

private theorem coSimROFresh_inv {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    (hs : coSimInv msgLen (s, b))
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROFresh msgLen w s) b).support) :
    coSimInv msgLen (s', b') := by
  rcases hs with ⟨hrc, hp0, hp1, hne, hot, hoq⟩
  simp only [coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
    PMF.bind_map, Function.comp_def] at hrun
  supp_cases hrun with ⟨ans, hans, ⟨rfl, rfl⟩, rfl⟩
  refine ⟨fun e he => ?_, hp0, hp1, hne, hot, hoq⟩
  rcases List.mem_cons.mp he with rfl | he'
  · exact BitString.length_of_mem_support_uniformList hans
  · exact hrc e he'

private theorem coSimROQueryPend_inv {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {c : Bool} {ct : List Bool} (p0 p1 : Option (List Bool × List Bool))
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    (hrc : ∀ e ∈ s.roCache, e.2.length = msgLen)
    (hp0 : ∀ p, p0 = some p → p.2.length = msgLen)
    (hp1 : ∀ p, p1 = some p → p.2.length = msgLen)
    (hne : ∀ q0 q1, p0 = some q0 → p1 = some q1 → q0.1 ≠ q1.1)
    (hu : s.otUsed = true)
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROQueryPend msgLen w s c ct p0 p1) b).support) :
    coSimInv msgLen (s', b') := by
  cases b <;>
    simp only [coSimROQueryPend, simQueryOT, coIdealOTHandler, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
      PMF.support_pure, Set.mem_singleton_iff] at hrun <;>
    cases hrun <;>
    refine ⟨fun e he => ?_, hp0, hp1, hne, fun h => absurd h (by simp [hu]), rfl⟩ <;>
    (rcases List.mem_cons.mp he with rfl | he'
     · exact BitString.length_listXor _ _
     · exact hrc e he')

private theorem coSimROStep_inv {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    (hs : coSimInv msgLen (s, b))
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROStep msgLen w s) b).support) :
    coSimInv msgLen (s', b') := by
  rcases hs with ⟨hrc, hp0, hp1, hne, hot, hoq⟩
  unfold coSimROStep at hrun
  cases hl : coLookup s.roCache w with
  | some ans =>
    simp only [hl, Option.elim_some, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hrun
    cases hrun; exact ⟨hrc, hp0, hp1, hne, hot, hoq⟩
  | none =>
    rw [hl, Option.elim_none] at hrun
    split_ifs at hrun with hcond
    · have hu1 : s.otUsed = true := ((Bool.and_eq_true _ _).mp hcond).1
      cases h0 : s.pend0 with
      | none =>
        simp only [h0, Option.elim_none] at hrun
        cases h1 : s.pend1 with
        | none =>
          simp only [h1, Option.elim_none] at hrun
          exact coSimROFresh_inv ⟨hrc, hp0, hp1, hne, hot, hoq⟩ hrun
        | some p1 =>
          simp only [h1, Option.elim_some] at hrun
          split_ifs at hrun
          · exact coSimROQueryPend_inv none none hrc (by simp) (by simp) (by simp) hu1 hrun
          · exact coSimROFresh_inv ⟨hrc, hp0, hp1, hne, hot, hoq⟩ hrun
      | some p0 =>
        simp only [h0, Option.elim_some] at hrun
        split_ifs at hrun
        · exact coSimROQueryPend_inv none s.pend1 hrc (by simp) hp1 (by simp) hu1 hrun
        · cases h1 : s.pend1 with
          | none =>
            simp only [h1, Option.elim_none] at hrun
            exact coSimROFresh_inv ⟨hrc, hp0, hp1, hne, hot, hoq⟩ hrun
          | some p1 =>
            simp only [h1, Option.elim_some] at hrun
            split_ifs at hrun
            · exact coSimROQueryPend_inv (some p0) none hrc
                (fun p h => hp0 p (h0 ▸ h)) (by simp) (by simp) hu1 hrun
            · exact coSimROFresh_inv ⟨hrc, hp0, hp1, hne, hot, hoq⟩ hrun
    · exact coSimROFresh_inv ⟨hrc, hp0, hp1, hne, hot, hoq⟩ hrun

private theorem coSimOTStep_inv {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)} (ha : a ≠ 0)
    {w : List Bool} {s : COSimState} {m0 m1 : List Bool} {b : Bool}
    {r : List Bool} {s' : COSimState} {b' : Bool} (hs : coSimInv msgLen (s, b))
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (F.coSimOTStep msgLen d (F.coKeysOfExp d a) w s) b).support) :
    coSimInv msgLen (s', b') := by
  rcases hs with ⟨hrc, hp0, hp1, hne, hot, hoq⟩
  have hpend (choose1 : Bool) (kFresh eKnown : List Bool)
      (h : ((r, s'), b') ∈
        (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
          (coSimOTPend choose1 msgLen kFresh eKnown s) b).support) :
      coSimInv msgLen (s', b') := by
    cases b <;>
      simp only [coSimOTPend, simQueryOT, coIdealOTHandler, liftSampleBits,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
        Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map,
        PMF.bind_map, Function.comp_def] at h <;>
      · supp_cases h with ⟨ct, hct, ⟨rfl, rfl⟩, rfl⟩
        have hlen := BitString.length_of_mem_support_uniformList hct
        cases choose1 <;> exact ⟨hrc, by simp [hlen], by simp [hlen], by simp, by simp, rfl⟩
  unfold coSimOTStep at hrun
  split_ifs at hrun with hu his
  · simp only [ProbOracleComp.runWith_pure] at hrun
    supp_cases hrun
    exact ⟨hrc, hp0, hp1, hne, hot, hoq⟩
  · have huf : s.otUsed = false := Bool.eq_false_iff.mpr hu
    have hk_ne : F.smul (d, ofBits (F.coKeysOfExp d a).secretKey, w) ≠
        F.smul (d, ofBits (F.coKeysOfExp d a).secretKey,
          F.wordSub d w (F.coKeysOfExp d a).publicKey) := by
      simpa only [coKeysOfExp, encNat_apply, ofBits_bits] using
        F.coSenderKey_ne_of_ne_zero d ha his
    cases hl0 : coLookup s.roCache (F.smul (d, ofBits (F.coKeysOfExp d a).secretKey, w)) <;>
      cases hl1 : coLookup s.roCache (F.smul (d, ofBits (F.coKeysOfExp d a).secretKey,
        F.wordSub d w (F.coKeysOfExp d a).publicKey)) <;>
      simp only [hl0, hl1, Option.elim_none, Option.elim_some] at hrun
    · simp only [coSimOTFresh, liftSampleBits, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, BitString.eval_sampleList,
        ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def] at hrun
      supp_cases hrun with ⟨c0, h0, c1, h1, ⟨rfl, rfl⟩, rfl⟩
      have hlen0 := BitString.length_of_mem_support_uniformList h0
      have hlen1 := BitString.length_of_mem_support_uniformList h1
      exact ⟨hrc, by simp [hlen0], by simp [hlen1], by simp [hk_ne],
        by simp, hoq.symm.trans (hot huf).2.2 |>.symm⟩
    · exact hpend true _ _ hrun
    · exact hpend false _ _ hrun
    · cases b <;>
        simp only [coSimOTBothCached, simQueryOT, coIdealOTHandler, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure] at hrun <;>
        · supp_cases hrun
          exact ⟨hrc, by simp, by simp, by simp, by simp, rfl⟩
  · simp only [ProbOracleComp.runWith_pure] at hrun
    supp_cases hrun
    exact ⟨hrc, by simp, by simp, by simp, by simp, hoq⟩

private theorem coSimJointHandler_inv_preserve {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 : List Bool}
    (q : Bool × List Bool) (st : COSimState × Bool) (hst : coSimInv msgLen st)
    (ans : List Bool) (st' : COSimState × Bool)
    (hmem : (ans, st') ∈ (F.coSimJointHandler msgLen d (F.coKeysOfExp d a) m0 m1 q st).support) :
    coSimInv msgLen st' := by
  unfold coSimJointHandler coSimStep at hmem
  simp only [PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨⟨r, s'⟩, b'⟩, hrun, heq⟩
  cases heq
  by_cases hq : q.1 = true
  · simp only [hq, ↓reduceIte] at hrun
    exact coSimROStep_inv hst hrun
  · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hrun
    exact F.coSimOTStep_inv ha hst hrun

private theorem coSimJoint_fresh_pend_bad (isZero : Bool) {msgLen : ℕ} {d : F.Desc}
    {keys : COKeyPair} {m0 m1 : List Bool} {q : Bool × List Bool} {st : COSimState × Bool}
    (hq : q.1 = true) (hl : coLookup st.1.roCache q.2 = none)
    (hot : (st.1.otUsed && st.1.otQueried) = true) {p : List Bool × List Bool}
    (hp : (if isZero then st.1.pend0 else st.1.pend1) = some p) (heq : (q.2 == p.1) = true)
    {ans : List Bool} {st' : COSimState × Bool} (hb' : ¬coBad st'.1) :
    F.coSimJointHandler msgLen d keys m0 m1 q st (ans, st') = 0 := by
  refine (PMF.apply_eq_zero_iff _ _).mpr fun hmem => hb' ?_
  have hu : st.1.otUsed = true := ((Bool.and_eq_true _ _).mp hot).1
  have hoq : st.1.otQueried = true := ((Bool.and_eq_true _ _).mp hot).2
  have hcond : (st.1.otUsed && !st.1.otQueried) = false := by simp [hu, hoq]
  unfold coSimJointHandler coSimStep at hmem
  simp only [hq, ↓reduceIte, coSimROStep, hl, Option.elim_none, hcond, Bool.false_eq_true,
    ↓reduceIte, coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure] at hmem
  supp_cases hmem
  have hqp : p.1 = q.2 := (beq_iff_eq.mp heq).symm
  cases isZero
  · exact ⟨hu, Or.inr (Or.inr ⟨p, hp, by simp [coLookup_cons, hqp]⟩)⟩
  · exact ⟨hu, Or.inr (Or.inl ⟨p, hp, by simp [coLookup_cons, hqp]⟩)⟩

private theorem coSimJointHandler_agree_matched_ro {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} (w : List Bool) (st : COSimState × Bool)
    (ans : List Bool) (st' : COSimState × Bool) (hb' : ¬coBad st'.1) :
    F.coSimJointHandler msgLen d keys m0 m1 (true, w) st (ans, st') =
      F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st (ans, st') := by
  unfold coMatchedSimHandler
  simp only [↓reduceIte]
  cases hl : coLookup st.1.roCache w with
  | some v =>
    simp only [coSimJointHandler, coSimStep, ↓reduceIte, coSimROStep, hl, Option.elim_some,
      ProbOracleComp.runWith_pure, PMF.pure_map]
  | none =>
    by_cases hot : st.1.otUsed && st.1.otQueried
    · have hu : st.1.otUsed = true := ((Bool.and_eq_true _ _).mp hot).1
      simp only [hot, ↓reduceIte]
      have hpend1 (p0Opt : Option (List Bool × List Bool)) (hp0Eq : st.1.pend0 = p0Opt) :
          F.coSimJointHandler msgLen d keys m0 m1 (true, w) st (ans, st') =
            (match st.1.pend1 with
              | some p1 => if w == p1.1 then
                  PMF.pure (BitString.listXor msgLen [p1.2, m1],
                    (({ roCache := (w, BitString.listXor msgLen [p1.2, m1]) :: st.1.roCache,
                        otUsed := st.1.otUsed, pend0 := p0Opt, pend1 := st.1.pend1,
                        otQueried := st.1.otQueried } : COSimState), st.2))
                else F.coSimJointHandler msgLen d keys m0 m1 (true, w) st
              | none => F.coSimJointHandler msgLen d keys m0 m1 (true, w) st) (ans, st') := by
        cases h1 : st.1.pend1 with
        | none => rfl
        | some p1 =>
          by_cases heq1 : w == p1.1
          · rw [F.coSimJoint_fresh_pend_bad false rfl hl hot h1 heq1 hb', ← hp0Eq]
            simp only [heq1, ↓reduceIte]
            refine Eq.symm ((PMF.apply_eq_zero_iff _ _).mpr fun hmem => hb' ?_)
            simp only [PMF.mem_support_pure_iff] at hmem; cases hmem
            exact ⟨hu, Or.inr (Or.inr ⟨p1, rfl,
              by simp [coLookup_cons, (beq_iff_eq.mp heq1).symm]⟩)⟩
          · simp [heq1]
      cases h0 : st.1.pend0 with
      | some p0 =>
        by_cases heq0 : w == p0.1
        · rw [F.coSimJoint_fresh_pend_bad true rfl hl hot h0 heq0 hb']
          simp only [heq0, ↓reduceIte]
          refine Eq.symm ((PMF.apply_eq_zero_iff _ _).mpr fun hmem => hb' ?_)
          simp only [PMF.mem_support_pure_iff] at hmem; cases hmem
          exact ⟨hu, Or.inr (Or.inl ⟨p0, rfl,
            by simp [coLookup_cons, (beq_iff_eq.mp heq0).symm]⟩)⟩
        · simpa only [heq0, Bool.false_eq_true, ↓reduceIte] using hpend1 (some p0) h0
      | none =>
        dsimp only
        exact hpend1 none h0
    · simp [hot]

private theorem coSimJointHandler_agree_matched_ot {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} (w : List Bool) (st : COSimState × Bool)
    (ans : List Bool) (st' : COSimState × Bool) (hb' : ¬coBad st'.1) :
    F.coSimJointHandler msgLen d keys m0 m1 (false, w) st (ans, st') =
      F.coMatchedSimHandler msgLen d keys m0 m1 (false, w) st (ans, st') := by
  unfold coMatchedSimHandler
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hu : st.1.otUsed = false
  · by_cases his : F.isElem (d, w) = true
    · simp only [hu, his, Bool.not_false, and_self, ↓reduceIte]
      cases hl0 : coLookup st.1.roCache (F.smul (d, ofBits keys.secretKey, w)) with
      | none => rfl
      | some e0 =>
        cases hl1 : coLookup st.1.roCache
            (F.smul (d, ofBits keys.secretKey, F.wordSub d w keys.publicKey)) with
        | none => rfl
        | some e1 =>
          have hbad : coBad (⟨st.1.roCache, true, none, none, true⟩ : COSimState) :=
            ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          have h1 : F.coSimJointHandler msgLen d keys m0 m1 (false, w) st (ans, st') = 0 := by
            refine (PMF.apply_eq_zero_iff _ _).mpr fun hmem => hb' ?_
            unfold coSimJointHandler coSimStep coSimOTStep at hmem
            cases hb : st.2 <;>
              simp only [Bool.false_eq_true, ite_true, ite_false, hu, his, coSimOTBothCached,
                simQueryOT, coIdealOTHandler, hl0, hl1, Option.elim_some, hb,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbComp.eval_pure,
                PMF.pure_map, PMF.pure_bind, PMF.support_pure, Set.mem_singleton_iff] at hmem <;>
              · cases hmem; exact hbad
          have h2 : PMF.pure (coSimEncCt (BitString.listXor msgLen [e0, m0])
              (BitString.listXor msgLen [e1, m1]),
              (⟨st.1.roCache, true, none, none, true⟩, true)) (ans, st') = 0 := by
            refine (PMF.apply_eq_zero_iff _ _).mpr fun hmem => hb' ?_
            simp only [PMF.mem_support_pure_iff] at hmem; cases hmem; exact hbad
          rw [h1, h2]
    · have hisf : F.isElem (d, w) = false := Bool.eq_false_iff.mpr his
      simp [hu, hisf]
  · simp [hu]

private theorem coSimJointHandler_agree_matched {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} (q : Bool × List Bool) (st : COSimState × Bool)
    (ans : List Bool) (st' : COSimState × Bool) (hb' : ¬coBad st'.1) :
    F.coSimJointHandler msgLen d keys m0 m1 q st (ans, st') =
      F.coMatchedSimHandler msgLen d keys m0 m1 q st (ans, st') := by
  rcases q with ⟨b, w⟩
  cases b
  · exact F.coSimJointHandler_agree_matched_ot w st ans st' hb'
  · exact F.coSimJointHandler_agree_matched_ro w st ans st' hb'

private theorem closeTo_coSimJoint_coMatchedSim (msgLen : ℕ) (d : F.Desc)
    {a : ZMod (F.order d)} (ha : a ≠ 0) (m0 m1 : List Bool) (prog : FunctionOracleComp Bool Bool) :
    CloseTo
      (ProbOracleComp.runWith (F.coSimJointHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog (⟨[], false, none, none, false⟩, false))
      (ProbOracleComp.runWith (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog (⟨[], false, none, none, false⟩, false))
      ((ProbOracleComp.runWith (F.coSimJointHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog (⟨[], false, none, none, false⟩, false)).toOuterMeasure {x | coBad x.2.1}) := by
  refine ProbOracleComp.closeTo_runWith_of_untilBad_inv
    (F.coSimJointHandler msgLen d (F.coKeysOfExp d a) m0 m1)
    (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1)
    (coSimInv msgLen) (fun st => coBad st.1) ?_ ?_ ?_ prog ?_ ?_
  · intro q st hst _ ans st' hmem _
    exact F.coSimJointHandler_inv_preserve ha q st hst ans st' hmem
  · intro q st hb x hx
    exact F.coSimJointHandler_bad_absorb msgLen d (F.coKeysOfExp d a) m0 m1 q st hb hx
  · intro q st _ _ ans st' hb'
    exact F.coSimJointHandler_agree_matched q st ans st' hb'
  · exact ⟨by simp, by simp, by simp, by simp, by simp, rfl⟩
  · simp [coBad]

private noncomputable def coSimTable (msgLen : ℕ) (m0 m1 : List Bool) (s : COSimState) :
    List Bool → Option (List Bool) :=
  let t0 := s.pend0.elim (coLookup s.roCache) fun p =>
    Function.update (coLookup s.roCache) p.1 (some (Cslib.BitString.listXor msgLen [p.2, m0]))
  s.pend1.elim t0 fun p =>
    Function.update t0 p.1 (some (Cslib.BitString.listXor msgLen [p.2, m1]))

private theorem coSimTable_of_mem_roCache {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    (hm0 : ∀ p v, s.pend0 = some p → coLookup s.roCache p.1 = some v →
      v = Cslib.BitString.listXor msgLen [p.2, m0])
    (hm1 : ∀ p v, s.pend1 = some p → coLookup s.roCache p.1 = some v →
      v = Cslib.BitString.listXor msgLen [p.2, m1])
    {w ans : List Bool} (hl : coLookup s.roCache w = some ans) :
    coSimTable msgLen m0 m1 s w = some ans := by
  unfold coSimTable
  cases h0 : s.pend0 <;> cases h1 : s.pend1 <;> simp only [Option.elim_none, Option.elim_some]
  · exact hl
  · rename_i p1
    by_cases hw : w = p1.1
    · subst hw; rw [Function.update_self, ← hm1 p1 ans h1 hl]
    · rw [Function.update_of_ne hw, hl]
  · rename_i p0
    by_cases hw : w = p0.1
    · subst hw; rw [Function.update_self, ← hm0 p0 ans h0 hl]
    · rw [Function.update_of_ne hw, hl]
  · rename_i p0 p1
    by_cases hw1 : w = p1.1
    · subst hw1; rw [Function.update_self, ← hm1 p1 ans h1 hl]
    · rw [Function.update_of_ne hw1]
      by_cases hw0 : w = p0.1
      · subst hw0; rw [Function.update_self, ← hm0 p0 ans h0 hl]
      · rw [Function.update_of_ne hw0, hl]

private theorem coSimTable_cons_pend0 {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {p0 : List Bool × List Bool} (h0 : s.pend0 = some p0)
    (hne : ∀ p1, s.pend1 = some p1 → p0.1 ≠ p1.1) {w : List Bool} (heq : w = p0.1) :
    coSimTable msgLen m0 m1 s w = some (Cslib.BitString.listXor msgLen [p0.2, m0]) := by
  subst heq
  unfold coSimTable
  rw [h0, Option.elim_some]
  cases h1 : s.pend1 with
  | none => simp
  | some p1 => simp [hne p1 h1]

private theorem coSimTable_cons_pend1 {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {p1 : List Bool × List Bool} (h1 : s.pend1 = some p1) {w : List Bool} (heq : w = p1.1) :
    coSimTable msgLen m0 m1 s w = some (Cslib.BitString.listXor msgLen [p1.2, m1]) := by
  subst heq
  unfold coSimTable
  rw [h1, Option.elim_some]
  simp

private theorem coSimTable_cons_none {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {w : List Bool} (hl : coLookup s.roCache w = none)
    (h0 : ∀ p0, s.pend0 = some p0 → w ≠ p0.1) (h1 : ∀ p1, s.pend1 = some p1 → w ≠ p1.1) :
    coSimTable msgLen m0 m1 s w = none := by
  unfold coSimTable
  cases hp0 : s.pend0 <;> cases hp1 : s.pend1 <;> simp only [Option.elim_none, Option.elim_some]
  · exact hl
  · have := h1 _ hp1
    update_simp
    exact hl
  · have := h0 _ hp0
    update_simp
    exact hl
  · have := h0 _ hp0
    have := h1 _ hp1
    update_simp
    exact hl

private theorem coSimTable_cons_update {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {w ans : List Bool} (u : Bool)
    (h0 : ∀ p0, s.pend0 = some p0 → w ≠ p0.1) (h1 : ∀ p1, s.pend1 = some p1 → w ≠ p1.1) :
    coSimTable msgLen m0 m1 ⟨(w, ans) :: s.roCache, u, s.pend0, s.pend1, s.otQueried⟩ =
      Function.update (coSimTable msgLen m0 m1 s) w (some ans) := by
  unfold coSimTable
  dsimp only
  rw [coLookup_cons]
  cases hp0 : s.pend0 <;> cases hp1 : s.pend1 <;> simp only [Option.elim_none, Option.elim_some]
  · exact Function.update_comm (h1 _ hp1) _ _ _
  · exact Function.update_comm (h0 _ hp0) _ _ _
  · rw [Function.update_comm (h0 _ hp0), Function.update_comm (h1 _ hp1)]

private theorem coSimTable_clear_pend0 {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {p0 : List Bool × List Bool} (h0 : s.pend0 = some p0)
    (_hne : ∀ p1, s.pend1 = some p1 → p0.1 ≠ p1.1) (u q' : Bool) :
    coSimTable msgLen m0 m1
        ⟨(p0.1, Cslib.BitString.listXor msgLen [p0.2, m0]) :: s.roCache, u, none, s.pend1, q'⟩ =
      coSimTable msgLen m0 m1 s := by
  unfold coSimTable
  dsimp only [Option.elim_none]
  rw [h0, Option.elim_some, coLookup_cons]

private theorem coSimTable_clear_pend1 {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {p1 : List Bool × List Bool} (h1 : s.pend1 = some p1)
    (hne : ∀ p0, s.pend0 = some p0 → p0.1 ≠ p1.1) (u q' : Bool) :
    coSimTable msgLen m0 m1
        ⟨(p1.1, Cslib.BitString.listXor msgLen [p1.2, m1]) :: s.roCache, u, s.pend0, none, q'⟩ =
      coSimTable msgLen m0 m1 s := by
  unfold coSimTable
  dsimp only [Option.elim_none]
  rw [h1, Option.elim_some, coLookup_cons]
  cases hp0 : s.pend0 with
  | none => rfl
  | some p0 => simp [Function.update_comm (hne p0 hp0)]

private theorem coSimTable_eq_of_eq_roCache {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {p0 : List Bool × List Bool} (h0 : s.pend0 = some p0)
    (_hne : ∀ p1, s.pend1 = some p1 → p0.1 ≠ p1.1) (u q' : Bool) :
    coSimTable msgLen m0 m1
        ⟨(p0.1, Cslib.BitString.listXor msgLen [p0.2, m0]) :: s.roCache,
          u, s.pend0, s.pend1, q'⟩ =
      coSimTable msgLen m0 m1 s := by
  unfold coSimTable
  dsimp only
  rw [h0, Option.elim_some, coLookup_cons, Function.update_idem]
  cases hp1 : s.pend1 with
  | none => rfl
  | some p1 => simp

private theorem coSimTable_eq_of_eq_roCache1 {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {p1 : List Bool × List Bool} (h1 : s.pend1 = some p1)
    (hne : ∀ p0, s.pend0 = some p0 → p0.1 ≠ p1.1) (u q' : Bool) :
    coSimTable msgLen m0 m1
        ⟨(p1.1, Cslib.BitString.listXor msgLen [p1.2, m1]) :: s.roCache,
          u, s.pend0, s.pend1, q'⟩ =
      coSimTable msgLen m0 m1 s := by
  unfold coSimTable
  dsimp only
  rw [h1, Option.elim_some, coLookup_cons]
  cases hp0 : s.pend0 with
  | none => simp [Function.update_idem]
  | some p0 => simp [Function.update_comm (hne p0 hp0), Function.update_idem]

private theorem coMatchedInv_cons_roFresh {msgLen : ℕ} {m0 m1 w ans : List Bool}
    {s : COSimState} {b : Bool} (hst : coMatchedInv msgLen m0 m1 (s, b))
    (hans : ans.length = msgLen)
    (hne0 : ∀ p0, s.pend0 = some p0 → w ≠ p0.1)
    (hne1 : ∀ p1, s.pend1 = some p1 → w ≠ p1.1) :
    coMatchedInv msgLen m0 m1
      (⟨(w, ans) :: s.roCache, s.otUsed, s.pend0, s.pend1, s.otQueried⟩, b) := by
  rcases hst with ⟨⟨hrc, hp0, hp1, hne, hot, hoq⟩, hm0, hm1⟩
  refine ⟨⟨fun e he => ?_, hp0, hp1, hne, hot, hoq⟩, ?_, ?_⟩
  · rcases List.mem_cons.mp he with rfl | he'
    · exact hans
    · exact hrc e he'
  · intro p v hp hv
    rw [coLookup_cons, Function.update_of_ne (hne0 p hp).symm] at hv
    exact hm0 p v hp hv
  · intro p v hp hv
    rw [coLookup_cons, Function.update_of_ne (hne1 p hp).symm] at hv
    exact hm1 p v hp hv

private theorem coSimJointHandler_roFresh_mem {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 w : List Bool} {s : COSimState} {b : Bool}
    (hl : coLookup s.roCache w = none)
    (hnot : (s.otUsed && !s.otQueried) = false ∨
      ((∀ p0, s.pend0 = some p0 → w ≠ p0.1) ∧ (∀ p1, s.pend1 = some p1 → w ≠ p1.1)))
    {ans : List Bool} {st' : COSimState × Bool}
    (hmem : (ans, st') ∈ (F.coSimJointHandler msgLen d keys m0 m1 (true, w) (s, b)).support) :
    st' = (⟨(w, ans) :: s.roCache, s.otUsed, s.pend0, s.pend1, s.otQueried⟩, b) ∧
      ans.length = msgLen := by
  unfold coSimJointHandler coSimStep coSimROStep at hmem
  simp only [↓reduceIte, hl, Option.elim_none, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨⟨r, s'⟩, b'⟩, hr, he⟩; cases he
  have hfresh : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROFresh msgLen w s) b).support := by
    rcases hnot with hfalse | ⟨hne0, hne1⟩
    · simpa [hfalse] using hr
    · by_cases hcond : s.otUsed && !s.otQueried
      · simp only [hcond, ↓reduceIte] at hr
        cases h0 : s.pend0 <;> cases h1 : s.pend1 <;>
          simp only [h0, h1, Option.elim_none, Option.elim_some] at hr
        · exact hr
        · simpa [beq_false_of_ne (hne1 _ h1)] using hr
        · simpa [beq_false_of_ne (hne0 _ h0)] using hr
        · simpa [beq_false_of_ne (hne0 _ h0), beq_false_of_ne (hne1 _ h1)] using hr
      · simpa [hcond] using hr
  simp only [coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
    PMF.bind_map, Function.comp_def] at hfresh
  supp_cases hfresh with ⟨y, hy, ⟨rfl, rfl⟩, rfl⟩
  exact ⟨rfl, BitString.length_of_mem_support_uniformList hy⟩

private theorem coMatchedInv_cons_pend (isZero : Bool) {msgLen : ℕ} {m0 m1 : List Bool}
    {s : COSimState} {b : Bool} {p : List Bool × List Bool}
    (hst : coMatchedInv msgLen m0 m1 (s, b)) (hu : s.otUsed = true)
    (hp : (if isZero then s.pend0 else s.pend1) = some p) :
    coMatchedInv msgLen m0 m1
      (⟨(p.1, BitString.listXor msgLen [p.2, if isZero then m0 else m1]) :: s.roCache,
        s.otUsed, s.pend0, s.pend1, s.otQueried⟩, b) := by
  rcases hst with ⟨⟨hrc, hp0, hp1, hne, hot, hoq⟩, hm0, hm1⟩
  have hrc' : ∀ e ∈ (p.1, BitString.listXor msgLen [p.2, if isZero then m0 else m1]) :: s.roCache,
      e.2.length = msgLen := fun e he =>
    (List.mem_cons.mp he).elim (fun h => h ▸ BitString.length_listXor _ _) (hrc e)
  refine ⟨⟨hrc', hp0, hp1, hne, fun h => absurd h (by simp [hu]), hoq⟩, ?_, ?_⟩
  · intro q v hq hv
    cases isZero <;> simp only [↓reduceIte, Bool.false_eq_true] at hp hv ⊢
    · rw [coLookup_cons, Function.update_of_ne (hne q p hq hp)] at hv
      exact hm0 q v hq hv
    · rw [hp] at hq
      cases hq
      rw [coLookup_cons, Function.update_self] at hv
      cases hv
      rfl
  · intro q v hq hv
    cases isZero <;> simp only [↓reduceIte, Bool.false_eq_true] at hp hv ⊢
    · rw [hp] at hq
      cases hq
      rw [coLookup_cons, Function.update_self] at hv
      cases hv
      rfl
    · rw [coLookup_cons, Function.update_of_ne (hne p q hp hq).symm] at hv
      exact hm1 q v hq hv

private theorem coMatchedSimHandler_inv_preserve_ro_queried {msgLen : ℕ} {d : F.Desc}
    {keys : COKeyPair} {m0 m1 w : List Bool} {st : COSimState × Bool}
    (hst : coMatchedInv msgLen m0 m1 st) (hl : coLookup st.1.roCache w = none)
    (hcond : (st.1.otUsed && st.1.otQueried) = true)
    {ans : List Bool} {st' : COSimState × Bool}
    (hmem : (ans, st') ∈ (F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st).support) :
    coMatchedInv msgLen m0 m1 st' := by
  rcases st with ⟨s, b⟩
  have hu : s.otUsed = true := ((Bool.and_eq_true _ _).mp hcond).1
  have hoq1 : s.otQueried = true := ((Bool.and_eq_true _ _).mp hcond).2
  have hnot : (s.otUsed && !s.otQueried) = false := by simp [hu, hoq1]
  unfold coMatchedSimHandler at hmem
  simp only [↓reduceIte, hl, hcond] at hmem
  by_cases hhit0 : ∃ p0, s.pend0 = some p0 ∧ w = p0.1
  · rcases hhit0 with ⟨p0, h0, rfl⟩
    simp only [h0, beq_self_eq_true, ↓reduceIte] at hmem
    supp_cases hmem
    simpa [h0] using coMatchedInv_cons_pend true hst hu h0
  · have hne0 : ∀ p0, s.pend0 = some p0 → w ≠ p0.1 := fun p0 h0 hw => hhit0 ⟨p0, h0, hw⟩
    have hmem1 : (ans, st') ∈ (match s.pend1 with
        | some p1 => if w == p1.1 then PMF.pure (BitString.listXor msgLen [p1.2, m1],
            ((⟨(w, BitString.listXor msgLen [p1.2, m1]) :: s.roCache,
              s.otUsed, s.pend0, s.pend1, s.otQueried⟩ : COSimState), b))
          else F.coSimJointHandler msgLen d keys m0 m1 (true, w) (s, b)
        | none => F.coSimJointHandler msgLen d keys m0 m1 (true, w) (s, b)).support := by
      cases h0 : s.pend0 <;> simp only [h0] at hmem
      · exact hmem
      · simpa [beq_false_of_ne (hne0 _ h0)] using hmem
    by_cases hhit1 : ∃ p1, s.pend1 = some p1 ∧ w = p1.1
    · rcases hhit1 with ⟨p1, h1, rfl⟩
      simp only [h1, beq_self_eq_true, ↓reduceIte] at hmem1
      supp_cases hmem1
      simpa [h1] using coMatchedInv_cons_pend false hst hu h1
    · have hne1 : ∀ p1, s.pend1 = some p1 → w ≠ p1.1 := fun p1 h1 hw => hhit1 ⟨p1, h1, hw⟩
      have hmem2 : (ans, st') ∈
          (F.coSimJointHandler msgLen d keys m0 m1 (true, w) (s, b)).support := by
        cases h1 : s.pend1 <;> simp only [h1] at hmem1
        · exact hmem1
        · simpa [beq_false_of_ne (hne1 _ h1)] using hmem1
      rcases F.coSimJointHandler_roFresh_mem hl (Or.inl hnot) hmem2 with ⟨rfl, hans⟩
      exact coMatchedInv_cons_roFresh hst hans hne0 hne1

private theorem coSimROStep_eq_queryPend_of_hit (isZero : Bool) {msgLen : ℕ} {s : COSimState}
    {p : List Bool × List Bool} (hl : coLookup s.roCache p.1 = none)
    (hu : s.otUsed = true) (hoq : s.otQueried = false)
    (hp : (if isZero then s.pend0 else s.pend1) = some p)
    (hne0 : isZero = false → ∀ p0, s.pend0 = some p0 → p.1 ≠ p0.1) :
    coSimROStep msgLen p.1 s =
      coSimROQueryPend msgLen p.1 s (!isZero) p.2
        (if isZero then none else s.pend0) (if isZero then s.pend1 else none) := by
  unfold coSimROStep
  simp only [hl, Option.elim_none, hu, hoq, Bool.not_false, Bool.and_self, ↓reduceIte]
  cases isZero <;> simp only [↓reduceIte, Bool.false_eq_true] at hp hne0 ⊢
  · cases h0 : s.pend0 with
    | none => simp [hp]
    | some p0 => simp [hp, hne0 trivial p0 h0]
  · simp [hp]

private theorem coMatchedSimHandler_inv_preserve_ro_unqueried {msgLen : ℕ} {d : F.Desc}
    {keys : COKeyPair} {m0 m1 w : List Bool} {st : COSimState × Bool}
    (hst : coMatchedInv msgLen m0 m1 st) (hl : coLookup st.1.roCache w = none)
    (hcond : (st.1.otUsed && st.1.otQueried) = false)
    {ans : List Bool} {st' : COSimState × Bool}
    (hmem : (ans, st') ∈ (F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st).support) :
    coMatchedInv msgLen m0 m1 st' := by
  have hmem' : (ans, st') ∈ (F.coSimJointHandler msgLen d keys m0 m1 (true, w) st).support := by
    unfold coMatchedSimHandler at hmem
    simpa [hl, hcond] using hmem
  rcases st with ⟨s, b⟩
  rcases hst with ⟨hsim, hm0, hm1⟩
  have hsinv : coSimInv msgLen st' := by
    unfold coSimJointHandler coSimStep at hmem'
    simp only [↓reduceIte] at hmem'
    supp_cases hmem' with ⟨⟨⟨r, s'⟩, b'⟩, hx, _, rfl⟩
    exact coSimROStep_inv hsim hx
  have hpend_case (isZero : Bool) {p : List Bool × List Bool}
      (hp : (if isZero then s.pend0 else s.pend1) = some p) (hw : w = p.1)
      (hne0 : isZero = false → ∀ p0, s.pend0 = some p0 → p.1 ≠ p0.1) :
      coMatchedInv msgLen m0 m1 st' := by
    subst hw
    have hu : s.otUsed = true := by
      by_contra hnu
      obtain ⟨hn0, hn1, _⟩ := hsim.2.2.2.2.1 (Bool.eq_false_iff.mpr hnu)
      cases isZero <;> simp_all
    have hoq0 : s.otQueried = false := by simpa [hu] using hcond
    have hstep := coSimROStep_eq_queryPend_of_hit isZero (msgLen := msgLen) hl hu hoq0 hp hne0
    unfold coSimJointHandler coSimStep at hmem'
    simp only [↓reduceIte, hstep] at hmem'
    cases b <;>
      simp only [coSimROQueryPend, simQueryOT, coIdealOTHandler, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        Bool.false_eq_true, ite_true, ite_false, ProbComp.eval_pure] at hmem' <;>
      · supp_cases hmem'
        cases isZero <;> simp only [↓reduceIte, Bool.false_eq_true] at hp
        · refine ⟨hsinv, fun q v hq hv => ?_, by simp⟩
          rw [coLookup_cons, Function.update_of_ne (hsim.2.2.2.1 q p hq hp)] at hv
          exact hm0 q v hq hv
        · refine ⟨hsinv, by simp, fun q v hq hv => ?_⟩
          rw [coLookup_cons, Function.update_of_ne (hsim.2.2.2.1 p q hp hq).symm] at hv
          exact hm1 q v hq hv
  by_cases hhit0 : ∃ p0, s.pend0 = some p0 ∧ w = p0.1
  · rcases hhit0 with ⟨p0, h0, hw⟩
    exact hpend_case true h0 hw fun h => by cases h
  · have hne0 : ∀ p0, s.pend0 = some p0 → w ≠ p0.1 := fun p0 h0 hw => hhit0 ⟨p0, h0, hw⟩
    by_cases hhit1 : ∃ p1, s.pend1 = some p1 ∧ w = p1.1
    · rcases hhit1 with ⟨p1, h1, hw⟩
      exact hpend_case false h1 hw fun _ p0 h0 => hw ▸ hne0 p0 h0
    · have hne1 : ∀ p1, s.pend1 = some p1 → w ≠ p1.1 := fun p1 h1 hw => hhit1 ⟨p1, h1, hw⟩
      rcases F.coSimJointHandler_roFresh_mem hl (Or.inr ⟨hne0, hne1⟩) hmem' with ⟨rfl, hans⟩
      exact coMatchedInv_cons_roFresh ⟨hsim, hm0, hm1⟩ hans hne0 hne1

private theorem coMatchedSimHandler_inv_preserve_ro {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} {w : List Bool} {st : COSimState × Bool}
    (hst : coMatchedInv msgLen m0 m1 st) {ans : List Bool} {st' : COSimState × Bool}
    (hmem : (ans, st') ∈ (F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st).support) :
    coMatchedInv msgLen m0 m1 st' := by
  cases hl : coLookup st.1.roCache w with
  | some v =>
    unfold coMatchedSimHandler at hmem
    simp only [↓reduceIte, hl, PMF.mem_support_pure_iff] at hmem
    cases hmem; exact hst
  | none =>
    by_cases hcond : st.1.otUsed && st.1.otQueried
    · exact F.coMatchedSimHandler_inv_preserve_ro_queried hst hl hcond hmem
    · exact F.coMatchedSimHandler_inv_preserve_ro_unqueried hst hl
        (Bool.eq_false_iff.mpr hcond) hmem

private theorem coMatchedSimHandler_inv_preserve_ot_active {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w : List Bool} {s : COSimState} {b : Bool}
    (hst : coMatchedInv msgLen m0 m1 (s, b)) (hu : s.otUsed = false) (his : F.isElem (d, w) = true)
    {ans : List Bool} {st' : COSimState × Bool}
    (hmem : (ans, st') ∈
      (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) (s, b)).support) :
    coMatchedInv msgLen m0 m1 st' := by
  rcases hst with ⟨hinv, _, _⟩
  have hcond : (!s.otUsed ∧ F.isElem (d, w)) := ⟨by simp [hu], his⟩
  have hpend_inv (choose1 : Bool) (kFresh eKnown : List Bool)
      (hinv' : coSimInv msgLen st') (hk : coLookup s.roCache kFresh = none)
      (hm : (ans, st') ∈ ((ProbOracleComp.runWith
        (fun q b => ProbComp.eval (coIdealOTHandler m0 m1 q b))
        (coSimOTPend choose1 msgLen kFresh eKnown s) b).map
        fun ⟨⟨r, s'⟩, b'⟩ => (r, (s', b'))).support) :
      coMatchedInv msgLen m0 m1 st' := by
    cases b <;>
      simp only [coSimOTPend, simQueryOT, coIdealOTHandler, liftSampleBits,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
        Bool.false_eq_true, ite_true, ite_false, ProbComp.eval_pure] at hm <;>
      · supp_cases hm
        cases choose1
        · exact ⟨hinv', by simp, fun p v hp hv => by cases hp; simp [hk] at hv⟩
        · exact ⟨hinv', fun p v hp hv => by cases hp; simp [hk] at hv, by simp⟩
  unfold coMatchedSimHandler at hmem
  simp only [Bool.false_eq_true, ↓reduceIte, hcond, and_self] at hmem
  cases hl0 : coLookup s.roCache (F.smul (d, ofBits (F.coKeysOfExp d a).secretKey, w)) <;>
    cases hl1 : coLookup s.roCache (F.smul (d, ofBits (F.coKeysOfExp d a).secretKey,
      F.wordSub d w (F.coKeysOfExp d a).publicKey)) <;>
    simp only [hl0, hl1] at hmem
  · have hinv' := F.coSimJointHandler_inv_preserve ha (false, w) (s, b) hinv ans st' hmem
    unfold coSimJointHandler coSimStep coSimOTStep at hmem
    simp only [Bool.false_eq_true, ↓reduceIte, hu, his, hl0, hl1, Option.elim_none,
      coSimOTFresh, liftSampleBits, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      BitString.eval_sampleList, ProbOracleComp.runWith_pure] at hmem
    supp_cases hmem
    exact ⟨hinv', fun p v hp hv => by cases hp; simp [hl0] at hv,
      fun p v hp hv => by cases hp; simp [hl1] at hv⟩
  · have hinv' := F.coSimJointHandler_inv_preserve ha (false, w) (s, b) hinv ans st' hmem
    unfold coSimJointHandler coSimStep coSimOTStep at hmem
    simp only [Bool.false_eq_true, ↓reduceIte, hu, his, hl0, hl1, Option.elim_none,
      Option.elim_some] at hmem
    exact hpend_inv true _ _ hinv' hl0 hmem
  · have hinv' := F.coSimJointHandler_inv_preserve ha (false, w) (s, b) hinv ans st' hmem
    unfold coSimJointHandler coSimStep coSimOTStep at hmem
    simp only [Bool.false_eq_true, ↓reduceIte, hu, his, hl0, hl1, Option.elim_none,
      Option.elim_some] at hmem
    exact hpend_inv false _ _ hinv' hl1 hmem
  · supp_cases hmem
    exact ⟨⟨hinv.1, by simp, by simp, by simp, by simp, rfl⟩, by simp, by simp⟩

private theorem coMatchedSimHandler_inv_preserve_ot {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w : List Bool} {st : COSimState × Bool}
    (hst : coMatchedInv msgLen m0 m1 st) {ans : List Bool} {st' : COSimState × Bool}
    (hmem : (ans, st') ∈
      (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st).support) :
    coMatchedInv msgLen m0 m1 st' := by
  by_cases hu : st.1.otUsed
  · have hcond : ¬(!st.1.otUsed ∧ F.isElem (d, w)) := by simp [hu]
    unfold coMatchedSimHandler at hmem
    simp only [Bool.false_eq_true, Bool.not_true, false_and, ite_false, coSimJointHandler,
      coSimStep, coSimOTStep, hu, ite_true, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.mem_support_pure_iff] at hmem
    cases hmem; exact hst
  · have huf : st.1.otUsed = false := Bool.eq_false_iff.mpr hu
    by_cases his : F.isElem (d, w) = true
    · rcases st with ⟨s, b⟩
      exact F.coMatchedSimHandler_inv_preserve_ot_active ha hst huf his hmem
    · have hisf : F.isElem (d, w) = false := Bool.eq_false_iff.mpr his
      unfold coMatchedSimHandler at hmem
      simp only [Bool.false_eq_true, huf, hisf, Bool.not_false, and_false, ite_false,
        coSimJointHandler, coSimStep, coSimOTStep, ProbOracleComp.runWith_pure, PMF.pure_map,
        PMF.mem_support_pure_iff] at hmem
      cases hmem
      let hs' : COSimState := ⟨st.1.roCache, true, none, none, st.1.otQueried⟩
      exact ⟨F.coSimJointHandler_inv_preserve (m0 := m0) (m1 := m1) ha (false, w) st hst.1 []
        (hs', st.2) (by
          unfold coSimJointHandler coSimStep coSimOTStep
          simp [hs', huf, hisf, PMF.pure_map]), by simp, by simp⟩

private noncomputable def coCollapse (msgLen : ℕ) (m0 m1 : List Bool) (st : COSimState × Bool) :
    COFnState :=
  (coSimTable msgLen m0 m1 st.1, st.1.otUsed)

private theorem coSimJointHandler_roFresh_collapse {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 w : List Bool} {st : COSimState × Bool}
    (hl : coLookup st.1.roCache w = none)
    (hne0 : ∀ p0, st.1.pend0 = some p0 → w ≠ p0.1)
    (hne1 : ∀ p1, st.1.pend1 = some p1 → w ≠ p1.1) :
    (F.coSimJointHandler msgLen d keys m0 m1 (true, w) st).map
        (fun (r, s') => (r, coCollapse msgLen m0 m1 s')) =
      (coFnLazyStep msgLen w (coSimTable msgLen m0 m1 st.1)).map
        fun p => (p.1, (p.2, st.1.otUsed)) := by
  rw [coFnLazyStep, coSimTable_cons_none hl hne0 hne1]
  unfold coSimJointHandler coSimStep coSimROStep coCollapse
  simp only [↓reduceIte, hl, Option.elim_none]
  by_cases hcond : st.1.otUsed && !st.1.otQueried
  · simp only [hcond, ↓reduceIte]
    cases h0 : st.1.pend0 <;> cases h1 : st.1.pend1 <;>
      simp only [Option.elim_none, Option.elim_some]
    · simp only [coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
        PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def]
      refine congrArg ((BitString.uniformList msgLen).bind ·) (funext fun ans => ?_)
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext (coSimTable_cons_update _ hne0 hne1) rfl))
    · simp only [beq_false_of_ne (hne1 _ h1), Bool.false_eq_true, ↓reduceIte, coSimROFresh,
        liftSampleBits, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        BitString.eval_sampleList, ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_bind,
        PMF.pure_map, PMF.map_comp, Function.comp_def]
      refine congrArg ((BitString.uniformList msgLen).bind ·) (funext fun ans => ?_)
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext (coSimTable_cons_update _ hne0 hne1) rfl))
    · simp only [beq_false_of_ne (hne0 _ h0), Bool.false_eq_true, ↓reduceIte, coSimROFresh,
        liftSampleBits, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        BitString.eval_sampleList, ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_bind,
        PMF.pure_map, PMF.map_comp, Function.comp_def]
      refine congrArg ((BitString.uniformList msgLen).bind ·) (funext fun ans => ?_)
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext (coSimTable_cons_update _ hne0 hne1) rfl))
    · simp only [beq_false_of_ne (hne0 _ h0), beq_false_of_ne (hne1 _ h1), Bool.false_eq_true,
        ↓reduceIte, coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
        PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def]
      refine congrArg ((BitString.uniformList msgLen).bind ·) (funext fun ans => ?_)
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext (coSimTable_cons_update _ hne0 hne1) rfl))
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, coSimROFresh, liftSampleBits,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
      ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.map_comp,
      Function.comp_def]
    refine congrArg ((BitString.uniformList msgLen).bind ·) (funext fun ans => ?_)
    exact congrArg PMF.pure (Prod.ext rfl (Prod.ext (coSimTable_cons_update _ hne0 hne1) rfl))

private theorem coMatchedSimHandler_step_ro_queried {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 w : List Bool} {st : COSimState × Bool} (hst : coMatchedInv msgLen m0 m1 st)
    (hl : coLookup st.1.roCache w = none) (hcond : (st.1.otUsed && st.1.otQueried) = true) :
    (F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st).map
        (fun (r, s') => (r, coCollapse msgLen m0 m1 s')) =
      (coFnLazyStep msgLen w (coSimTable msgLen m0 m1 st.1)).map
        fun p => (p.1, (p.2, st.1.otUsed)) := by
  rcases hst with ⟨⟨_, _, _, hne, _, _⟩, _, _⟩
  unfold coMatchedSimHandler; simp only [↓reduceIte, hl, hcond]
  by_cases hhit0 : ∃ p0, st.1.pend0 = some p0 ∧ w = p0.1
  · rcases hhit0 with ⟨p0, h0, rfl⟩
    have ht : coSimTable msgLen m0 m1
        ⟨(p0.1, BitString.listXor msgLen [p0.2, m0]) :: st.1.roCache,
          st.1.otUsed, some p0, st.1.pend1, st.1.otQueried⟩ =
        coSimTable msgLen m0 m1 st.1 := by
      simpa [h0] using coSimTable_eq_of_eq_roCache h0 (fun p1 h1 => hne p0 p1 h0 h1)
        st.1.otUsed st.1.otQueried
    simp only [h0, beq_self_eq_true, ↓reduceIte, PMF.pure_map, coFnLazyStep, coCollapse,
      coSimTable_cons_pend0 h0 (fun p1 h1 => hne p0 p1 h0 h1) rfl]
    exact congrArg PMF.pure (Prod.ext rfl (Prod.ext ht rfl))
  · have hne0 : ∀ p0, st.1.pend0 = some p0 → w ≠ p0.1 := fun p0 h0 hw => hhit0 ⟨p0, h0, hw⟩
    let p1b := match st.1.pend1 with
      | some p1 => if w == p1.1 then PMF.pure (BitString.listXor msgLen [p1.2, m1],
          ((⟨(w, BitString.listXor msgLen [p1.2, m1]) :: st.1.roCache,
            st.1.otUsed, st.1.pend0, st.1.pend1, st.1.otQueried⟩ : COSimState), st.2))
        else F.coSimJointHandler msgLen d keys m0 m1 (true, w) st
      | none => F.coSimJointHandler msgLen d keys m0 m1 (true, w) st
    have hrw0 : (match st.1.pend0 with
        | some p0 => if w == p0.1 then PMF.pure (BitString.listXor msgLen [p0.2, m0],
            ((⟨(w, BitString.listXor msgLen [p0.2, m0]) :: st.1.roCache,
              st.1.otUsed, st.1.pend0, st.1.pend1, st.1.otQueried⟩ : COSimState), st.2))
          else p1b
        | none => p1b) = p1b := by
      cases h0 : st.1.pend0 with
      | none => rfl
      | some p0 => simp [beq_false_of_ne (hne0 p0 h0)]
    rw [hrw0]
    by_cases hhit1 : ∃ p1, st.1.pend1 = some p1 ∧ w = p1.1
    · rcases hhit1 with ⟨p1, h1, rfl⟩
      have ht : coSimTable msgLen m0 m1
          ⟨(p1.1, BitString.listXor msgLen [p1.2, m1]) :: st.1.roCache,
            st.1.otUsed, st.1.pend0, some p1, st.1.otQueried⟩ =
          coSimTable msgLen m0 m1 st.1 := by
        simpa [h1] using coSimTable_eq_of_eq_roCache1 h1 (fun q0 h => hne q0 p1 h h1)
          st.1.otUsed st.1.otQueried
      simp only [p1b, h1, beq_self_eq_true, ↓reduceIte, PMF.pure_map, coFnLazyStep, coCollapse,
        coSimTable_cons_pend1 h1 rfl]
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext ht rfl))
    · have hne1 : ∀ p1, st.1.pend1 = some p1 → w ≠ p1.1 := fun p1 h1 hw => hhit1 ⟨p1, h1, hw⟩
      have hrw1 : p1b = F.coSimJointHandler msgLen d keys m0 m1 (true, w) st := by
        cases h1 : st.1.pend1 with
        | none => dsimp only [p1b]; rw [h1]
        | some p1 => simp [p1b, h1, beq_false_of_ne (hne1 p1 h1)]
      rw [hrw1]
      exact F.coSimJointHandler_roFresh_collapse hl hne0 hne1

private theorem coMatchedSimHandler_step_ro_unqueried {msgLen : ℕ} {d : F.Desc}
    {keys : COKeyPair} {m0 m1 : List Bool} (hm0Len : m0.length = msgLen)
    (hm1Len : m1.length = msgLen) (w : List Bool) (st : COSimState × Bool)
    (hst : coMatchedInv msgLen m0 m1 st) (hl : coLookup st.1.roCache w = none)
    (hcond : (st.1.otUsed && st.1.otQueried) = false) :
    (F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st).map
        (fun (r, s') => (r, coCollapse msgLen m0 m1 s')) =
      (coFnLazyStep msgLen w (coSimTable msgLen m0 m1 st.1)).map
        fun p => (p.1, (p.2, st.1.otUsed)) := by
  rcases hst with ⟨⟨_, _, _, hne, hot, hoq⟩, _, _⟩
  have hrw : F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st =
      F.coSimJointHandler msgLen d keys m0 m1 (true, w) st := by
    unfold coMatchedSimHandler
    simp [hl, hcond]
  rw [hrw]
  have hpend_step (isZero : Bool) {p : List Bool × List Bool}
      (hp : (if isZero then st.1.pend0 else st.1.pend1) = some p) (hw : w = p.1)
      (hne0 : isZero = false → ∀ p0, st.1.pend0 = some p0 → p.1 ≠ p0.1) :
      (F.coSimJointHandler msgLen d keys m0 m1 (true, w) st).map
          (fun (r, s') => (r, coCollapse msgLen m0 m1 s')) =
        (coFnLazyStep msgLen w (coSimTable msgLen m0 m1 st.1)).map
          fun p => (p.1, (p.2, st.1.otUsed)) := by
    subst hw
    have hu : st.1.otUsed = true := by
      by_contra hnu
      obtain ⟨hn0, hn1, _⟩ := hot (Bool.eq_false_iff.mpr hnu)
      cases isZero <;> simp_all
    have hoq0 : st.1.otQueried = false := by simpa [hu] using hcond
    have hstep := coSimROStep_eq_queryPend_of_hit isZero (msgLen := msgLen) hl hu hoq0 hp hne0
    unfold coSimJointHandler coSimStep coCollapse
    simp only [↓reduceIte, hstep]
    cases isZero <;> simp only [↓reduceIte, Bool.false_eq_true] at hp
    · rw [coFnLazyStep, coSimTable_cons_pend1 hp rfl]
      simp only [Bool.not_false, ↓reduceIte, coSimROQueryPend, simQueryOT, coIdealOTHandler,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, hoq.symm.trans hoq0, Bool.false_eq_true, ProbComp.eval_pure,
        PMF.pure_bind, PMF.pure_map, Prod.map, id_eq, show ([true] == [true]) = true from rfl,
        List.take_of_length_le hm1Len.le]
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext
        (coSimTable_clear_pend1 hp (fun q0 h => hne q0 p h hp) st.1.otUsed true) rfl))
    · rw [coFnLazyStep, coSimTable_cons_pend0 hp (fun p1 h1 => hne p p1 hp h1) rfl]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, coSimROQueryPend, simQueryOT,
        coIdealOTHandler, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hoq.symm.trans hoq0,
        ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map, id_eq,
        show (([] : List Bool) == [true]) = false from rfl, List.take_of_length_le hm0Len.le]
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext
        (coSimTable_clear_pend0 hp (fun p1 h1 => hne p p1 hp h1) st.1.otUsed true) rfl))
  by_cases hhit0 : ∃ p0, st.1.pend0 = some p0 ∧ w = p0.1
  · rcases hhit0 with ⟨p0, h0, hw⟩
    exact hpend_step true h0 hw fun h => by cases h
  · have hne0 : ∀ p0, st.1.pend0 = some p0 → w ≠ p0.1 := fun p0 h0 hw => hhit0 ⟨p0, h0, hw⟩
    by_cases hhit1 : ∃ p1, st.1.pend1 = some p1 ∧ w = p1.1
    · rcases hhit1 with ⟨p1, h1, hw⟩
      exact hpend_step false h1 hw fun _ p0 h0 => hw ▸ hne0 p0 h0
    · have hne1 : ∀ p1, st.1.pend1 = some p1 → w ≠ p1.1 := fun p1 h1 hw => hhit1 ⟨p1, h1, hw⟩
      exact F.coSimJointHandler_roFresh_collapse hl hne0 hne1

private theorem coMatchedSimHandler_step_ro {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} (hm0Len : m0.length = msgLen) (hm1Len : m1.length = msgLen)
    (w : List Bool) (st : COSimState × Bool) (hst : coMatchedInv msgLen m0 m1 st) :
    (F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st).map
        (fun (r, s') => (r, coCollapse msgLen m0 m1 s')) =
      (coFnLazyStep msgLen w (coSimTable msgLen m0 m1 st.1)).map
        fun p => (p.1, (p.2, st.1.otUsed)) := by
  cases hl : coLookup st.1.roCache w with
  | some ans =>
    rcases hst with ⟨_, hm0, hm1⟩
    unfold coMatchedSimHandler coFnLazyStep coCollapse
    rw [coSimTable_of_mem_roCache hm0 hm1 hl]
    simp [hl, PMF.pure_map]
  | none =>
    by_cases hcond : st.1.otUsed && st.1.otQueried
    · exact F.coMatchedSimHandler_step_ro_queried hst hl hcond
    · exact F.coMatchedSimHandler_step_ro_unqueried hm0Len hm1Len w st hst hl
        (Bool.eq_false_iff.mpr hcond)

private theorem listXor_cancel_right (msgLen : ℕ) {p m : List Bool}
    (hp : p.length = msgLen) :
    BitString.listXor msgLen [BitString.listXor msgLen [p, m], m] = p := by
  rw [BitString.listXor_pair_comm msgLen p m, BitString.listXor_pair_comm msgLen _ m,
    BitString.listXor_pair_self_left_of_length m hp]

private theorem coMatchedSimHandler_step_ot_active {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 : List Bool} (hm0Len : m0.length = msgLen)
    (hm1Len : m1.length = msgLen) (w : List Bool) (st : COSimState × Bool)
    (huf : st.1.otUsed = false) (h0 : st.1.pend0 = none) (h1 : st.1.pend1 = none)
    (hoq : st.2 = false) (his : F.isElem (d, w) = true) :
    (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st).map
        (fun (r, s') => (r, coCollapse msgLen m0 m1 s')) =
      F.coFnRealHandler msgLen d a m0 m1 (false, w) (coCollapse msgLen m0 m1 st) := by
  have hk_ne : F.smul (d, a.val, w) ≠
      F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d))) :=
    F.coSenderKey_ne_of_ne_zero d ha his
  have htbl : coSimTable msgLen m0 m1 st.1 = coLookup st.1.roCache := by simp [coSimTable, h0, h1]
  unfold coMatchedSimHandler coFnRealHandler; dsimp only [coCollapse]
  simp only [Bool.false_eq_true, ↓reduceIte, huf, Bool.not_false, his, and_self, htbl,
    coKeysOfExp, encNat_apply, ofBits_bits]
  cases hl0 : coLookup st.1.roCache (F.smul (d, a.val, w)) <;>
    cases hl1 : coLookup st.1.roCache
      (F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d)))) <;>
    simp only [hl0, coFnLazyStep]
  · simp only [hl0, hl1, ofBits_bits, Option.elim_none, coSimJointHandler, coSimStep,
      Bool.false_eq_true, ↓reduceIte, coSimOTStep, huf, his, coSimOTFresh, liftSampleBits,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
      ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
    conv_lhs => lhs; rw [← BitString.uniformList_map_listXor msgLen m0]
    conv_lhs => rw [PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun p0 hp0 => ?_
    rw [Function.update_of_ne hk_ne.symm, hl1, PMF.bind_map]
    dsimp only [Function.comp_def]
    conv_lhs => lhs; rw [← BitString.uniformList_map_listXor msgLen m1]
    conv_lhs => rw [PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun p1 hp1 => ?_
    simp only [coSimTable, Option.elim_some, Function.comp_def,
      listXor_cancel_right msgLen (BitString.length_of_mem_support_uniformList hp0),
      listXor_cancel_right msgLen (BitString.length_of_mem_support_uniformList hp1)]
  · have hbeq1 : ([true] == [true]) = true := rfl
    simp only [hl0, hl1, ofBits_bits, coSimJointHandler, coSimStep, Bool.false_eq_true, ↓reduceIte,
      coSimOTStep, huf, his, Option.elim_none, Option.elim_some, coSimOTPend, simQueryOT,
      coIdealOTHandler, liftSampleBits, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
      ProbOracleComp.runWith_pure, hoq, ProbComp.eval_pure, PMF.map_bind, PMF.pure_bind,
      PMF.pure_map, PMF.bind_map, Prod.map, id_eq, hbeq1, List.take_of_length_le hm1Len.le,
      Function.comp_def]
    conv_lhs => lhs; rw [← BitString.uniformList_map_listXor msgLen m0]
    conv_lhs => rw [PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun p0 hp0 => ?_
    simp [hl1, coSimTable, Function.update_of_ne hk_ne.symm, PMF.pure_bind,
      listXor_cancel_right msgLen (BitString.length_of_mem_support_uniformList hp0)]
  · have hbeq0 : (([] : List Bool) == [true]) = false := rfl
    simp only [hl0, hl1, ofBits_bits, coSimJointHandler, coSimStep, Bool.false_eq_true, ↓reduceIte,
      coSimOTStep, huf, his, Option.elim_none, Option.elim_some, coSimOTPend, simQueryOT,
      coIdealOTHandler, liftSampleBits, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
      ProbOracleComp.runWith_pure, hoq, Bool.false_eq_true, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_bind, PMF.pure_map, PMF.bind_map, Prod.map, id_eq, hbeq0,
      List.take_of_length_le hm0Len.le, Function.comp_def]
    conv_lhs => lhs; rw [← BitString.uniformList_map_listXor msgLen m1]
    conv_lhs => rw [PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun p1 hp1 => ?_
    simp [coSimTable, listXor_cancel_right msgLen (BitString.length_of_mem_support_uniformList hp1)]
  · simp [hl1, PMF.pure_map, PMF.pure_bind, coSimTable]

private theorem coMatchedSimHandler_step_ot {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} (hm0Len : m0.length = msgLen)
    (hm1Len : m1.length = msgLen) (w : List Bool) (st : COSimState × Bool)
    (hst : coMatchedInv msgLen m0 m1 st) :
    (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st).map
        (fun (r, s') => (r, coCollapse msgLen m0 m1 s')) =
      F.coFnRealHandler msgLen d a m0 m1 (false, w) (coCollapse msgLen m0 m1 st) := by
  rcases hst with ⟨⟨_, _, _, _, hot, hoq⟩, _, _⟩
  by_cases hu : st.1.otUsed = true
  · unfold coMatchedSimHandler coFnRealHandler; dsimp only [coCollapse]
    simp [hu, coSimJointHandler, coSimStep, coSimOTStep, PMF.pure_map]
  · have huf : st.1.otUsed = false := Bool.eq_false_iff.mpr hu
    obtain ⟨h0, h1, hoq0⟩ := hot huf
    by_cases his : F.isElem (d, w) = true
    · exact F.coMatchedSimHandler_step_ot_active ha hm0Len hm1Len w st huf h0 h1
        (hoq.symm.trans hoq0) his
    · have hisf : F.isElem (d, w) = false := Bool.eq_false_iff.mpr his
      unfold coMatchedSimHandler coFnRealHandler; dsimp only [coCollapse]
      simp [huf, hisf, h0, h1, coSimJointHandler, coSimStep, coSimOTStep, PMF.pure_map, coSimTable,
        Option.elim_none]

private theorem runWith_coMatchedSim_eq_coFnReal {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 : List Bool}
    (hm0Len : m0.length = msgLen) (hm1Len : m1.length = msgLen)
    (prog : FunctionOracleComp Bool Bool) :
    (ProbOracleComp.runWith (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog (⟨[], false, none, none, false⟩, false)).map Prod.fst =
      (ProbOracleComp.runWith (F.coFnRealHandler msgLen d a m0 m1) prog
        (fun _ => none, false)).map Prod.fst := by
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _ (coCollapse msgLen m0 m1)
    (coMatchedInv msgLen m0 m1) ?_ ?_ prog _ ⟨⟨by simp, by simp, by simp, by simp, by simp, rfl⟩,
      by simp, by simp⟩
  · intro q st hst ans st' hmem
    rcases q with ⟨b, w⟩; cases b
    · exact F.coMatchedSimHandler_inv_preserve_ot ha hst hmem
    · exact F.coMatchedSimHandler_inv_preserve_ro hst hmem
  · intro q st hst
    rcases q with ⟨b, w⟩; cases b
    · exact F.coMatchedSimHandler_step_ot ha hm0Len hm1Len w st hst
    · rw [coFnRealHandler, ite_eq_left (by simp)]
      exact F.coMatchedSimHandler_step_ro hm0Len hm1Len w st hst

private noncomputable def coSimBadOrZeroGame (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (gen n d)).bind fun msgs =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        if a = 0 then PMF.pure true
        else
          (ProbOracleComp.runWith
            (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
            (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
            (⟨[], false, none, none, false⟩, false)).map fun x => coBadBool x.2.1

private theorem advantage_coRealUniform_coSimJointUniform_le (setup : ℕ → PMF F.Desc)
    (msgLen : ℕ → ℕ) (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n)
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) :
    Game.advantage (F.coRealUniformGame setup msgLen gen R n)
      (F.coSimJointUniformGame setup msgLen gen R n) ≤
      Game.succProbability (F.coSimBadOrZeroGame setup msgLen gen R n) := by
  unfold coRealUniformGame coSimJointUniformGame coSimBadOrZeroGame
  refine Game.advantage_bind_le_succProbability_bind (setup n) _ _ _ fun d => ?_
  have hpt : ∀ msgs ∈ (ProbComp.eval (gen n d)).support,
      ∀ a ∈ (PMF.uniformOfFintype (ZMod (F.order d))).support,
        let rGame := (ProbOracleComp.runWith
          (F.coFnRealHandler (msgLen n) d a msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
          (fun _ => none, false)).map Prod.fst
        let sGame := (ProbOracleComp.runWith
          (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
          (⟨[], false, none, none, false⟩, false)).map Prod.fst
        let bGame := if a = 0 then PMF.pure true else (ProbOracleComp.runWith
          (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
          (⟨[], false, none, none, false⟩, false)).map fun x => coBadBool x.2.1
        rGame true ≤ sGame true + bGame true ∧ sGame true ≤ rGame true + bGame true := by
    intro msgs hmsgs a _
    have ⟨hm0, hm1⟩ := hgenLen n d msgs hmsgs
    by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte, PMF.pure_apply]
      exact ⟨(PMF.coe_le_one _ true).trans (by simp), (PMF.coe_le_one _ true).trans (by simp)⟩
    · simp only [ha, ↓reduceIte]
      have hclose := ((F.closeTo_coSimJoint_coMatchedSim (msgLen n) d ha msgs.1 msgs.2
        (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))).map Prod.fst)
      rw [F.runWith_coMatchedSim_eq_coFnReal ha hm0 hm1] at hclose
      have hbad : (ProbOracleComp.runWith
          (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
          (⟨[], false, none, none, false⟩, false)).toOuterMeasure {x | coBad x.2.1} =
          ↑(((ProbOracleComp.runWith
            (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
            (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
            (⟨[], false, none, none, false⟩, false)).map
            fun x => coBadBool x.2.1) true).toNNReal := by
        rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), PMF.toOuterMeasure_apply, PMF.map_apply]
        exact tsum_congr fun x => by
          by_cases hcb : coBadBool x.2.1 <;> simp [Set.indicator, hcb, coBad_iff_coBadBool]
      rw [hbad] at hclose
      have ⟨h1, h2⟩ := Game.apply_true_le_of_advantage_le (Game.closeTo_iff_advantage_le.mp hclose)
      rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)] at h1 h2
      exact ⟨h2, h1⟩
  exact ⟨PMF.bind_apply_le_add_on_support _ true fun msgs hm =>
      PMF.bind_apply_le_add_on_support _ true fun a ha => (hpt msgs hm a ha).1,
    PMF.bind_apply_le_add_on_support _ true fun msgs hm =>
      PMF.bind_apply_le_add_on_support _ true fun a ha => (hpt msgs hm a ha).2⟩

/-! ### Square-DH reduction (`coToSqDH`) and `coBad` extraction -/

private structure COCutState where
  step : ℕ
  roCache : List (List Bool × List Bool)
  otUsed : Bool
  ct0 : Option (List Bool)
  ct1 : Option (List Bool)
  otQueried : Bool
  ans0 : Option (List Bool)
  ans1 : Option (List Bool)
  cap0 : Option (List Bool)
  cap1 : Option (List Bool)

private def COCutState.init : COCutState :=
  ⟨0, [], false, none, none, false, none, none, none, none⟩

private enc_structure encCOCutState : COCutState where
  step : encUnary,
  roCache : (encList (encProd encBits encBits)),
  otUsed : encBool,
  ct0 : (encSilentOption encBits),
  ct1 : (encSilentOption encBits),
  otQueried : encBool,
  ans0 : (encSilentOption encBits),
  ans1 : (encSilentOption encBits),
  cap0 : (encSilentOption encBits),
  cap1 : (encSilentOption encBits)

private noncomputable def coCutROAt (msgLen : ℕ) (m w : List Bool) (st : COCutState)
    (ctPrev : Option (List Bool)) (isZero : Bool) : ProbComp (List Bool × COCutState) :=
  if st.otUsed && !st.otQueried then
    ctPrev.elim
      (do
        let ans ← Cslib.BitString.sampleList msgLen
        return (ans, ⟨st.step + 1, (w, ans) :: st.roCache, st.otUsed, st.ct0, st.ct1,
          st.otQueried, st.ans0, st.ans1,
          if isZero then some w else st.cap0, if isZero then st.cap1 else some w⟩))
      (fun c =>
        let ans := Cslib.BitString.listXor msgLen [c, m]
        pure (ans, ⟨st.step + 1, (w, ans) :: st.roCache, st.otUsed, st.ct0, st.ct1,
          true, st.ans0, st.ans1,
          if isZero then some w else st.cap0, if isZero then st.cap1 else some w⟩))
  else do
    let ans ← Cslib.BitString.sampleList msgLen
    return (ans, ⟨st.step + 1, (w, ans) :: st.roCache, st.otUsed, st.ct0, st.ct1,
      st.otQueried,
      if isZero && !st.otUsed then some ans else st.ans0,
      if !isZero && !st.otUsed then some ans else st.ans1,
      if isZero then some w else st.cap0, if isZero then st.cap1 else some w⟩)

private noncomputable def coCutROStep (msgLen idx0 idx1 : ℕ) (m0 m1 w : List Bool)
    (st : COCutState) : ProbComp (List Bool × COCutState) :=
  (coLookup st.roCache w).elim
    (if st.step == idx0 then coCutROAt msgLen m0 w st st.ct0 true
     else if st.step == idx1 then coCutROAt msgLen m1 w st st.ct1 false
     else do
       let ans ← Cslib.BitString.sampleList msgLen
       return (ans, ⟨st.step + 1, (w, ans) :: st.roCache, st.otUsed, st.ct0, st.ct1,
         st.otQueried, st.ans0, st.ans1, st.cap0, st.cap1⟩))
    (fun ans => pure (ans, ⟨st.step + 1, st.roCache, st.otUsed, st.ct0, st.ct1,
      st.otQueried, st.ans0, st.ans1, st.cap0, st.cap1⟩))

private noncomputable def coCutOTStep (msgLen : ℕ) (d : F.Desc) (m0 m1 w : List Bool)
    (st : COCutState) : ProbComp (List Bool × COCutState) :=
  if st.otUsed then
    pure ([], ⟨st.step + 1, st.roCache, st.otUsed, st.ct0, st.ct1,
      st.otQueried, st.ans0, st.ans1, st.cap0, st.cap1⟩)
  else if F.isElem (d, w) then
    st.ans0.elim
      (st.ans1.elim
        (do
          let ct0 ← Cslib.BitString.sampleList msgLen
          let ct1 ← Cslib.BitString.sampleList msgLen
          return (coSimEncCt ct0 ct1, ⟨st.step + 1, st.roCache, true, some ct0, some ct1,
            false, st.ans0, st.ans1, st.cap0, st.cap1⟩))
        (fun e1 => do
          let ct0 ← Cslib.BitString.sampleList msgLen
          let ct1 := Cslib.BitString.listXor msgLen [e1, m1]
          return (coSimEncCt ct0 ct1, ⟨st.step + 1, st.roCache, true, some ct0, st.ct1,
            true, st.ans0, st.ans1, st.cap0, st.cap1⟩)))
      (fun e0 =>
        let ct0 := Cslib.BitString.listXor msgLen [e0, m0]
        st.ans1.elim
          (do
            let ct1 ← Cslib.BitString.sampleList msgLen
            return (coSimEncCt ct0 ct1, ⟨st.step + 1, st.roCache, true, st.ct0, some ct1,
              true, st.ans0, st.ans1, st.cap0, st.cap1⟩))
          (fun e1 =>
            let ct1 := Cslib.BitString.listXor msgLen [e1, []]
            pure (coSimEncCt ct0 ct1, ⟨st.step + 1, st.roCache, true, st.ct0, st.ct1,
              true, st.ans0, st.ans1, st.cap0, st.cap1⟩)))
  else
    pure ([], ⟨st.step + 1, st.roCache, true, st.ct0, st.ct1,
      st.otQueried, st.ans0, st.ans1, st.cap0, st.cap1⟩)

private noncomputable def coCutStep (msgLen : ℕ) (d : F.Desc) (idx0 idx1 : ℕ)
    (m0 m1 : List Bool) (req : Bool × List Bool) (st : COCutState) :
    ProbComp (List Bool × COCutState) :=
  if req.1 then coCutROStep msgLen idx0 idx1 m0 m1 req.2 st
  else F.coCutOTStep msgLen d m0 m1 req.2 st

private theorem encCOCutState_length_eq (s : COCutState) :
    (encCOCutState s).length =
      2 * (encUnary s.step).length +
        2 * (encList (encProd encBits encBits) s.roCache).length +
        2 * (encSilentOption encBits s.ct0).length +
        2 * (encSilentOption encBits s.ct1).length +
        2 * (encSilentOption encBits s.ans0).length +
        2 * (encSilentOption encBits s.ans1).length +
        2 * (encSilentOption encBits s.cap0).length +
        (encSilentOption encBits s.cap1).length + 13 := by
  rcases s with ⟨step, rc, u, c0, c1, q, a0, a1, p0, p1⟩
  enc_len [encCOCutState_apply]

private theorem encSilentOption_bits_grow_le (old new : Option (List Bool)) (B : ℕ)
    (h : new = old ∨ ∃ x, new = some x ∧ x.length ≤ B) :
    (encSilentOption encBits new).length ≤ (encSilentOption encBits old).length + (2 * B + 3) := by
  rcases h with rfl | ⟨x, rfl, hx⟩
  · omega
  · rw [encSilentOption_some]
    enc_len

private theorem encCutStateGrowth_step {msgLen : ℕ} {w : List Bool} {s s' : COCutState}
    (hst : s'.step = s.step + 1)
    (hrc : s'.roCache = s.roCache ∨ ∃ ans, ans.length = msgLen ∧ s'.roCache = (w, ans) :: s.roCache)
    (hc0 : s'.ct0 = s.ct0 ∨ ∃ x, s'.ct0 = some x ∧ x.length ≤ msgLen)
    (hc1 : s'.ct1 = s.ct1 ∨ ∃ x, s'.ct1 = some x ∧ x.length ≤ msgLen)
    (ha0 : s'.ans0 = s.ans0 ∨ ∃ x, s'.ans0 = some x ∧ x.length ≤ msgLen)
    (ha1 : s'.ans1 = s.ans1 ∨ ∃ x, s'.ans1 = some x ∧ x.length ≤ msgLen)
    (hp0 : s'.cap0 = s.cap0 ∨ ∃ x, s'.cap0 = some x ∧ x.length ≤ w.length)
    (hp1 : s'.cap1 = s.cap1 ∨ ∃ x, s'.cap1 = some x ∧ x.length ≤ w.length) :
    (encCOCutState s').length ≤
      (encCOCutState s).length + 16 * w.length + 20 * msgLen + 64 := by
  have hs0 : (encUnary s'.step).length = (encUnary s.step).length + 1 := by
    simp [hst, encUnary_apply]
  have hcache : (encList (encProd encBits encBits) s'.roCache).length ≤
      (encList (encProd encBits encBits) s.roCache).length + 4 * w.length + 2 * msgLen + 4 := by
    rcases hrc with heq | ⟨ans, hans, heq⟩
    · rw [heq]
      omega
    · rw [heq]
      enc_len [encList_cons, encProd_apply]
  have g0 := encSilentOption_bits_grow_le s.ct0 s'.ct0 msgLen hc0
  have g1 := encSilentOption_bits_grow_le s.ct1 s'.ct1 msgLen hc1
  have g2 := encSilentOption_bits_grow_le s.ans0 s'.ans0 msgLen ha0
  have g3 := encSilentOption_bits_grow_le s.ans1 s'.ans1 msgLen ha1
  have g4 := encSilentOption_bits_grow_le s.cap0 s'.cap0 w.length hp0
  have g5 := encSilentOption_bits_grow_le s.cap1 s'.cap1 w.length hp1
  rw [encCOCutState_length_eq, encCOCutState_length_eq]
  omega

private theorem encCutStateGrowth_step_same {msgLen : ℕ} {w : List Bool} {s : COCutState}
    (u q : Bool) :
    (encCOCutState ⟨s.step + 1, s.roCache, u, s.ct0, s.ct1, q,
        s.ans0, s.ans1, s.cap0, s.cap1⟩).length ≤
      (encCOCutState s).length + 16 * w.length + 20 * msgLen + 64 :=
  encCutStateGrowth_step rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)

private theorem coCutROAt_preserve {msgLen : ℕ} {m w : List Bool} {st : COCutState}
    {ctPrev : Option (List Bool)} {isZero : Bool} {res : List Bool × COCutState}
    (h : res ∈ (ProbComp.eval (coCutROAt msgLen m w st ctPrev isZero)).support) :
    (encCOCutState res.2).length ≤
      (encCOCutState st).length + 16 * w.length + 20 * msgLen + 64 := by
  have hcap0 : (if isZero then some w else st.cap0) = st.cap0 ∨
      ∃ x, (if isZero then some w else st.cap0) = some x ∧ x.length ≤ w.length := by
    cases isZero <;> simp
  have hcap1 : (if isZero then st.cap1 else some w) = st.cap1 ∨
      ∃ x, (if isZero then st.cap1 else some w) = some x ∧ x.length ≤ w.length := by
    cases isZero <;> simp
  unfold coCutROAt at h
  by_cases hcond : st.otUsed && !st.otQueried
  · simp only [hcond, ↓reduceIte] at h
    cases hct : ctPrev <;>
      simp only [hct, Option.elim_none, Option.elim_some] at h
    · supp_cases h [BitString.eval_sampleList] with ⟨ans, hans, rfl⟩
      exact encCutStateGrowth_step rfl
        (Or.inr ⟨ans, BitString.length_of_mem_support_uniformList hans, rfl⟩)
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hcap0 hcap1
    · supp_cases h
      exact encCutStateGrowth_step rfl (Or.inr ⟨_, BitString.length_listXor _ _, rfl⟩)
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hcap0 hcap1
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
    supp_cases h [BitString.eval_sampleList] with ⟨ans, hans, rfl⟩
    have hlen := BitString.length_of_mem_support_uniformList hans
    have hansOpt (b : Bool) (a : Option (List Bool)) :
        (if b then some ans else a) = a ∨
          ∃ x, (if b then some ans else a) = some x ∧ x.length ≤ msgLen := by
      cases b <;> simp [hlen]
    exact encCutStateGrowth_step rfl (Or.inr ⟨ans, hlen, rfl⟩) (Or.inl rfl) (Or.inl rfl)
      (hansOpt _ _) (hansOpt _ _) hcap0 hcap1

private theorem coCutStep_preserve {msgLen : ℕ} {d : F.Desc} {idx0 idx1 : ℕ}
    {m0 m1 : List Bool} {req : Bool × List Bool} {st : COCutState} {res : List Bool × COCutState}
    (h : res ∈ (ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req st)).support) :
    (encCOCutState res.2).length ≤
      (encCOCutState st).length + 16 * req.2.length + 20 * msgLen + 64 := by
  unfold coCutStep at h
  by_cases hb : req.1
  · simp only [hb, ↓reduceIte, coCutROStep] at h
    cases hl : coLookup st.roCache req.2 with
    | some ans =>
      simp only [hl, Option.elim_some] at h
      supp_cases h
      exact encCutStateGrowth_step_same st.otUsed st.otQueried
    | none =>
      simp only [hl, Option.elim_none] at h
      split_ifs at h
      · exact coCutROAt_preserve h
      · exact coCutROAt_preserve h
      · supp_cases h [BitString.eval_sampleList] with ⟨ans, hans, rfl⟩
        exact encCutStateGrowth_step rfl
          (Or.inr ⟨ans, BitString.length_of_mem_support_uniformList hans, rfl⟩)
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, coCutOTStep] at h
    split_ifs at h
    · supp_cases h
      exact encCutStateGrowth_step_same st.otUsed st.otQueried
    · cases ha0 : st.ans0 <;> cases ha1 : st.ans1 <;>
        simp only [ha0, ha1, Option.elim_none, Option.elim_some] at h
      · supp_cases h [BitString.eval_sampleList] with ⟨c0, hc0, c1, hc1, rfl⟩
        exact encCutStateGrowth_step rfl (Or.inl rfl)
          (Or.inr ⟨c0, rfl, (BitString.length_of_mem_support_uniformList hc0).le⟩)
          (Or.inr ⟨c1, rfl, (BitString.length_of_mem_support_uniformList hc1).le⟩)
          (Or.inl (by simp [ha0])) (Or.inl (by simp [ha1])) (Or.inl rfl) (Or.inl rfl)
      · supp_cases h [BitString.eval_sampleList] with ⟨c0, hc0, rfl⟩
        exact encCutStateGrowth_step rfl (Or.inl rfl)
          (Or.inr ⟨c0, rfl, (BitString.length_of_mem_support_uniformList hc0).le⟩)
          (Or.inl rfl) (Or.inl (by simp [ha0])) (Or.inl (by simp [ha1])) (Or.inl rfl) (Or.inl rfl)
      · supp_cases h [BitString.eval_sampleList] with ⟨c1, hc1, rfl⟩
        exact encCutStateGrowth_step rfl (Or.inl rfl) (Or.inl rfl)
          (Or.inr ⟨c1, rfl, (BitString.length_of_mem_support_uniformList hc1).le⟩)
          (Or.inl (by simp [ha0])) (Or.inl (by simp [ha1])) (Or.inl rfl) (Or.inl rfl)
      · supp_cases h
        exact encCutStateGrowth_step rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          (Or.inl (by simp [ha0])) (Or.inl (by simp [ha1])) (Or.inl rfl) (Or.inl rfl)
    · supp_cases h
      exact encCutStateGrowth_step_same true st.otQueried

/-- Explicit uniform strict-PPT reduction from `coSimBadOrZeroGame` to Square Diffie–Hellman:
guesses the query indices `(i₀, i₁)` of `(K₀, K₁)`, runs `R` under `coCutStep`, and outputs
`K₀ - K₁ = a^2 • g` via `F.wordSub`. -/
noncomputable def coToSqDH
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (c deg n : ℕ) (d : F.Desc)
    (pkWord : List Bool) : ProbComp (List Bool) := do
  let input := encProd F.encDesc encBits (d, pkWord)
  let Q := c * (n + input.length + 2) ^ deg
  let msgs ← gen n d
  let i0 ← ProbComp.sampleDyadicIndex Q
  let i1 ← ProbComp.sampleDyadicIndex Q
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (F.coCutStep msgs.1.length d i0 i1 msgs.1 msgs.2))
    (R n input)).run COCutState.init
  return out.2.cap0.elim (F.encode d 0) fun k0 =>
    out.2.cap1.elim (F.encode d 0) fun k1 =>
      if F.isElem (d, k0) && F.isElem (d, k1) then F.wordSub d k0 k1 else F.encode d 0

private abbrev COCutCaller (F : DecodablePrimeOrderGroupFamily) :=
  (ℕ × F.Desc × List Bool) × (List Bool × List Bool) × (ℕ × ℕ)

private abbrev encCOCutCaller (F : DecodablePrimeOrderGroupFamily) :
    COCutCaller F ↪ List Bool :=
  encProd (encProd encUnary (encProd F.encDesc encBits))
    (encProd (encProd encBits encBits) (encProd encUnary encUnary))

private theorem isPPTOn_coCutStep :
    IsPPTOn (encHandlerCall (encCOCutCaller F) encBool encCOCutState)
      (encProd encBits encCOCutState)
      fun ⟨caller, req, st⟩ =>
        F.coCutStep caller.2.1.1.length caller.1.2.1 caller.2.2.1 caller.2.2.2
          caller.2.1.1 caller.2.1.2 req st := by
  unfold coCutStep coCutROStep coCutROAt coCutOTStep
  realize_ppt

private theorem isPPTOn_coCutRun {R : ℕ → List Bool → FunctionOracleComp Bool Bool}
    (hR : IsOraclePPT encBool R) :
    IsPPTOn (encCOCutCaller F) (encProd encBool encCOCutState) fun caller =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (F.coCutStep caller.2.1.1.length caller.1.2.1 caller.2.2.1 caller.2.2.2
            caller.2.1.1 caller.2.1.2))
        (R caller.1.1 (encProd F.encDesc encBits (caller.1.2.1, caller.1.2.2)))).run
        COCutState.init := by
  let growth (caller : COCutCaller F) (w : List Bool) : ℕ :=
    16 * w.length + 20 * caller.2.1.1.length + 64
  have hgrowth_ppt : ComputableInPolyTime (fun p : COCutCaller F × List Bool => growth p.1 p.2)
      (encProd (encCOCutCaller F) encBits) encUnary := by
    dsimp only [growth]
    realize_ppt
  have hgrowth : PolyBounded (fun p => (encProd (encCOCutCaller F) encBits p).length)
      (fun p => growth p.1 p.2) := by
    simpa only [encUnary_apply, List.length_replicate] using hgrowth_ppt.polyBounded_length
  exact hR.run_interpret_preprocess_of_bounded_growth
    (Caller := COCutCaller F) (State := COCutState)
    (input := encCOCutCaller F) (operationEncoding := encBool) (stateEncoding := encCOCutState)
    (handler := fun caller req st =>
      F.coCutStep caller.2.1.1.length caller.1.2.1 caller.2.2.1 caller.2.2.2
        caller.2.1.1 caller.2.1.2 req st)
    (prepare := fun caller => (caller.1.1, encProd F.encDesc encBits (caller.1.2.1, caller.1.2.2)))
    (initial := fun _ => COCutState.init) (growth := growth)
    (by fun_prop) F.isPPTOn_coCutStep (.const COCutState.init) (fun _ _ => True)
    (fun _ => trivial) hgrowth
    (fun caller req st _ _ hx => ⟨trivial, (F.coCutStep_preserve hx).trans (by
      dsimp only [growth]
      omega)⟩)

/-- `coToSqDH` is uniformly strict PPT whenever `gen` and `R` are uniform strict (oracle-)PPT. -/
theorem isPPTOn_coToSqDH
    {gen : ℕ → F.Desc → ProbComp (List Bool × List Bool)}
    (hgen : IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
      fun p => gen p.1 p.2)
    {R : ℕ → List Bool → FunctionOracleComp Bool Bool} (hR : IsOraclePPT encBool R)
    (c deg : ℕ) :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordSqDHInput encBits
      fun p => F.coToSqDH gen R c deg p.1 p.2.1 p.2.2 := by
  have hrun := F.isPPTOn_coCutRun hR
  have hdy : IsPPTOn encUnary encUnary ProbComp.sampleDyadicIndex :=
    Probability.isPPTOn_sampleDyadicIndex ComputableInPolyTime.id'
  unfold coToSqDH
  realize_ppt

private structure COTrackedState where
  sim : COSimState
  step : ℕ
  roSteps : List (List Bool × ℕ)
  otTarget : Option (List Bool × List Bool)

private def coTrackedInit : COTrackedState :=
  ⟨⟨[], false, none, none, false⟩, 0, [], none⟩

private noncomputable def coTrackedHandler (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (req : Bool × List Bool) (st : COTrackedState × Bool) :
    PMF (List Bool × COTrackedState × Bool) :=
  (F.coSimJointHandler msgLen d keys m0 m1 req (st.1.sim, st.2)).map fun (r, sim', b') =>
    if req.1 then
      let rs' := if (coLookup st.1.sim.roCache req.2).isNone then
        (req.2, st.1.step) :: st.1.roSteps else st.1.roSteps
      (r, (⟨sim', st.1.step + 1, rs', st.1.otTarget⟩, b'))
    else
      let ot' := if !st.1.sim.otUsed && F.isElem (d, req.2) then
        some (F.smul (d, ofBits keys.secretKey, req.2),
          F.smul (d, ofBits keys.secretKey, F.wordSub d req.2 keys.publicKey))
      else st.1.otTarget
      (r, (⟨sim', st.1.step + 1, st.1.roSteps, ot'⟩, b'))

private theorem runWith_query_bind_inl {σ α : Type}
    (h : Bool × List Bool → σ → PMF (List Bool × σ)) (m : ℕ)
    (k : (probOracleSpec (fun _ : Bool × List Bool => List Bool) (Sum.inl m)) →
      FunctionOracleComp Bool α)
    (st : σ) :
    ProbOracleComp.runWith h (OracleComp.query (Sum.inl m) >>= k) st =
      (ProbComp.eval (ProbComp.unifFin m)).bind fun x =>
        ProbOracleComp.runWith h (k x) st := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.run_interpret_query, OracleComp.sumHandler_inl]
  simp only [StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind]
  rw [ProbComp.eval_unifFin]
  rfl

private theorem runWith_query_bind_inr {σ α : Type}
    (h : Bool × List Bool → σ → PMF (List Bool × σ)) (req : Bool × List Bool)
    (k : (probOracleSpec (fun _ : Bool × List Bool => List Bool) (Sum.inr req)) →
      FunctionOracleComp Bool α)
    (st : σ) :
    ProbOracleComp.runWith h (OracleComp.query (Sum.inr req) >>= k) st =
      (h req st).bind fun x => ProbOracleComp.runWith h (k x.1) x.2 := by
  rw [ProbOracleComp.runWith_bind,
    show OracleComp.query (Sum.inr req) = ProbOracleComp.query req from rfl,
    ProbOracleComp.runWith_query]

private theorem runWith_coTrackedHandler_map {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} {α : Type} (prog : FunctionOracleComp Bool α) (st : COTrackedState × Bool) :
    (ProbOracleComp.runWith (F.coTrackedHandler msgLen d keys m0 m1) prog st).map
        (fun (r, s') => (r, (s'.1.sim, s'.2))) =
      ProbOracleComp.runWith (F.coSimJointHandler msgLen d keys m0 m1) prog
        (st.1.sim, st.2) := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    simp [ProbOracleComp.runWith_pure, PMF.pure_map]
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl m =>
      rw [runWith_query_bind_inl (k := k), runWith_query_bind_inl (k := k), PMF.map_bind]
      exact PMF.bind_congr_on_support _ _ _ fun x _ => ih x st
    | inr req =>
      rw [runWith_query_bind_inr, runWith_query_bind_inr, PMF.map_bind]
      simp only [coTrackedHandler, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
      by_cases hq : req.1 <;> simpa [hq] using ih x.1 (⟨x.2.1, _, _, _⟩, x.2.2)

private theorem coLookup_isSome_iff_mem_map_fst (cache : List (List Bool × List Bool))
    (w : List Bool) : (coLookup cache w).isSome = true ↔ w ∈ cache.map Prod.fst := by
  induction cache with
  | nil => simp [coLookup]
  | cons hd tl ih =>
    by_cases heq : hd.1 = w
    · simp [coLookup, heq]
    · simp [coLookup, beq_false_of_ne heq, Ne.symm heq]

private theorem coLookup_none_iff_not_mem_map_fst (cache : List (List Bool × List Bool))
    (w : List Bool) : coLookup cache w = none ↔ w ∉ cache.map Prod.fst := by
  rw [← Option.not_isSome_iff_eq_none, Bool.not_eq_true, ← Bool.not_eq_true,
    coLookup_isSome_iff_mem_map_fst]

private def coTrackedInv (msgLen : ℕ) (d : F.Desc) (a : ZMod (F.order d))
    (st : COTrackedState × Bool) : Prop :=
  coSimInv msgLen (st.1.sim, st.2) ∧
  (∀ e ∈ st.1.roSteps, e.2 < st.1.step) ∧
  st.1.roSteps.map Prod.fst = st.1.sim.roCache.map Prod.fst ∧
  (st.1.roSteps.map Prod.fst).Nodup ∧
  (∀ e1 ∈ st.1.roSteps, ∀ e2 ∈ st.1.roSteps, e1.2 = e2.2 → e1 = e2) ∧
  (st.1.sim.otUsed = false → st.1.otTarget = none) ∧
  (st.1.sim.otQueried = true → st.1.sim.pend0 = none ∨ st.1.sim.pend1 = none) ∧
  (∀ k0 k1, st.1.otTarget = some (k0, k1) →
    st.1.sim.otUsed = true ∧ k0 ≠ k1 ∧ F.isElem (d, k0) = true ∧ F.isElem (d, k1) = true ∧
    F.wordSub d k0 k1 = F.encode d ((a * a) • F.generator d) ∧
    (∀ p, st.1.sim.pend0 = some p → p.1 = k0) ∧
    (∀ p, st.1.sim.pend1 = some p → p.1 = k1) ∧
    (st.1.sim.pend0 = none → (coLookup st.1.sim.roCache k0).isSome = true) ∧
    (st.1.sim.pend1 = none → (coLookup st.1.sim.roCache k1).isSome = true)) ∧
  (st.1.sim.otUsed = true → st.1.otTarget = none →
    st.1.sim.pend0 = none ∧ st.1.sim.pend1 = none ∧ st.1.sim.otQueried = false) ∧
  (st.1.sim.otQueried = false →
    (∀ p, st.1.sim.pend0 = some p → coLookup st.1.sim.roCache p.1 = none) ∧
    (∀ p, st.1.sim.pend1 = some p → coLookup st.1.sim.roCache p.1 = none))

private theorem coTrackedInv_init (msgLen : ℕ) (d : F.Desc) (a : ZMod (F.order d)) :
    F.coTrackedInv msgLen d a (coTrackedInit, false) := by
  refine ⟨⟨by simp [coTrackedInit], by simp [coTrackedInit], by simp [coTrackedInit],
    by simp [coTrackedInit], by simp [coTrackedInit], rfl⟩, ?_⟩
  simp [coTrackedInit]

private theorem wordSub_coSenderKey_eq {d : F.Desc} {a : ZMod (F.order d)} (ha : a ≠ 0)
    {w : List Bool} (his : F.isElem (d, w) = true) :
    let k0 := F.smul (d, a.val, w)
    let k1 := F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d)))
    k0 ≠ k1 ∧ F.isElem (d, k0) = true ∧ F.isElem (d, k1) = true ∧
      F.wordSub d k0 k1 = F.encode d ((a * a) • F.generator d) := by
  obtain ⟨B, _, hB⟩ := F.exists_decode_eq_some_of_isElem his
  subst hB
  have hk0 : F.smul (d, a.val, F.encode d B) = F.encode d (a • B) := by
    simp [F.smul_encode]
  have hk1 : F.smul (d, a.val, F.wordSub d (F.encode d B) (F.encode d (a • F.generator d))) =
      F.encode d (a • (B - a • F.generator d)) := by
    simp [F.wordSub_encode, F.smul_encode]
  refine ⟨F.coSenderKey_ne_of_ne_zero d ha his, ?_, ?_, ?_⟩
  · rw [hk0]; exact F.isElem_encode d _
  · rw [hk1]; exact F.isElem_encode d _
  · rw [hk0, hk1, F.wordSub_encode]
    simp only [smul_sub, sub_sub_cancel, mul_smul]

private theorem coSimROStep_none_cases {msgLen : ℕ} {m0 m1 w : List Bool} {s : COSimState}
    {b : Bool} (hl : coLookup s.roCache w = none) {r : List Bool} {sim' : COSimState}
    {b' : Bool}
    (hr : ((r, sim'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROStep msgLen w s) b).support) :
    (sim' = ⟨(w, r) :: s.roCache, s.otUsed, s.pend0, s.pend1, s.otQueried⟩ ∧
        ((s.otUsed && !s.otQueried) = false ∨
          ((∀ p0, s.pend0 = some p0 → w ≠ p0.1) ∧
            (∀ p1, s.pend1 = some p1 → w ≠ p1.1)))) ∨
      (∃ p0, s.pend0 = some p0 ∧ w = p0.1 ∧ s.otUsed = true ∧
        sim' = ⟨(w, r) :: s.roCache, true, none, s.pend1, true⟩) ∨
      (∃ p1, s.pend1 = some p1 ∧ w = p1.1 ∧ s.otUsed = true ∧
        sim' = ⟨(w, r) :: s.roCache, true, s.pend0, none, true⟩) := by
  have hfresh (hm : ((r, sim'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROFresh msgLen w s) b).support) :
      sim' = ⟨(w, r) :: s.roCache, s.otUsed, s.pend0, s.pend1, s.otQueried⟩ := by
    simp only [coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure] at hm
    supp_cases hm
    rfl
  have hpend (c : Bool) (ct : List Bool) (p0 p1 : Option (List Bool × List Bool))
      (hm : ((r, sim'), b') ∈
        (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
          (coSimROQueryPend msgLen w s c ct p0 p1) b).support) :
      sim' = ⟨(w, r) :: s.roCache, s.otUsed, p0, p1, true⟩ := by
    cases b <;>
      simp only [coSimROQueryPend, simQueryOT, coIdealOTHandler, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure] at hm <;>
      · supp_cases hm
        rfl
  have hne_of {opt : Option (List Bool × List Bool)} {p : List Bool × List Bool}
      (h : opt = some p) (hw : ¬(w == p.1) = true) : ∀ q, opt = some q → w ≠ q.1 := by
    intro q hq heq
    rw [h, Option.some.injEq] at hq
    subst hq
    exact hw (beq_iff_eq.mpr heq)
  unfold coSimROStep at hr
  simp only [hl, Option.elim_none] at hr
  by_cases hcond : s.otUsed && !s.otQueried
  · simp only [hcond, ↓reduceIte] at hr
    have hu : s.otUsed = true := ((Bool.and_eq_true _ _).mp hcond).1
    rcases Option.eq_none_or_eq_some s.pend0 with h0 | ⟨p0, h0⟩
    · simp only [h0, Option.elim_none] at hr
      rcases Option.eq_none_or_eq_some s.pend1 with h1 | ⟨p1, h1⟩
      · simp only [h1, Option.elim_none] at hr
        exact Or.inl ⟨hfresh hr, Or.inr ⟨by simp [h0], by simp [h1]⟩⟩
      · simp only [h1, Option.elim_some] at hr
        split_ifs at hr with hw
        · exact Or.inr (Or.inr ⟨p1, h1, beq_iff_eq.mp hw, hu, by
            simpa [hu, h0] using hpend true p1.2 none none hr⟩)
        · exact Or.inl ⟨hfresh hr, Or.inr ⟨by simp [h0], hne_of h1 hw⟩⟩
    · simp only [h0, Option.elim_some] at hr
      split_ifs at hr with hw
      · exact Or.inr (Or.inl ⟨p0, h0, beq_iff_eq.mp hw, hu, by
          simpa [hu] using hpend false p0.2 none s.pend1 hr⟩)
      · rcases Option.eq_none_or_eq_some s.pend1 with h1 | ⟨p1, h1⟩
        · simp only [h1, Option.elim_none] at hr
          exact Or.inl ⟨hfresh hr, Or.inr ⟨hne_of h0 hw, by simp [h1]⟩⟩
        · simp only [h1, Option.elim_some] at hr
          split_ifs at hr with hw1
          · exact Or.inr (Or.inr ⟨p1, h1, beq_iff_eq.mp hw1, hu, by
              simpa [hu, h0] using hpend true p1.2 (some p0) none hr⟩)
          · exact Or.inl ⟨hfresh hr, Or.inr ⟨hne_of h0 hw, hne_of h1 hw1⟩⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hr
    exact Or.inl ⟨hfresh hr, Or.inl (Bool.eq_false_iff.mpr hcond)⟩

private theorem coTrackedHandler_inv_ro_none_pend {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} {m0 m1 w : List Bool} {st : COTrackedState × Bool}
    (hst : F.coTrackedInv msgLen d a st) (hl : coLookup st.1.sim.roCache w = none)
    {r : List Bool} {sim' : COSimState} {b' : Bool}
    (hmem : (r, sim', b') ∈
      (F.coSimJointHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w)
        (st.1.sim, st.2)).support) :
    sim'.roCache.map Prod.fst = w :: st.1.sim.roCache.map Prod.fst ∧
      (sim'.otQueried = true → sim'.pend0 = none ∨ sim'.pend1 = none) ∧
      (∀ k0 k1, st.1.otTarget = some (k0, k1) →
        sim'.otUsed = true ∧ (∀ p, sim'.pend0 = some p → p.1 = k0) ∧
        (∀ p, sim'.pend1 = some p → p.1 = k1) ∧
        (sim'.pend0 = none → (coLookup sim'.roCache k0).isSome = true) ∧
        (sim'.pend1 = none → (coLookup sim'.roCache k1).isSome = true)) ∧
      (sim'.otUsed = true → st.1.otTarget = none →
        sim'.pend0 = none ∧ sim'.pend1 = none ∧ sim'.otQueried = false) ∧
      (sim'.otQueried = false →
        (∀ p, sim'.pend0 = some p → coLookup sim'.roCache p.1 = none) ∧
        (∀ p, sim'.pend1 = some p → coLookup sim'.roCache p.1 = none)) := by
  rcases hst with ⟨hsim, _, _, _, _, _, hoq, htar, hnone, hpn⟩
  have hcache_cons {k : List Bool} (hc : (coLookup st.1.sim.roCache k).isSome = true) :
      (coLookup ((w, r) :: st.1.sim.roCache) k).isSome = true := by
    rw [coLookup_isSome_iff_mem_map_fst] at hc ⊢
    exact List.mem_cons_of_mem w hc
  unfold coSimJointHandler coSimStep at hmem
  simp only [↓reduceIte] at hmem
  supp_cases hmem with ⟨⟨⟨_, _⟩, _⟩, hr, rfl, rfl, rfl⟩
  rcases coSimROStep_none_cases hl hr with
      ⟨rfl, hfr⟩ | ⟨p0, hp0, rfl, hu, rfl⟩ | ⟨p1, hp1, rfl, hu, rfl⟩
  · refine ⟨rfl, hoq, fun k0 k1 ht => ?_, fun hu => hnone hu, fun hqf => ?_⟩
    · obtain ⟨hu', _, _, _, _, fp0, fp1, fc0, fc1⟩ := htar k0 k1 ht
      exact ⟨hu', fp0, fp1, fun hn0 => hcache_cons (fc0 hn0), fun hn1 => hcache_cons (fc1 hn1)⟩
    · rcases hfr with hcond | ⟨hne0, hne1⟩
      · have huf : st.1.sim.otUsed = false := by cases h' : st.1.sim.otUsed <;> simp_all
        obtain ⟨hn0, hn1, _⟩ := hsim.2.2.2.2.1 huf
        dsimp only at hn0 hn1
        exact ⟨by simp [hn0], by simp [hn1]⟩
      · exact ⟨fun p hp => by
            rw [coLookup_cons, Function.update_of_ne (hne0 p hp).symm]
            exact (hpn hqf).1 p hp,
          fun p hp => by
            rw [coLookup_cons, Function.update_of_ne (hne1 p hp).symm]
            exact (hpn hqf).2 p hp⟩
  · refine ⟨rfl, fun _ => Or.inl rfl, fun k0 k1 ht => ?_, fun _ hnt => ?_, by simp⟩
    · obtain ⟨_, _, _, _, _, fp0, fp1, _, fc1⟩ := htar k0 k1 ht
      exact ⟨rfl, by simp, fp1, fun _ => by simp [coLookup_isSome_iff_mem_map_fst, fp0 _ hp0],
        fun hn1 => hcache_cons (fc1 hn1)⟩
    · have ⟨hn0, _⟩ := hnone hu hnt
      simp [hn0] at hp0
  · refine ⟨rfl, fun _ => Or.inr rfl, fun k0 k1 ht => ?_, fun _ hnt => ?_, by simp⟩
    · obtain ⟨_, _, _, _, _, fp0, fp1, fc0, _⟩ := htar k0 k1 ht
      exact ⟨rfl, fp0, by simp, fun hn0 => hcache_cons (fc0 hn0),
        fun _ => by simp [coLookup_isSome_iff_mem_map_fst, fp1 _ hp1]⟩
    · have ⟨_, hn1, _⟩ := hnone hu hnt
      simp [hn1] at hp1

private theorem coTrackedHandler_inv_ro {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 w : List Bool} {st : COTrackedState × Bool}
    (hst : F.coTrackedInv msgLen d a st) {r : List Bool} {st' : COTrackedState × Bool}
    (hmem : (r, st') ∈
      (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st).support) :
    F.coTrackedInv msgLen d a st' := by
  simp only [coTrackedHandler, ↓reduceIte, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨r0, sim', b'⟩, hjoin, he⟩; cases he
  have hsim' := F.coSimJointHandler_inv_preserve ha (true, w) (st.1.sim, st.2) hst.1
    r0 (sim', b') hjoin
  rcases hst with ⟨hsim, hlt, hmap, hnd, huniq, hot, hoq, htar, hnone, hpn⟩
  cases hl : coLookup st.1.sim.roCache w with
  | some ans =>
    unfold coSimJointHandler coSimStep coSimROStep at hjoin
    simp only [↓reduceIte, hl, Option.elim_some, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.mem_support_pure_iff] at hjoin
    cases hjoin
    refine ⟨hsim', fun e he => Nat.lt_succ_of_lt (hlt e he), by simpa [hl] using hmap,
      by simpa [hl] using hnd, by simpa [hl] using huniq, hot, hoq, htar, hnone, hpn⟩
  | none =>
    have hnotin : w ∉ st.1.roSteps.map Prod.fst := by
      rw [hmap]; exact (coLookup_none_iff_not_mem_map_fst _ _).mp hl
    have hinv_ro := F.coTrackedHandler_inv_ro_none_pend
      ⟨hsim, hlt, hmap, hnd, huniq, hot, hoq, htar, hnone, hpn⟩ hl hjoin
    rcases hinv_ro with ⟨hmap', hoq', htar', hnone', hpn'⟩
    have hu' : sim'.otUsed = st.1.sim.otUsed := by
      unfold coSimJointHandler coSimStep at hjoin
      simp only [↓reduceIte, PMF.mem_support_map_iff] at hjoin
      rcases hjoin with ⟨⟨⟨_, _⟩, _⟩, hr, he⟩; cases he
      exact coSimROStep_otUsed_eq hr
    refine ⟨hsim', fun e he => ?_, by simpa [hmap] using hmap'.symm,
      by simp [hnotin, hnd], fun e1 he1 e2 he2 heq => ?_, fun h => hot (hu'.symm.trans h),
      hoq', fun k0 k1 ht => ?_, hnone', hpn'⟩
    · simp only [Option.isNone_none, ↓reduceIte, List.mem_cons] at he
      rcases he with rfl | he'
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hlt e he')
    · simp only [Option.isNone_none, ↓reduceIte, List.mem_cons] at he1 he2
      rcases he1 with rfl | he1' <;> rcases he2 with rfl | he2'
      · rfl
      · exact absurd heq (hlt e2 he2').ne'
      · exact absurd heq (hlt e1 he1').ne
      · exact huniq e1 he1' e2 he2' heq
    · obtain ⟨_, hne, he0, he1, hsub, _⟩ := htar k0 k1 ht
      obtain ⟨hu0, fp0, fp1, fc0, fc1⟩ := htar' k0 k1 ht
      exact ⟨hu0, hne, he0, he1, hsub, fp0, fp1, fc0, fc1⟩

private theorem coSimOTStep_active_pend {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    {m0 m1 w : List Bool} {s : COSimState} (huf : s.otUsed = false)
    (his : F.isElem (d, w) = true) {r : List Bool} {sim' : COSimState} {b' : Bool}
    (hr : ((r, sim'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (F.coSimOTStep msgLen d (F.coKeysOfExp d a) w s) false).support) :
    let k0 := F.smul (d, a.val, w)
    let k1 := F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d)))
    sim'.roCache = s.roCache ∧ sim'.otUsed = true ∧
      (sim'.otQueried = true → sim'.pend0 = none ∨ sim'.pend1 = none) ∧
      (∀ p, sim'.pend0 = some p → p.1 = k0) ∧ (∀ p, sim'.pend1 = some p → p.1 = k1) ∧
      (sim'.pend0 = none → (coLookup sim'.roCache k0).isSome = true) ∧
      (sim'.pend1 = none → (coLookup sim'.roCache k1).isSome = true) ∧
      (sim'.otQueried = false →
        (∀ p, sim'.pend0 = some p → coLookup sim'.roCache p.1 = none) ∧
        (∀ p, sim'.pend1 = some p → coLookup sim'.roCache p.1 = none)) := by
  have hk0_eq : F.smul (d, ofBits (F.coKeysOfExp d a).secretKey, w) = F.smul (d, a.val, w) := by
    simp [coKeysOfExp, encNat_apply, ofBits_bits]
  have hk1_eq : F.smul (d, ofBits (F.coKeysOfExp d a).secretKey,
      F.wordSub d w (F.coKeysOfExp d a).publicKey) =
      F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d))) := by
    simp [coKeysOfExp, encNat_apply, ofBits_bits]
  unfold coSimOTStep at hr
  simp only [huf, Bool.false_eq_true, ↓reduceIte, his, hk0_eq, hk1_eq] at hr
  cases hl0 : coLookup s.roCache (F.smul (d, a.val, w)) <;>
    cases hl1 : coLookup s.roCache
      (F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d)))) <;>
    simp only [hl0, hl1, Option.elim_none, Option.elim_some] at hr
  · simp only [coSimOTFresh, liftSampleBits, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure] at hr
    supp_cases hr
    exact ⟨rfl, rfl, by simp, by simp, by simp, by simp, by simp,
      fun _ => ⟨fun p hp => by simp only [Option.some.injEq] at hp; subst hp; exact hl0,
        fun p hp => by simp only [Option.some.injEq] at hp; subst hp; exact hl1⟩⟩
  · simp only [coSimOTPend, simQueryOT, coIdealOTHandler, liftSampleBits,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure] at hr
    supp_cases hr
    exact ⟨rfl, rfl, fun _ => Or.inr rfl, by simp, by simp, by simp, fun _ => by simp [hl1],
      by simp⟩
  · simp only [coSimOTPend, simQueryOT, coIdealOTHandler, liftSampleBits,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure] at hr
    supp_cases hr
    exact ⟨rfl, rfl, fun _ => Or.inl rfl, by simp, by simp, fun _ => by simp [hl0], by simp,
      by simp⟩
  · simp only [coSimOTBothCached, simQueryOT, coIdealOTHandler, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure] at hr
    supp_cases hr
    exact ⟨rfl, rfl, fun _ => Or.inl rfl, by simp, by simp,
      fun _ => by simp [hl0], fun _ => by simp [hl1], by simp⟩

private theorem coTrackedHandler_inv_ot {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 w : List Bool} {st : COTrackedState × Bool}
    (hst : F.coTrackedInv msgLen d a st) {r : List Bool} {st' : COTrackedState × Bool}
    (hmem : (r, st') ∈
      (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st).support) :
    F.coTrackedInv msgLen d a st' := by
  simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨r0, sim', b'⟩, hjoin, he⟩; cases he
  have hsim' := F.coSimJointHandler_inv_preserve ha (false, w) (st.1.sim, st.2) hst.1
    r0 (sim', b') hjoin
  rcases hst with ⟨⟨_, _, _, _, hotSim, hoqSt⟩, hlt, hmap, hnd, huniq, hot, hoq, htar, hnone, hpn⟩
  by_cases hu : st.1.sim.otUsed = true
  · unfold coSimJointHandler coSimStep coSimOTStep at hjoin
    simp only [Bool.false_eq_true, ↓reduceIte, hu, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.mem_support_pure_iff] at hjoin
    cases hjoin
    refine ⟨hsim', fun e he => Nat.lt_succ_of_lt (hlt e he), by simpa [hu] using hmap,
      by simpa [hu] using hnd, by simpa [hu] using huniq, fun h => by simp [hu] at h,
      hoq, by simpa [hu] using htar, by simpa [hu] using hnone, by simpa [hu] using hpn⟩
  · have huf : st.1.sim.otUsed = false := Bool.eq_false_iff.mpr hu
    have hoq0 : st.2 = false := hoqSt.symm.trans (hotSim huf).2.2
    by_cases his : F.isElem (d, w) = true
    · obtain ⟨hne, he0, he1, hsub⟩ := F.wordSub_coSenderKey_eq ha his
      unfold coSimJointHandler coSimStep at hjoin
      rw [hoq0] at hjoin
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hjoin
      rcases hjoin with ⟨⟨⟨_, _⟩, _⟩, hr, he⟩; cases he
      obtain ⟨hrc, hu', hoq', fp0, fp1, fc0, fc1, hpn'⟩ := F.coSimOTStep_active_pend huf his hr
      refine ⟨hsim', fun e he => Nat.lt_succ_of_lt (hlt e he), by simpa [hrc] using hmap,
        hnd, huniq, by simp [huf, his, hu'],
        hoq', fun k0 k1 ht => ?_, by simp [huf, his], hpn'⟩
      simp only [huf, Bool.not_false, his, Bool.and_self, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩
      simp only [coKeysOfExp, encNat_apply, ofBits_bits] at fp0 fp1 fc0 fc1 ⊢
      exact ⟨hu', hne, he0, he1, hsub, fp0, fp1, fc0, fc1⟩
    · have hisf : F.isElem (d, w) = false := Bool.eq_false_iff.mpr his
      unfold coSimJointHandler coSimStep coSimOTStep at hjoin
      simp only [Bool.false_eq_true, ↓reduceIte, huf, hisf, ProbOracleComp.runWith_pure,
        PMF.pure_map, PMF.mem_support_pure_iff] at hjoin
      cases hjoin
      refine ⟨hsim', fun e he => Nat.lt_succ_of_lt (hlt e he), hmap,
        hnd, huniq, by simp, by simp, fun _ _ ht => by simp [huf, hisf, hot huf] at ht,
        fun _ _ => ⟨rfl, rfl, (hotSim huf).2.2⟩,
        fun _ => ⟨fun _ hp => False.elim (by cases hp), fun _ hp => False.elim (by cases hp)⟩⟩

private theorem coTrackedHandler_inv_preserve {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} (q : Bool × List Bool) {st : COTrackedState × Bool}
    (hst : F.coTrackedInv msgLen d a st) {r : List Bool} {st' : COTrackedState × Bool}
    (hmem : (r, st') ∈
      (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 q st).support) :
    F.coTrackedInv msgLen d a st' := by
  rcases q with ⟨b, w⟩; cases b
  · exact F.coTrackedHandler_inv_ot ha hst hmem
  · exact F.coTrackedHandler_inv_ro ha hst hmem

private theorem roSteps_fst_inj {l : List (List Bool × ℕ)} (hnd : (l.map Prod.fst).Nodup)
    {e1 e2 : List Bool × ℕ} (h1 : e1 ∈ l) (h2 : e2 ∈ l) (heq : e1.1 = e2.1) :
    e1 = e2 := by
  induction l with
  | nil => cases h1
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;>
      rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd ⟨e2, h2', heq.symm⟩ hnd.1
    · exact absurd ⟨e1, h1', heq⟩ hnd.1
    · exact ih hnd.2 h1' h2'

private def coPairOk (idx0 idx1 : ℕ) (t : COTrackedState) : Prop :=
  idx0 ≠ idx1 ∧
  ∀ k0 k1, t.otTarget = some (k0, k1) →
    (∀ e ∈ t.roSteps, e.2 = idx0 → e.1 = k0) ∧
    (∀ e ∈ t.roSteps, e.2 = idx1 → e.1 = k1) ∧
    (∀ e ∈ t.roSteps, e.1 = k0 → e.2 = idx0) ∧
    (∀ e ∈ t.roSteps, e.1 = k1 → e.2 = idx1)

private theorem coTrackedHandler_antiMono {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    {m0 m1 : List Bool} {idx0 idx1 : ℕ} (q : Bool × List Bool) {st : COTrackedState × Bool}
    (hst : F.coTrackedInv msgLen d a st) {r : List Bool} {st' : COTrackedState × Bool}
    (hmem : (r, st') ∈
      (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 q st).support)
    (hok : coPairOk idx0 idx1 st'.1) : coPairOk idx0 idx1 st.1 := by
  rcases hok with ⟨hne, hok'⟩
  refine ⟨hne, fun k0 k1 ht => ?_⟩
  rcases q with ⟨b, w⟩; cases b
  · simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨_, sim', _⟩, _, he⟩; cases he
    have hu : st.1.sim.otUsed = true := by
      by_contra huf; rw [hst.2.2.2.2.2.1 (Bool.eq_false_iff.mpr huf)] at ht; cases ht
    have ht' : (if !st.1.sim.otUsed && F.isElem (d, w) then
        some (F.smul (d, ofBits (F.coKeysOfExp d a).secretKey, w),
          F.smul (d, ofBits (F.coKeysOfExp d a).secretKey,
            F.wordSub d w (F.coKeysOfExp d a).publicKey)) else st.1.otTarget) =
        some (k0, k1) := by simpa [hu] using ht
    simpa using hok' k0 k1 ht'
  · simp only [coTrackedHandler, ↓reduceIte, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨_, _, _⟩, _, he⟩; cases he
    obtain ⟨f0, f1, f2, f3⟩ := hok' k0 k1 ht
    have hsub : ∀ e ∈ st.1.roSteps,
        e ∈ if (coLookup st.1.sim.roCache w).isNone then (w, st.1.step) :: st.1.roSteps
          else st.1.roSteps := fun e he => by split_ifs <;> simp [he]
    exact ⟨fun e he => f0 e (hsub e he), fun e he => f1 e (hsub e he),
      fun e he => f2 e (hsub e he), fun e he => f3 e (hsub e he)⟩

private theorem runWith_coTracked_inv_and_antiMono {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 : List Bool} {idx0 idx1 : ℕ}
    {α : Type} (prog : FunctionOracleComp Bool α) {st : COTrackedState × Bool}
    (hst : F.coTrackedInv msgLen d a st) {r : α} {st' : COTrackedState × Bool}
    (hmem : (r, st') ∈
      (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog st).support) :
    F.coTrackedInv msgLen d a st' ∧
      (coPairOk idx0 idx1 st'.1 → coPairOk idx0 idx1 st.1) := by
  induction prog using OracleComp.induction generalizing st with
  | pure x =>
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hmem
    cases hmem; exact ⟨hst, id⟩
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hmem
    cases q with
    | inl m =>
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_eq_run_interpret,
        OracleComp.run_interpret_query, OracleComp.sumHandler_inl] at hmem
      simp only [StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨x, _, hx⟩
      exact ih x hst hx
    | inr req =>
      rw [ProbOracleComp.runWith_bind,
        show OracleComp.query (Sum.inr req) = ProbOracleComp.query req from rfl,
        ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨r0, st0⟩, hr0, hrest⟩
      obtain ⟨hinv', hanti⟩ := ih r0 (F.coTrackedHandler_inv_preserve ha req hst hr0) hrest
      exact ⟨hinv', fun hok => F.coTrackedHandler_antiMono req hst hr0 (hanti hok)⟩

private theorem coBad_exists_pair {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    {st : COTrackedState × Bool} (hst : F.coTrackedInv msgLen d a st)
    (hbad : coBad st.1.sim) :
    ∃ k0 k1 idx0 idx1, idx0 < st.1.step ∧ idx1 < st.1.step ∧
      st.1.otTarget = some (k0, k1) ∧
      F.isElem (d, k0) = true ∧ F.isElem (d, k1) = true ∧
      F.wordSub d k0 k1 = F.encode d ((a * a) • F.generator d) ∧
      (k0, idx0) ∈ st.1.roSteps ∧ (k1, idx1) ∈ st.1.roSteps ∧
      coPairOk idx0 idx1 st.1 := by
  rcases hst with ⟨_, hlt, hmap, hnd, huniq, _, hoq, htar, hnone, hpn⟩
  rcases hbad with ⟨hu, hdisj⟩
  obtain ⟨k0, k1, ht⟩ : ∃ k0 k1, st.1.otTarget = some (k0, k1) := by
    cases ht : st.1.otTarget with
    | some p => exact ⟨p.1, p.2, rfl⟩
    | none =>
      have ⟨hn0, hn1, hqf⟩ := hnone hu ht
      rcases hdisj with ⟨_, _, hqt⟩ | ⟨p0, hp0, _⟩ | ⟨p1, hp1, _⟩ <;> simp_all
  obtain ⟨_, hne, he0, he1, hsub, fp0, fp1, fc0, fc1⟩ := htar k0 k1 ht
  have ⟨hc0, hc1⟩ : (coLookup st.1.sim.roCache k0).isSome = true ∧
      (coLookup st.1.sim.roCache k1).isSome = true := by
    rcases hdisj with ⟨hp0, hp1, _⟩ | ⟨p0, hp0, hmem0⟩ | ⟨p1, hp1, hmem1⟩
    · exact ⟨fc0 hp0, fc1 hp1⟩
    · have hqt : st.1.sim.otQueried = true := Bool.eq_true_of_not_eq_false fun hqf => by
        rw [(hpn hqf).1 p0 hp0] at hmem0; cases hmem0
      have hp1n : st.1.sim.pend1 = none := (hoq hqt).resolve_left (by simp [hp0])
      exact ⟨by simpa [fp0 p0 hp0] using hmem0, fc1 hp1n⟩
    · have hqt : st.1.sim.otQueried = true := Bool.eq_true_of_not_eq_false fun hqf => by
        rw [(hpn hqf).2 p1 hp1] at hmem1; cases hmem1
      have hp0n : st.1.sim.pend0 = none := (hoq hqt).resolve_right (by simp [hp1])
      exact ⟨fc0 hp0n, by simpa [fp1 p1 hp1] using hmem1⟩
  rw [coLookup_isSome_iff_mem_map_fst, ← hmap, List.mem_map] at hc0 hc1
  rcases hc0 with ⟨e0, he0m, hk0e⟩; rcases hc1 with ⟨e1, he1m, hk1e⟩
  have hneIdx : e0.2 ≠ e1.2 := fun heq => hne (hk0e.symm.trans (congrArg Prod.fst
    (huniq e0 he0m e1 he1m heq) |>.trans hk1e))
  refine ⟨k0, k1, e0.2, e1.2, hlt e0 he0m, hlt e1 he1m, ht, he0, he1, hsub,
    by cases e0; simpa using hk0e ▸ he0m, by cases e1; simpa using hk1e ▸ he1m, hneIdx,
    fun k0' k1' ht' => ?_⟩
  rw [ht, Option.some.injEq, Prod.mk.injEq] at ht'; rcases ht' with ⟨rfl, rfl⟩
  exact ⟨fun e he h => hk0e ▸ congrArg Prod.fst (huniq e he e0 he0m h),
    fun e he h => hk1e ▸ congrArg Prod.fst (huniq e he e1 he1m h),
    fun e he h => congrArg Prod.snd (roSteps_fst_inj hnd he he0m (h.trans hk0e.symm)),
    fun e he h => congrArg Prod.snd (roSteps_fst_inj hnd he he1m (h.trans hk1e.symm))⟩

private theorem coTracked_step_le {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} {α : Type} {prog : FunctionOracleComp Bool α} {Q : ℕ}
    (hQ : prog.IsQueryBounded Q) {st : COTrackedState × Bool} {r : α}
    {st' : COTrackedState × Bool}
    (hmem : (r, st') ∈
      (ProbOracleComp.runWith (F.coTrackedHandler msgLen d keys m0 m1) prog st).support) :
    st'.1.step ≤ st.1.step + Q := by
  induction hQ generalizing st r st' with
  | pure a n =>
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hmem
    cases hmem; exact Nat.le_add_right _ _
  | liftBind q cont n hq ih =>
    cases q with
    | inl m =>
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_eq_run_interpret,
        OracleComp.run_interpret_query, OracleComp.sumHandler_inl] at hmem
      simp only [StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨x, _, hx⟩
      exact (ih x hx).trans (by simp)
    | inr req =>
      rw [ProbOracleComp.runWith_bind,
        show OracleComp.query (Sum.inr req) = ProbOracleComp.query req from rfl,
        ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨r0, st0⟩, hr0, hrest⟩
      have hstep0 : st0.1.step = st.1.step + 1 := by
        rcases req with ⟨b, w⟩; cases b
        · simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte,
            PMF.mem_support_map_iff] at hr0
          rcases hr0 with ⟨⟨_, _, _⟩, _, he⟩; cases he; rfl
        · simp only [coTrackedHandler, ↓reduceIte, PMF.mem_support_map_iff] at hr0
          rcases hr0 with ⟨⟨_, _, _⟩, _, he⟩; cases he; rfl
      have hle := ih r0 hrest
      simp only [Sum.elim_inr] at hq hle ⊢
      omega

private def coCutMatch (idx0 idx1 : ℕ) (t : COTrackedState × Bool) (c : COCutState) : Prop :=
  c.step = t.1.step ∧
  c.roCache = t.1.sim.roCache ∧
  c.otUsed = t.1.sim.otUsed ∧
  c.otQueried = t.1.sim.otQueried ∧
  (t.1.sim.otQueried = false →
    c.ct0 = t.1.sim.pend0.map Prod.snd ∧ c.ct1 = t.1.sim.pend1.map Prod.snd) ∧
  (∀ w0, (w0, idx0) ∈ t.1.roSteps → c.cap0 = some w0) ∧
  (∀ w1, (w1, idx1) ∈ t.1.roSteps → c.cap1 = some w1) ∧
  (t.1.sim.otUsed = false →
    (∀ w0, (w0, idx0) ∈ t.1.roSteps → c.ans0 = coLookup t.1.sim.roCache w0) ∧
    ((∀ e ∈ t.1.roSteps, e.2 ≠ idx0) → c.ans0 = none) ∧
    (∀ w1, (w1, idx1) ∈ t.1.roSteps → c.ans1 = coLookup t.1.sim.roCache w1) ∧
    ((∀ e ∈ t.1.roSteps, e.2 ≠ idx1) → c.ans1 = none))

private theorem coCutMatch_init (idx0 idx1 : ℕ) :
    coCutMatch idx0 idx1 (coTrackedInit, false) COCutState.init := by
  simp [coCutMatch, coTrackedInit, COCutState.init]

private theorem tsum_map_le_map {α β γ : Type*} (μ : PMF α) (ft : α → β) (fc : α → γ)
    (f : β → ENNReal) (g : γ → ENNReal)
    (h : ∀ x ∈ μ.support, f (ft x) ≤ g (fc x)) :
    (∑' b, (μ.map ft) b * f b) ≤ (∑' c, (μ.map fc) c * g c) := by
  have h1 : (∑' b, (μ.map ft) b * f b) = ∑' a, μ a * f (ft a) := by
    simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]; exact tsum_congr fun a => by simp [ite_mul]
  have h2 : (∑' c, (μ.map fc) c * g c) = ∑' a, μ a * g (fc a) := by
    simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]; exact tsum_congr fun a => by simp [ite_mul]
  rw [h1, h2]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · exact mul_le_mul_right (h a ha) _
  · have hz : μ a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [hz]

private theorem coCutMatch_roFresh {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    {w ans : List Bool} {idx0 idx1 : ℕ} {t : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a t) (hm : coCutMatch idx0 idx1 t c)
    (hl : coLookup t.1.sim.roCache w = none) (hneIdx : idx0 ≠ idx1)
    {sim' : COSimState} {b' : Bool}
    (hsim' : sim' = ⟨(w, ans) :: t.1.sim.roCache, t.1.sim.otUsed, t.1.sim.pend0,
      t.1.sim.pend1, t.1.sim.otQueried⟩) :
    let t' : COTrackedState × Bool :=
      (⟨sim', t.1.step + 1, (w, t.1.step) :: t.1.roSteps, t.1.otTarget⟩, b')
    let c' : COCutState := ⟨c.step + 1, (w, ans) :: c.roCache, c.otUsed, c.ct0, c.ct1,
      c.otQueried,
      if (c.step == idx0) && !c.otUsed then some ans else c.ans0,
      if !(c.step == idx0) && (c.step == idx1) && !c.otUsed then some ans else c.ans1,
      if c.step == idx0 then some w else c.cap0,
      if !(c.step == idx0) && (c.step == idx1) then some w else c.cap1⟩
    coCutMatch idx0 idx1 t' c' := by
  subst hsim'
  rcases hst with ⟨_, hlt, hmap, _, _, _, _, _, _, _⟩
  rcases hm with ⟨hstep, hrc, hu, hq, hct, hcap0, hcap1, hans⟩
  have hnotin : w ∉ t.1.roSteps.map Prod.fst := by
    rw [hmap]; exact (coLookup_none_iff_not_mem_map_fst _ _).mp hl
  have hcol_ne (w0 : List Bool) (hw0 : w0 ∈ t.1.roSteps.map Prod.fst) :
      coLookup ((w, ans) :: t.1.sim.roCache) w0 = coLookup t.1.sim.roCache w0 := by
    have hne : w0 ≠ w := fun h => hnotin (h ▸ hw0)
    rw [coLookup_cons, Function.update_of_ne hne]
  refine ⟨by simp [hstep], by simp [hrc], hu, hq, hct, fun w0 hw0 => ?_, fun w1 hw1 => ?_,
    fun huf => ?_⟩
  · rcases List.mem_cons.mp hw0 with heq | he'
    · cases heq; simp [hstep]
    · simp [hstep, beq_false_of_ne (hlt _ he').ne', hcap0 w0 he']
  · rcases List.mem_cons.mp hw1 with heq | he'
    · cases heq; simp [hstep, hneIdx.symm]
    · simp [hstep, beq_false_of_ne (hlt _ he').ne', hcap1 w1 he']
  · have hufc : c.otUsed = false := hu.trans huf
    refine ⟨fun w0 hw0 => ?_, fun hall => ?_, fun w1 hw1 => ?_, fun hall => ?_⟩
    · rcases List.mem_cons.mp hw0 with heq | he'
      · cases heq; simp [hstep, hufc, coLookup_cons]
      · simp [hstep, beq_false_of_ne (hlt _ he').ne', (hans huf).1 w0 he',
          (hcol_ne w0 (List.mem_map_of_mem he')).symm]
    · have hb0 : (c.step == idx0) = false :=
        hstep ▸ beq_false_of_ne (hall (w, t.1.step) (List.mem_cons_self ..))
      simp [hb0, (hans huf).2.1 fun e he => hall e (List.mem_cons_of_mem _ he)]
    · rcases List.mem_cons.mp hw1 with heq | he'
      · cases heq; simp [hstep, hneIdx.symm, hufc, coLookup_cons]
      · simp [hstep, beq_false_of_ne (hlt _ he').ne', (hans huf).2.2.1 w1 he',
          (hcol_ne w1 (List.mem_map_of_mem he')).symm]
    · have hb1 : (c.step == idx1) = false :=
        hstep ▸ beq_false_of_ne (hall (w, t.1.step) (List.mem_cons_self ..))
      simp [hb1, (hans huf).2.2.2 fun e he => hall e (List.mem_cons_of_mem _ he)]

private theorem coTrackedHandler_ro_eq_map_fresh {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} {m0 m1 w : List Bool} {st : COTrackedState × Bool}
    (hl : coLookup st.1.sim.roCache w = none)
    (hnot : (st.1.sim.otUsed && !st.1.sim.otQueried) = false ∨
      ((∀ p0, st.1.sim.pend0 = some p0 → w ≠ p0.1) ∧
        (∀ p1, st.1.sim.pend1 = some p1 → w ≠ p1.1))) :
    F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st =
      (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map fun ans =>
        (ans, ⟨⟨(w, ans) :: st.1.sim.roCache, st.1.sim.otUsed, st.1.sim.pend0, st.1.sim.pend1,
          st.1.sim.otQueried⟩, st.1.step + 1, (w, st.1.step) :: st.1.roSteps, st.1.otTarget⟩,
          st.2) := by
  have hstep_eq : coSimROStep msgLen w st.1.sim = coSimROFresh msgLen w st.1.sim := by
    unfold coSimROStep; rw [hl]; simp only [Option.elim_none]
    rcases hnot with hf | ⟨hne0, hne1⟩
    · simp [hf]
    · by_cases hc : st.1.sim.otUsed && !st.1.sim.otQueried
      · simp only [hc, ↓reduceIte]
        cases h0 : st.1.sim.pend0 <;> cases h1 : st.1.sim.pend1 <;>
          simp only [Option.elim_none, Option.elim_some]
        · simp [beq_false_of_ne (hne1 _ h1)]
        · simp [beq_false_of_ne (hne0 _ h0)]
        · simp [beq_false_of_ne (hne0 _ h0), beq_false_of_ne (hne1 _ h1)]
      · simp [hc]
  simp only [coTrackedHandler, ↓reduceIte, hl, Option.isNone_none, coSimJointHandler, coSimStep]
  rw [hstep_eq]
  simp only [coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
    PMF.pure_map, PMF.bind_map, Function.comp_def, PMF.map_bind]
  rfl

private theorem coCutStep_ro_eq_map_fresh {msgLen : ℕ} {d : F.Desc} {idx0 idx1 : ℕ}
    {m0 m1 w : List Bool} {c : COCutState} (hl : coLookup c.roCache w = none)
    (hc : (c.otUsed && !c.otQueried) = false ∨ (c.step ≠ idx0 ∧ c.step ≠ idx1) ∨
      (c.ct0 = none ∧ c.ct1 = none)) :
    ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (true, w) c) =
      (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map fun ans =>
        (ans, ⟨c.step + 1, (w, ans) :: c.roCache, c.otUsed, c.ct0, c.ct1, c.otQueried,
          if (c.step == idx0) && !c.otUsed then some ans else c.ans0,
          if !(c.step == idx0) && (c.step == idx1) && !c.otUsed then some ans else c.ans1,
          if c.step == idx0 then some w else c.cap0,
          if !(c.step == idx0) && (c.step == idx1) then some w else c.cap1⟩) := by
  simp only [coCutStep, ↓reduceIte, coCutROStep, hl, Option.elim_none]
  rcases hc with hcond | ⟨hn0, hn1⟩ | ⟨hct0, hct1⟩
  · by_cases h0 : c.step == idx0
    · simp only [h0, ↓reduceIte, coCutROAt, hcond, Bool.false_eq_true, ProbComp.eval_bind,
        BitString.eval_sampleList, ProbComp.eval_pure]
      refine congrArg _ (funext fun ans => ?_); simp
    · by_cases h1 : c.step == idx1
      · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, coCutROAt, hcond, ProbComp.eval_bind,
          BitString.eval_sampleList, ProbComp.eval_pure]
        refine congrArg _ (funext fun ans => ?_); simp
      · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
          BitString.eval_sampleList, ProbComp.eval_pure]
        refine congrArg _ (funext fun ans => ?_); simp
  · have hb0 : (c.step == idx0) = false := beq_false_of_ne hn0
    have hb1 : (c.step == idx1) = false := beq_false_of_ne hn1
    simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false,
      Bool.true_and, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
    rfl
  · by_cases hcond : c.otUsed && !c.otQueried
    · have hu : c.otUsed = true := ((Bool.and_eq_true _ _).mp hcond).1
      by_cases h0 : c.step == idx0
      · simp [coCutROAt, hct0, h0, hu]
      · by_cases h1 : c.step == idx1
        · simp [coCutROAt, hct1, h0, h1, hu]
        · simp [h0, h1]
    · have hf : (c.otUsed && !c.otQueried) = false := Bool.eq_false_iff.mpr hcond
      by_cases h0 : c.step == idx0 <;> by_cases h1 : c.step == idx1 <;>
        simp [coCutROAt, hf, h0, h1]

private theorem coTracked_coCut_zero_of_notOk {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    {m0 m1 : List Bool} {idx0 idx1 : ℕ} [DecidablePred (coPairOk idx0 idx1)]
    {st : COTrackedState × Bool} {req : Bool × List Bool}
    (f : List Bool × COTrackedState × Bool → ENNReal) (rhs : ENNReal)
    (hnot : ∀ p ∈
      (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st).support,
      ¬ coPairOk idx0 idx1 p.2.1) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤ rhs := by
  classical
  refine le_trans (le_of_eq (tsum_eq_zero_iff.mpr fun p => ?_)) bot_le
  by_cases hp : p ∈ (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st).support
  · simp [hnot p hp]
  · have hz : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st p = 0 := by
      simpa [PMF.mem_support_iff] using hp
    simp [hz]

private theorem coTracked_coCut_pure_le {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} {idx0 idx1 : ℕ} [DecidablePred (coPairOk idx0 idx1)]
    {req : Bool × List Bool} {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) {ans : List Bool}
    {t' : COTrackedState × Bool} {c' : COCutState}
    (htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st = PMF.pure (ans, t'))
    (hcu : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req c) = PMF.pure (ans, c'))
    (hm' : coPairOk idx0 idx1 t'.1 → coCutMatch idx0 idx1 t' c')
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req c) q * g q) := by
  rw [htr, hcu]
  simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
  split_ifs with hok
  · exact hstep ans t' c' (F.coTrackedHandler_inv_preserve ha req hst
      (htr ▸ (PMF.mem_support_pure_iff _ _).mpr rfl)) hok (hm' hok)
  · exact bot_le

private theorem coTracked_coCut_step_ro_active_k (isZero : Bool) {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 k0 k1 : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)] (hneIdx : idx0 ≠ idx1)
    (hmLen : (if isZero then m0 else m1).length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (hl : coLookup st.1.sim.roCache (if isZero then k0 else k1) = none)
    (hcond : (st.1.sim.otUsed && !st.1.sim.otQueried) = true)
    (ht : st.1.otTarget = some (k0, k1))
    (hs : st.1.step = if isZero then idx0 else idx1)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1
        (true, if isZero then k0 else k1) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1
        (true, if isZero then k0 else k1) c) q * g q) := by
  obtain ⟨hu, hqf⟩ : st.1.sim.otUsed = true ∧ st.1.sim.otQueried = false := by simpa using hcond
  have ⟨hsim, hlt, _, _, _, _, _, htar, _, _⟩ := hst
  rcases hm with ⟨hcstep, hcrc, hcu, hcq, hct, hcap0, hcap1, _⟩
  obtain ⟨_, hne, _, _, _, fp0, fp1, fc0, fc1⟩ := htar k0 k1 ht
  set k := if isZero then k0 else k1
  set m := if isZero then m0 else m1
  obtain ⟨ct, hpend⟩ :
      ∃ ct, (if isZero then st.1.sim.pend0 else st.1.sim.pend1) = some (k, ct) := by
    cases isZero
    · rcases h1 : st.1.sim.pend1 with _ | p1
      · exact absurd (fc1 h1) (by simpa [k] using congrArg Option.isSome hl)
      · exact ⟨p1.2, congrArg some (Prod.ext (fp1 p1 h1) rfl)⟩
    · rcases h0 : st.1.sim.pend0 with _ | p0
      · exact absurd (fc0 h0) (by simpa [k] using congrArg Option.isSome hl)
      · exact ⟨p0.2, congrArg some (Prod.ext (fp0 p0 h0) rfl)⟩
  have hct_eq : (if isZero then c.ct0 else c.ct1) = some ct := by
    cases isZero <;> simp only [↓reduceIte, Bool.false_eq_true] at hpend ⊢ <;> simp [hct hqf, hpend]
  have hhoq : st.2 = false := hsim.2.2.2.2.2.symm.trans hqf
  have hstep_ro := coSimROStep_eq_queryPend_of_hit isZero (msgLen := msgLen) hl hu hqf hpend
    fun hiz p0 h0 h => by
      subst hiz
      exact hne (h.trans (fp0 p0 h0)).symm
  have htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, k) st =
      PMF.pure (Cslib.BitString.listXor msgLen [ct, m],
        (⟨⟨(k, Cslib.BitString.listXor msgLen [ct, m]) :: st.1.sim.roCache, true,
          if isZero then none else st.1.sim.pend0, if isZero then st.1.sim.pend1 else none, true⟩,
          st.1.step + 1, (k, st.1.step) :: st.1.roSteps, st.1.otTarget⟩, true)) := by
    simp only [coTrackedHandler, ↓reduceIte, hl, Option.isNone_none, coSimJointHandler, coSimStep,
      hstep_ro, coSimROQueryPend, simQueryOT, coIdealOTHandler, hhoq, hu,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure]
    cases isZero <;>
      simp [m, List.take_of_length_le (by simpa [m] using hmLen.le)]
  have hcu_pure : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (true, k) c) =
      PMF.pure (Cslib.BitString.listXor msgLen [ct, m],
        ⟨c.step + 1, (k, Cslib.BitString.listXor msgLen [ct, m]) :: c.roCache, true, c.ct0, c.ct1,
          true, c.ans0, c.ans1,
          if isZero then some k else c.cap0, if isZero then c.cap1 else some k⟩) := by
    have hcut_ro : coCutROStep msgLen idx0 idx1 m0 m1 k c =
        coCutROAt msgLen m k c (if isZero then c.ct0 else c.ct1) isZero := by
      cases isZero <;> simp [coCutROStep, hcrc, hl, hcstep, hs, hneIdx.symm, m]
    simp only [coCutStep, ↓reduceIte, hcut_ro, coCutROAt, hcu, hcq, hu, hqf, Bool.not_false,
      Bool.and_self, hct_eq, Option.elim_some, ProbComp.eval_pure]
  have hcap_cons {idx : ℕ} {cap : Option (List Bool)}
      (hcap : ∀ w, (w, idx) ∈ st.1.roSteps → cap = some w) (b : Bool)
      (hb : b = true ↔ st.1.step = idx) (w : List Bool)
      (hw : (w, idx) ∈ (k, st.1.step) :: st.1.roSteps) : (if b then some k else cap) = some w := by
    rcases List.mem_cons.mp hw with heq | he'
    · cases heq
      simp [hb.mpr rfl]
    · have hbf : b = false := Bool.eq_false_iff.mpr fun h => (hlt (w, idx) he').ne' (hb.mp h)
      simpa [hbf] using hcap w he'
  refine F.coTracked_coCut_pure_le ha hst htr hcu_pure (fun _ => ?_) f g hstep
  refine ⟨by simp [hcstep], by simp [hcrc], rfl, rfl, by simp,
    hcap_cons hcap0 isZero (by cases isZero <;> simp [hs, hneIdx.symm]),
    fun w1 hw1 => by
      have h1 := hcap_cons hcap1 (!isZero) (by cases isZero <;> simp [hs, hneIdx]) w1 hw1
      cases isZero <;> simpa using h1,
    by simp⟩

private theorem coTracked_coCut_roFresh_map_le {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)] (hneIdx : idx0 ≠ idx1)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (hl : coLookup st.1.sim.roCache w = none)
    (hnot : (st.1.sim.otUsed && !st.1.sim.otQueried) = false ∨
      ((∀ p0, st.1.sim.pend0 = some p0 → w ≠ p0.1) ∧
       (∀ p1, st.1.sim.pend1 = some p1 → w ≠ p1.1)))
    (hc : (c.otUsed && !c.otQueried) = false ∨ (c.step ≠ idx0 ∧ c.step ≠ idx1) ∨
      (c.ct0 = none ∧ c.ct1 = none))
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (true, w) c) q * g q) := by
  classical
  have htr := F.coTrackedHandler_ro_eq_map_fresh (msgLen := msgLen) (a := a) (m0 := m0)
    (m1 := m1) hl hnot
  rw [htr, F.coCutStep_ro_eq_map_fresh (hm.2.1 ▸ hl) hc]
  refine tsum_map_le_map _ _ _ _ _ fun ans hans => ?_
  by_cases hok : coPairOk idx0 idx1 ⟨⟨(w, ans) :: st.1.sim.roCache, st.1.sim.otUsed,
      st.1.sim.pend0, st.1.sim.pend1, st.1.sim.otQueried⟩, st.1.step + 1,
      (w, st.1.step) :: st.1.roSteps, st.1.otTarget⟩
  · simp only [eq_true hok, ↓reduceIte]
    exact hstep ans _ _ (F.coTrackedHandler_inv_ro (m0 := m0) (m1 := m1) ha hst (by
      rw [htr, PMF.mem_support_map_iff]; exact ⟨ans, hans, rfl⟩)) hok
      (F.coCutMatch_roFresh hst hm hl hneIdx rfl)
  · simp only [eq_false hok, ↓reduceIte]; exact bot_le

private theorem coTracked_coCut_step_ro_active_le {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)]
    (hneIdx : idx0 ≠ idx1) (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (hl : coLookup st.1.sim.roCache w = none)
    (hcond : (st.1.sim.otUsed && !st.1.sim.otQueried) = true)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (true, w) c) q * g q) := by
  classical
  have hu : st.1.sim.otUsed = true := ((Bool.and_eq_true _ _).mp hcond).1
  cases ht0 : st.1.otTarget with
  | none =>
    have ⟨hn0, hn1, hqf⟩ := hst.2.2.2.2.2.2.2.2.1 hu ht0
    have ⟨hct0, hct1⟩ := hm.2.2.2.2.1 hqf
    rw [hn0] at hct0; rw [hn1] at hct1
    have hne : (∀ p0, st.1.sim.pend0 = some p0 → w ≠ p0.1) ∧
        (∀ p1, st.1.sim.pend1 = some p1 → w ≠ p1.1) :=
      ⟨fun _ h => by simp [hn0] at h, fun _ h => by simp [hn1] at h⟩
    exact F.coTracked_coCut_roFresh_map_le ha hneIdx hst hm hl (Or.inr hne)
      (Or.inr (Or.inr ⟨hct0, hct1⟩)) f g hstep
  | some pk =>
    rcases pk with ⟨k0, k1⟩
    have ht : st.1.otTarget = some (k0, k1) := ht0
    have hmem_ro : ∀ p ∈
        (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st).support,
        (w, st.1.step) ∈ p.2.1.roSteps ∧ p.2.1.otTarget = some (k0, k1) := fun p hp => by
      simp only [coTrackedHandler, ↓reduceIte, hl, Option.isNone_none,
        PMF.mem_support_map_iff] at hp
      rcases hp with ⟨⟨_, _, _⟩, _, he⟩; cases he; exact ⟨List.mem_cons_self .., ht⟩
    by_cases hwk0 : w = k0
    · subst hwk0
      by_cases hs0 : st.1.step = idx0
      · exact F.coTracked_coCut_step_ro_active_k true ha hneIdx hm0 hst hm hl hcond ht hs0 f g hstep
      · exact F.coTracked_coCut_zero_of_notOk f _ fun p hp ⟨_, hok⟩ =>
          hs0 ((hok w k1 (hmem_ro p hp).2).2.2.1 _ (hmem_ro p hp).1 rfl)
    · by_cases hwk1 : w = k1
      · subst hwk1
        by_cases hs1 : st.1.step = idx1
        · exact F.coTracked_coCut_step_ro_active_k false ha hneIdx hm1 hst hm hl hcond ht hs1 f g
            hstep
        · exact F.coTracked_coCut_zero_of_notOk f _ fun p hp ⟨_, hok⟩ =>
            hs1 ((hok k0 w (hmem_ro p hp).2).2.2.2 _ (hmem_ro p hp).1 rfl)
      · by_cases hs0 : st.1.step = idx0
        · exact F.coTracked_coCut_zero_of_notOk f _ fun p hp ⟨_, hok⟩ =>
            hwk0 ((hok k0 k1 (hmem_ro p hp).2).1 _ (hmem_ro p hp).1 hs0)
        · by_cases hs1 : st.1.step = idx1
          · exact F.coTracked_coCut_zero_of_notOk f _ fun p hp ⟨_, hok⟩ =>
              hwk1 ((hok k0 k1 (hmem_ro p hp).2).2.1 _ (hmem_ro p hp).1 hs1)
          · have ⟨_, _, _, _, _, fp0, fp1, _, _⟩ := hst.2.2.2.2.2.2.2.1 k0 k1 ht
            have hne : (∀ p0, st.1.sim.pend0 = some p0 → w ≠ p0.1) ∧
                (∀ p1, st.1.sim.pend1 = some p1 → w ≠ p1.1) :=
              ⟨fun p0 h0 => by simpa [fp0 p0 h0] using hwk0,
                fun p1 h1 => by simpa [fp1 p1 h1] using hwk1⟩
            exact F.coTracked_coCut_roFresh_map_le ha hneIdx hst hm hl (Or.inr hne)
              (Or.inr (Or.inl ⟨by rw [hm.1]; exact hs0, by rw [hm.1]; exact hs1⟩)) f g hstep

private theorem coTracked_coCut_step_ro_le {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 w : List Bool} {idx0 idx1 : ℕ} [DecidablePred (coPairOk idx0 idx1)]
    (hneIdx : idx0 ≠ idx1) (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (true, w) c) q * g q) := by
  cases hl : coLookup st.1.sim.roCache w with
  | some ans =>
    have htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st =
        PMF.pure (ans, (⟨st.1.sim, st.1.step + 1, st.1.roSteps, st.1.otTarget⟩, st.2)) := by
      simp only [coTrackedHandler, ↓reduceIte, hl, Option.isNone_some, coSimJointHandler,
        coSimStep, coSimROStep, Option.elim_some, ProbOracleComp.runWith_pure, PMF.pure_map]
      rfl
    have hcu : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (true, w) c) =
        PMF.pure (ans, ⟨c.step + 1, c.roCache, c.otUsed, c.ct0, c.ct1, c.otQueried, c.ans0,
          c.ans1, c.cap0, c.cap1⟩) := by
      simp only [coCutStep, ↓reduceIte, coCutROStep, hm.2.1 ▸ hl, Option.elim_some,
        ProbComp.eval_pure]
    exact F.coTracked_coCut_pure_le ha hst htr hcu
      (fun _ => ⟨by simp [hm.1], hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩) f g hstep
  | none =>
    by_cases hcond : st.1.sim.otUsed && !st.1.sim.otQueried
    · exact F.coTracked_coCut_step_ro_active_le ha hneIdx hm0 hm1 hst hm hl hcond f g hstep
    · have hcf : (st.1.sim.otUsed && !st.1.sim.otQueried) = false := Bool.eq_false_iff.mpr hcond
      have hccf : (c.otUsed && !c.otQueried) = false := by
        simpa [hm.2.2.1, hm.2.2.2.1] using hcf
      exact F.coTracked_coCut_roFresh_map_le ha hneIdx hst hm hl (Or.inl hcf) (Or.inl hccf)
        f g hstep

private theorem coCut_ans_eq_coLookup {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    {idx0 idx1 : ℕ} {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (huf : st.1.sim.otUsed = false) {k0 k1 : List Bool}
    (hok : coPairOk idx0 idx1 ⟨st.1.sim, st.1.step + 1, st.1.roSteps, some (k0, k1)⟩) :
    c.ans0 = coLookup st.1.sim.roCache k0 ∧ c.ans1 = coLookup st.1.sim.roCache k1 := by
  rcases hst with ⟨_, hlt, hmap, _, _, _, _, _, _, _⟩
  have ⟨h0, h1, h2, h3⟩ := hok.2 k0 k1 rfl
  have ⟨ha0, hna0, ha1, hna1⟩ := hm.2.2.2.2.2.2.2 huf
  have key (idx : ℕ) (k : List Bool) (ans : Option (List Bool))
      (he : ∀ e ∈ st.1.roSteps, e.2 = idx → e.1 = k)
      (hk : ∀ e ∈ st.1.roSteps, e.1 = k → e.2 = idx)
      (hsome : ∀ w, (w, idx) ∈ st.1.roSteps → ans = coLookup st.1.sim.roCache w)
      (hnone : (∀ e ∈ st.1.roSteps, e.2 ≠ idx) → ans = none) :
      ans = coLookup st.1.sim.roCache k := by
    cases hcol : coLookup st.1.sim.roCache k with
    | none =>
      have hnotin : k ∉ st.1.roSteps.map Prod.fst := by
        rw [hmap]; exact (coLookup_none_iff_not_mem_map_fst _ _).mp hcol
      exact hnone fun e hem heidx => hnotin (he e hem heidx ▸ List.mem_map_of_mem hem)
    | some v =>
      have hmem : k ∈ st.1.roSteps.map Prod.fst := by
        rw [hmap, ← coLookup_isSome_iff_mem_map_fst, hcol]; rfl
      rcases List.mem_map.mp hmem with ⟨e, hem, rfl⟩
      have heq : e.2 = idx := hk e hem rfl
      rw [hsome e.1 (heq ▸ hem), hcol]
  exact ⟨key idx0 k0 c.ans0 h0 h2 ha0 hna0, key idx1 k1 c.ans1 h1 h3 ha1 hna1⟩

private theorem coTracked_coCut_step_ot_active_nn {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)] {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (huf : st.1.sim.otUsed = false) (his : F.isElem (d, w) = true)
    (hl0 : coLookup st.1.sim.roCache (F.smul (d, a.val, w)) = none)
    (hl1 : coLookup st.1.sim.roCache
      (F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d)))) = none)
    (hokp : coPairOk idx0 idx1 ⟨st.1.sim, st.1.step + 1, st.1.roSteps,
      some (F.smul (d, a.val, w),
        F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d))))⟩)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) q * g q) := by
  classical
  have ⟨hans0, hans1⟩ := F.coCut_ans_eq_coLookup hst hm huf hokp
  have hoq0 : st.2 = false := hst.1.2.2.2.2.2.symm.trans (hst.1.2.2.2.2.1 huf).2.2
  rcases hm with ⟨hcstep, hcrc, hcu, hcq, _, hcap0, hcap1, _⟩
  let μ := (ProbComp.eval (Cslib.BitString.sampleList msgLen)).bind fun c0 =>
    (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map fun c1 => (c0, c1)
  have htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st =
      μ.map fun p => (coSimEncCt p.1 p.2,
        (⟨⟨st.1.sim.roCache, true, some (F.smul (d, a.val, w), p.1),
          some (F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d))), p.2),
          false⟩, st.1.step + 1, st.1.roSteps,
          some (F.smul (d, a.val, w),
            F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d))))⟩, false)) := by
    simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, coSimJointHandler, coSimStep,
      coSimOTStep, huf, his, coKeysOfExp, encNat_apply, ofBits_bits, hl0, hl1, Option.elim_none,
      Bool.not_false, Bool.and_self, coSimOTFresh, liftSampleBits, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
      PMF.pure_map, PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.map_comp, hoq0, μ]
    rfl
  have hcu0 : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) =
      μ.map fun p => (coSimEncCt p.1 p.2,
        ⟨c.step + 1, c.roCache, true, some p.1, some p.2, false,
          c.ans0, c.ans1, c.cap0, c.cap1⟩) := by
    simp only [coCutStep, Bool.false_eq_true, ↓reduceIte, coCutOTStep, hcu ▸ huf, his,
      hans0 ▸ hl0, hans1 ▸ hl1, Option.elim_none, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, Function.comp_def, PMF.map_bind, PMF.map_comp, μ]
    rfl
  rw [htr, hcu0]
  refine tsum_map_le_map _ _ _ _ _ fun p hp => ?_
  split_ifs with hok
  · have hmem := htr ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨p, hp, rfl⟩
    exact hstep _ _ _ (F.coTrackedHandler_inv_ot ha hst hmem) hok
      ⟨by simp [hcstep], hcrc, rfl, rfl, by simp, hcap0, hcap1, fun h => by simp at h⟩
  · exact bot_le

private theorem coTracked_coCut_ot_active_map_le {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)]
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st)
    {trMap : List Bool → List Bool × COTrackedState × Bool}
    {cuMap : List Bool → List Bool × COCutState}
    (htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st =
      (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map trMap)
    (hcu0 : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) =
      (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map cuMap)
    (hm : ∀ x, coPairOk idx0 idx1 (trMap x).2.1 →
      (cuMap x).1 = (trMap x).1 ∧ coCutMatch idx0 idx1 (trMap x).2 (cuMap x).2)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) q * g q) := by
  classical
  rw [htr, hcu0]
  refine tsum_map_le_map _ _ _ _ _ fun x hx => ?_
  split_ifs with hok
  · have hmem := htr ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
    rcases hm x hok with ⟨h1, h2⟩
    have hs := hstep (trMap x).1 (trMap x).2 (cuMap x).2
      (F.coTrackedHandler_inv_ot ha hst hmem) hok h2
    rw [Prod.mk.eta] at hs
    rw [← h1, Prod.mk.eta] at hs
    exact hs
  · exact bot_le

private theorem coTracked_coCut_step_ot_active_one (choose1 : Bool) {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w eKnown : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)]
    (hmLen : (if choose1 then m1 else m0).length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (huf : st.1.sim.otUsed = false) (his : F.isElem (d, w) = true)
    (hl0 : coLookup st.1.sim.roCache (F.smul (d, a.val, w)) =
      if choose1 then none else some eKnown)
    (hl1 : coLookup st.1.sim.roCache
      (F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d)))) =
      if choose1 then some eKnown else none)
    (hokp : coPairOk idx0 idx1 ⟨st.1.sim, st.1.step + 1, st.1.roSteps,
      some (F.smul (d, a.val, w),
        F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d))))⟩)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) q * g q) := by
  have ⟨hans0, hans1⟩ := F.coCut_ans_eq_coLookup hst hm huf hokp
  have hoq0 : st.2 = false := hst.1.2.2.2.2.2.symm.trans (hst.1.2.2.2.2.1 huf).2.2
  rcases hm with ⟨hcstep, hcrc, hcu, hcq, _, hcap0, hcap1, _⟩
  set k0 := F.smul (d, a.val, w)
  set k1 := F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d)))
  set ctKnown := Cslib.BitString.listXor msgLen [eKnown, if choose1 then m1 else m0]
  have htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st =
      (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map fun cFresh =>
        (coSimEncCt (if choose1 then cFresh else ctKnown) (if choose1 then ctKnown else cFresh),
          (⟨⟨st.1.sim.roCache, true,
            if choose1 then some (k0, cFresh) else none,
            if choose1 then none else some (k1, cFresh), true⟩,
            st.1.step + 1, st.1.roSteps, some (k0, k1)⟩, true)) := by
    cases choose1 <;>
      simp only [↓reduceIte, Bool.false_eq_true] at hmLen hl0 hl1 ⊢ <;>
      simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, coSimJointHandler, coSimStep,
        coSimOTStep, huf, his, coKeysOfExp, encNat_apply, ofBits_bits, hl0, hl1, Option.elim_none,
        Option.elim_some, Bool.not_false, Bool.and_self, coSimOTPend, liftSampleBits, simQueryOT,
        coIdealOTHandler, hoq0, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        BitString.eval_sampleList, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, show ([true] == [true]) = true from rfl,
        show (([] : List Bool) == [true]) = false from rfl, Prod.map_apply, id_eq,
        List.take_of_length_le hmLen.le, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
        PMF.bind_map, Function.comp_def, PMF.map_bind, k0, k1, ctKnown] <;>
      rfl
  have hcu0 : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) =
      (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map fun cFresh =>
        (coSimEncCt (if choose1 then cFresh else ctKnown) (if choose1 then ctKnown else cFresh),
          ⟨c.step + 1, c.roCache, true,
            if choose1 then some cFresh else c.ct0, if choose1 then c.ct1 else some cFresh,
            true, c.ans0, c.ans1, c.cap0, c.cap1⟩) := by
    cases choose1 <;>
      simp only [coCutStep, Bool.false_eq_true, ↓reduceIte, coCutOTStep, hcu ▸ huf, his,
        hans0 ▸ hl0, hans1 ▸ hl1, Option.elim_none, Option.elim_some, ProbComp.eval_bind,
        BitString.eval_sampleList, ProbComp.eval_pure, ctKnown] <;>
      rfl
  exact F.coTracked_coCut_ot_active_map_le ha hst htr hcu0
    (fun _ _ => ⟨rfl, ⟨by simp [hcstep], hcrc, rfl, rfl, by simp, hcap0, hcap1, by simp⟩⟩)
    f g hstep

private theorem coTracked_coCut_step_ot_active_ss {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w e0 e1 : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)] (hm0 : m0.length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (huf : st.1.sim.otUsed = false) (his : F.isElem (d, w) = true)
    (hl0 : coLookup st.1.sim.roCache (F.smul (d, a.val, w)) = some e0)
    (hl1 : coLookup st.1.sim.roCache
      (F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d)))) = some e1)
    (hokp : coPairOk idx0 idx1 ⟨st.1.sim, st.1.step + 1, st.1.roSteps,
      some (F.smul (d, a.val, w),
        F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d))))⟩)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) q * g q) := by
  have ⟨hans0, hans1⟩ := F.coCut_ans_eq_coLookup hst hm huf hokp
  have hoq0 : st.2 = false := hst.1.2.2.2.2.2.symm.trans (hst.1.2.2.2.2.1 huf).2.2
  have htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st =
      PMF.pure (coSimEncCt (Cslib.BitString.listXor msgLen [e0, m0])
          (Cslib.BitString.listXor msgLen [e1, []]),
        (⟨⟨st.1.sim.roCache, true, none, none, true⟩, st.1.step + 1, st.1.roSteps,
          some (F.smul (d, a.val, w),
            F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d))))⟩, true)) := by
    simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, coSimJointHandler, coSimStep,
      coSimOTStep, huf, his, coKeysOfExp, encNat_apply, ofBits_bits, hl0, hl1, Option.elim_some,
      Bool.not_false, Bool.and_self, coSimOTBothCached, simQueryOT, coIdealOTHandler, hoq0,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, show (([] : List Bool) == [true]) = false from rfl,
      Prod.map_apply, id_eq, List.take_of_length_le hm0.le, ProbComp.eval_pure, PMF.pure_map,
      PMF.pure_bind]
  have hcu0 : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) =
      PMF.pure (coSimEncCt (Cslib.BitString.listXor msgLen [e0, m0])
          (Cslib.BitString.listXor msgLen [e1, []]),
        ⟨c.step + 1, c.roCache, true, c.ct0, c.ct1, true, c.ans0, c.ans1, c.cap0, c.cap1⟩) := by
    simp only [coCutStep, Bool.false_eq_true, ↓reduceIte, coCutOTStep, hm.2.2.1 ▸ huf, his,
      hans0 ▸ hl0, hans1 ▸ hl1, Option.elim_some, ProbComp.eval_pure]
  exact F.coTracked_coCut_pure_le ha hst htr hcu0
    (fun _ => ⟨by simp [hm.1], hm.2.1, rfl, rfl, by simp, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1,
      by simp⟩) f g hstep

private theorem coTracked_coCut_step_ot_active_le {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)] (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (huf : st.1.sim.otUsed = false) (his : F.isElem (d, w) = true)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) q * g q) := by
  let k0 := F.smul (d, a.val, w)
  let k1 := F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d)))
  by_cases hokp : coPairOk idx0 idx1 ⟨st.1.sim, st.1.step + 1, st.1.roSteps, some (k0, k1)⟩
  · cases hl0 : coLookup st.1.sim.roCache k0 <;> cases hl1 : coLookup st.1.sim.roCache k1
    · exact F.coTracked_coCut_step_ot_active_nn ha hst hm huf his hl0 hl1 hokp f g hstep
    · exact F.coTracked_coCut_step_ot_active_one true ha hm1 hst hm huf his hl0 hl1 hokp f g hstep
    · exact F.coTracked_coCut_step_ot_active_one false ha hm0 hst hm huf his hl0 hl1 hokp f g hstep
    · exact F.coTracked_coCut_step_ot_active_ss ha hm0 hst hm huf his hl0 hl1 hokp f g hstep
  · refine F.coTracked_coCut_zero_of_notOk f _ fun p hp hok => hokp ?_
    simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, coSimJointHandler, coSimStep] at hp
    supp_cases hp
    have htar' : (if !st.1.sim.otUsed && F.isElem (d, w) then
        some (F.smul (d, ofBits (F.coKeysOfExp d a).secretKey, w),
          F.smul (d, ofBits (F.coKeysOfExp d a).secretKey,
            F.wordSub d w (F.coKeysOfExp d a).publicKey)) else st.1.otTarget) =
        some (k0, k1) := by simp [huf, his, k0, k1, coKeysOfExp, encNat_apply, ofBits_bits]
    exact ⟨hok.1, fun k0' k1' heq => hok.2 k0' k1' (htar'.trans heq)⟩

private theorem coTracked_coCut_step_ot_le {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 w : List Bool} {idx0 idx1 : ℕ} [DecidablePred (coPairOk idx0 idx1)]
    (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) q * g q) := by
  by_cases hu : st.1.sim.otUsed = true
  · have htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st =
        PMF.pure ([], (⟨st.1.sim, st.1.step + 1, st.1.roSteps, st.1.otTarget⟩, st.2)) := by
      simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, hu, Bool.not_true,
        Bool.false_and, coSimJointHandler, coSimStep, coSimOTStep, ProbOracleComp.runWith_pure,
        PMF.pure_map]
    have hcu : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) =
        PMF.pure ([], ⟨c.step + 1, c.roCache, c.otUsed, c.ct0, c.ct1, c.otQueried, c.ans0,
          c.ans1, c.cap0, c.cap1⟩) := by
      simp only [coCutStep, Bool.false_eq_true, ↓reduceIte, coCutOTStep, hm.2.2.1 ▸ hu,
        ProbComp.eval_pure]
    exact F.coTracked_coCut_pure_le ha hst htr hcu
      (fun _ => ⟨by simp [hm.1], hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩) f g hstep
  · have huf : st.1.sim.otUsed = false := Bool.eq_false_iff.mpr hu
    by_cases his : F.isElem (d, w) = true
    · exact F.coTracked_coCut_step_ot_active_le ha hm0 hm1 hst hm huf his f g hstep
    · have hisf : F.isElem (d, w) = false := Bool.eq_false_iff.mpr his
      have htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st =
          PMF.pure ([], (⟨⟨st.1.sim.roCache, true, none, none, st.1.sim.otQueried⟩,
            st.1.step + 1, st.1.roSteps, st.1.otTarget⟩, st.2)) := by
        simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, huf, hisf, Bool.not_false,
          Bool.true_and, coSimJointHandler, coSimStep, coSimOTStep, ProbOracleComp.runWith_pure,
          PMF.pure_map]
      have hcu : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) =
          PMF.pure ([], ⟨c.step + 1, c.roCache, true, c.ct0, c.ct1, c.otQueried, c.ans0,
            c.ans1, c.cap0, c.cap1⟩) := by
        simp only [coCutStep, Bool.false_eq_true, ↓reduceIte, coCutOTStep, hm.2.2.1 ▸ huf, hisf,
          ProbComp.eval_pure]
      have hqf := hst.1.2.2.2.2.1 huf
      exact F.coTracked_coCut_pure_le ha hst htr hcu
        (fun _ => ⟨by simp [hm.1], hm.2.1, rfl, hm.2.2.2.1, fun hq => by
          have hct := hm.2.2.2.2.1 hq
          exact ⟨hct.1.trans (congrArg _ hqf.1), hct.2.trans (congrArg _ hqf.2.1)⟩,
          hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, by simp⟩) f g hstep

private theorem coTracked_coCut_step_le {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} {idx0 idx1 : ℕ} [DecidablePred (coPairOk idx0 idx1)]
    (hneIdx : idx0 ≠ idx1) (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (req : Bool × List Bool)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req c) q * g q) := by
  rcases req with ⟨b, w⟩; cases b
  · exact F.coTracked_coCut_step_ot_le ha hm0 hm1 hst hm f g hstep
  · exact F.coTracked_coCut_step_ro_le ha hneIdx hm0 hm1 hst hm f g hstep

private theorem runWith_coTracked_step_le_coCut {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 : List Bool} {idx0 idx1 : ℕ}
    (hneIdx : idx0 ≠ idx1) (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {α : Type} (k : List Bool → FunctionOracleComp Bool α)
    (P : α × COTrackedState × Bool → Prop) (Q : α × COCutState → Prop)
    (req : Bool × List Bool) {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' →
      (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        (k r) t').toOuterMeasure {x | P x ∧ coPairOk idx0 idx1 x.2.1} ≤
      (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req st)) (k r) c').toOuterMeasure
        {y | Q y}) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st p *
        (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
          (k p.1) p.2).toOuterMeasure {x | P x ∧ coPairOk idx0 idx1 x.2.1}) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req c) q *
        (ProbOracleComp.runWith (fun req st =>
          ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req st)) (k q.1) q.2).toOuterMeasure
          {y | Q y}) := by
  classical
  have hzero : ∀ p ∈ (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st).support,
      (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        (k p.1) p.2).toOuterMeasure {x | P x ∧ coPairOk idx0 idx1 x.2.1} ≤
        if coPairOk idx0 idx1 p.2.1 then
          (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
            (k p.1) p.2).toOuterMeasure {x | P x ∧ coPairOk idx0 idx1 x.2.1}
        else 0 := fun p hp => by
    by_cases hok : coPairOk idx0 idx1 p.2.1
    · simp [hok]
    · simp only [hok, ↓reduceIte, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply, Set.indicator]
      rw [tsum_eq_zero_iff]
      intro x
      by_cases hxS : P x ∧ coPairOk idx0 idx1 x.2.1
      · by_cases hxmem : x ∈ (ProbOracleComp.runWith
            (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1) (k p.1) p.2).support
        · exact False.elim (hok ((F.runWith_coTracked_inv_and_antiMono ha (k p.1)
            (F.coTrackedHandler_inv_preserve ha req hst hp) hxmem).2 hxS.2))
        · have hz : ProbOracleComp.runWith
              (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1) (k p.1) p.2 x = 0 := by
            simpa [PMF.mem_support_iff] using hxmem
          simp [hxS, hz]
      · simp [hxS]
  refine le_trans (tsum_le_tsum fun p => ?_)
    (F.coTracked_coCut_step_le ha hneIdx hm0 hm1 hst hm req
      (fun p => (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        (k p.1) p.2).toOuterMeasure {x | P x ∧ coPairOk idx0 idx1 x.2.1})
      (fun q => (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req st)) (k q.1) q.2).toOuterMeasure
        {y | Q y})
      hstep)
  by_cases hp : p ∈ (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st).support
  · exact mul_le_mul_right (hzero p hp) _
  · have hz : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st p = 0 := by
      simpa [PMF.mem_support_iff] using hp
    simp [hz]

private theorem runWith_coTracked_le_coCut {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} {idx0 idx1 : ℕ}
    (hneIdx : idx0 ≠ idx1) (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {α : Type} (prog : FunctionOracleComp Bool α)
    (P : α × COTrackedState × Bool → Prop) (Q : α × COCutState → Prop)
    (hPQ : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → P (r, t') → Q (r, c'))
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c) :
    (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog st).toOuterMeasure {x | P x ∧ coPairOk idx0 idx1 x.2.1} ≤
      (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req st)) prog c).toOuterMeasure
        {y | Q y} := by
  classical
  induction prog using OracleComp.induction generalizing st c with
  | pure x =>
    rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure, PMF.toOuterMeasure_apply,
      PMF.toOuterMeasure_apply]
    have hsum {γ : Type} (R : γ → Prop) [DecidablePred R] (u : γ) :
        (∑' z, Set.indicator {y | R y} (PMF.pure u) z) = if R u then 1 else 0 := by
      rw [tsum_eq_single u (fun z hz => by simp [Set.indicator, PMF.pure_apply, hz])]
      simp [Set.indicator]
    rw [hsum _ (x, st), hsum _ (x, c)]
    by_cases h1 : P (x, st) ∧ coPairOk idx0 idx1 st.1
    · simp only [eq_true h1, ↓reduceIte, eq_true (hPQ x st c hst h1.2 hm h1.1)]
      exact le_rfl
    · simp only [eq_false h1, ↓reduceIte]; exact bot_le
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl m =>
      rw [runWith_query_bind_inl (k := k), runWith_query_bind_inl (k := k)]
      simp only [PMF.toOuterMeasure_bind_apply]
      exact tsum_le_tsum fun x => mul_le_mul_right (ih x hst hm) _
    | inr req =>
      rw [runWith_query_bind_inr, runWith_query_bind_inr]
      simp only [PMF.toOuterMeasure_bind_apply]
      exact F.runWith_coTracked_step_le_coCut ha hneIdx hm0 hm1 k P Q req hst hm
        fun r t' c' hinv' hok' hm' => ih r hinv' hm'

private noncomputable def coCutTarget (d : F.Desc) (st : COCutState) : List Bool :=
  st.cap0.elim (F.encode d 0) fun k0 =>
    st.cap1.elim (F.encode d 0) fun k1 =>
      if F.isElem (d, k0) && F.isElem (d, k1) then F.wordSub d k0 k1 else F.encode d 0

private theorem coTracked_toOuterMeasure_bad_le_sum {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 : List Bool} {prog : FunctionOracleComp Bool Bool}
    {Q : ℕ} (hQ : prog.IsQueryBounded Q) :
    let μ := ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
      prog (coTrackedInit, false)
    μ.toOuterMeasure {x | coBad x.2.1.sim} ≤
      ∑ i0 : Fin (Probability.dyadicSize Q), ∑ i1 : Fin (Probability.dyadicSize Q),
        μ.toOuterMeasure {x | coBad x.2.1.sim ∧ coPairOk i0.val i1.val x.2.1} := by
  classical
  intro μ
  have h1 : μ.toOuterMeasure {x | coBad x.2.1.sim} ≤
      ∑' x, ∑' j0 : Fin (Probability.dyadicSize Q), ∑' j1 : Fin (Probability.dyadicSize Q),
        Set.indicator {x | coBad x.2.1.sim ∧ coPairOk j0.val j1.val x.2.1} μ x := by
    simp only [PMF.toOuterMeasure_apply, tsum_fintype]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ μ.support
    · by_cases hbad : coBad x.2.1.sim
      · obtain ⟨_, _, i0, i1, hi0, hi1, _, _, _, _, _, _, hok⟩ := F.coBad_exists_pair
          (F.runWith_coTracked_inv_and_antiMono (idx0 := 0) (idx1 := 1) ha prog
            (F.coTrackedInv_init msgLen d a) hx).1 hbad
        have hstep : x.2.1.step ≤ Q := by simpa [coTrackedInit] using F.coTracked_step_le hQ hx
        have hi0' : i0 < Probability.dyadicSize Q :=
          lt_of_lt_of_le (lt_of_lt_of_le hi0 hstep) (Probability.lt_dyadicSize Q).le
        have hi1' : i1 < Probability.dyadicSize Q :=
          lt_of_lt_of_le (lt_of_lt_of_le hi1 hstep) (Probability.lt_dyadicSize Q).le
        rw [Set.indicator_of_mem (hbad : x ∈ {x | coBad x.2.1.sim})]
        refine Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => bot_le)
          (Finset.mem_univ ⟨i0, hi0'⟩) |>.trans' ?_
        have hx01 : x ∈ {x | coBad x.2.1.sim ∧
            coPairOk (⟨i0, hi0'⟩ : Fin (Probability.dyadicSize Q)).val
              (⟨i1, hi1'⟩ : Fin (Probability.dyadicSize Q)).val x.2.1} := ⟨hbad, hok⟩
        exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ ⟨i1, hi1'⟩) |>.trans'
          (by simp [Set.indicator_of_mem hx01])
      · simp [Set.indicator_of_notMem (show x ∉ {x | coBad x.2.1.sim} from hbad)]
    · have hz : μ x = 0 := by simpa [PMF.mem_support_iff] using hx
      simp [Set.indicator, hz]
  refine h1.trans_eq ?_
  rw [tsum_comm]
  refine (tsum_congr fun _ => tsum_comm).trans ?_
  simp only [tsum_fintype, PMF.toOuterMeasure_apply]

private theorem eval_sampleDyadicPair_eq {Q : ℕ} (g : ℕ → ℕ → ProbComp Bool) :
    ((Probability.dyadicSize Q : ENNReal) ^ 2) *
      ProbComp.eval (do
        let i0 ← ProbComp.sampleDyadicIndex Q
        let i1 ← ProbComp.sampleDyadicIndex Q
        g i0 i1) true =
      ∑ i0 : Fin (Probability.dyadicSize Q), ∑ i1 : Fin (Probability.dyadicSize Q),
        ProbComp.eval (g i0.val i1.val) true := by
  simp only [ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex, PMF.bind_map,
    PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype,
    Function.comp_def]
  have hne0 : (Probability.dyadicSize Q : ENNReal) ≠ 0 := by
    exact_mod_cast (Probability.dyadicSize_pos Q).ne'
  have hnetop : (Probability.dyadicSize Q : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i0 _ => ?_
  rw [sq, ← mul_assoc, mul_assoc _ _ (Probability.dyadicSize Q : ENNReal)⁻¹,
    ENNReal.mul_inv_cancel hne0 hnetop, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i1 _ => ?_
  rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

private theorem eval_run_interpret_decide_eq {α State : Type}
    (h : Bool × List Bool → State → ProbComp (List Bool × State))
    (prog : FunctionOracleComp Bool α) (s : State) (P : α × State → Prop) [DecidablePred P] :
    ProbComp.eval (do
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) h) prog).run s
      pure (decide (P out))) true =
    (ProbOracleComp.runWith (fun req x => ProbComp.eval (h req x)) prog s).toOuterMeasure
      {y | P y} := by
  classical
  rw [ProbComp.eval_bind, ProbOracleComp.eval_run_interpret_eq_runWith,
    PMF.toOuterMeasure_apply, PMF.bind_apply]
  refine tsum_congr fun y => ?_
  by_cases hy : P y <;> simp [Set.indicator, hy]

private theorem prob_coTracked_win_le_coCut {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {prog : FunctionOracleComp Bool Bool} {Q : ℕ} (hQ : prog.IsQueryBounded Q) :
    ((ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog (coTrackedInit, false)).map fun x => coBadBool x.2.1.sim) true ≤
      ((Probability.dyadicSize Q : ENNReal) ^ 2) *
        ProbComp.eval (do
          let i0 ← ProbComp.sampleDyadicIndex Q
          let i1 ← ProbComp.sampleDyadicIndex Q
          let out ← (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (F.coCutStep msgLen d i0 i1 m0 m1)) prog).run COCutState.init
          pure (decide (F.coCutTarget d out.2 = F.encode d ((a * a) • F.generator d)))) true := by
  classical
  let μ := ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
    prog (coTrackedInit, false)
  have hlhs : (μ.map fun x => coBadBool x.2.1.sim) true =
      μ.toOuterMeasure {x | coBad x.2.1.sim} := by
    rw [PMF.toOuterMeasure_apply, PMF.map_apply]
    refine tsum_congr fun x => ?_
    by_cases hb : coBadBool x.2.1.sim <;> simp [Set.indicator, hb, coBad_iff_coBadBool]
  rw [hlhs, eval_sampleDyadicPair_eq]
  refine (F.coTracked_toOuterMeasure_bad_le_sum ha hQ).trans ?_
  refine Finset.sum_le_sum fun i0 _ => Finset.sum_le_sum fun i1 _ => ?_
  rw [eval_run_interpret_decide_eq]
  by_cases hne : i0.val = i1.val
  · have h0 : μ.toOuterMeasure {x | coBad x.2.1.sim ∧ coPairOk i0.val i1.val x.2.1} = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
      intro x
      by_cases hx : coBad x.2.1.sim ∧ coPairOk i0.val i1.val x.2.1
      · exact False.elim (hx.2.1 hne)
      · simp [Set.indicator, hx]
    rw [h0]; exact bot_le
  · refine F.runWith_coTracked_le_coCut ha hne hm0 hm1 prog (fun x => coBad x.2.1.sim)
      (fun y => F.coCutTarget d y.2 = F.encode d ((a * a) • F.generator d))
      (fun r t' c' hinv' hok' hm' hbad' => ?_) (F.coTrackedInv_init msgLen d a)
      (coCutMatch_init i0.val i1.val)
    obtain ⟨k0, k1, _, _, _, _, ht', he0, he1, hsub, hmem0, hmem1, _⟩ :=
      F.coBad_exists_pair hinv' hbad'
    have ⟨_, _, hk0, hk1⟩ := hok'.2 k0 k1 ht'
    have hcap0 : c'.cap0 = some k0 := hm'.2.2.2.2.2.1 k0 ((hk0 _ hmem0 rfl) ▸ hmem0)
    have hcap1 : c'.cap1 = some k1 := hm'.2.2.2.2.2.2.1 k1 ((hk1 _ hmem1 rfl) ▸ hmem1)
    simp [coCutTarget, hcap0, hcap1, he0, he1, hsub]

private noncomputable def coZeroEventGame (setup : ℕ → PMF F.Desc) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a => PMF.pure (decide (a = 0))

private theorem bind_apply_le_add_mul {α β : Type} (μ : PMF α)
    (G H₁ H₂ : α → PMF β) (c : ENNReal) (y : β)
    (hpt : ∀ a ∈ μ.support, G a y ≤ H₁ a y + c * H₂ a y) :
    (μ.bind G) y ≤ (μ.bind H₁) y + c * (μ.bind H₂) y := by
  rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  rw [show (∑' a, c * (μ a * H₂ a y)) = ∑' a, μ a * (c * H₂ a y) from
    tsum_congr fun a => mul_left_comm c (μ a) (H₂ a y)]
  rw [← tsum_add (α := ENNReal)]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [← mul_add]
    exact mul_le_mul_right (hpt a ha) _
  · have hz : μ a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [hz]

private theorem coSimBadOrZero_inner_le {msgLen : ℕ}
    (gen : F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ d m, m ∈ (ProbComp.eval (gen d)).support →
      m.1.length = msgLen ∧ m.2.length = msgLen)
    (R : List Bool → FunctionOracleComp Bool Bool) {c deg QMax : ℕ} (n : ℕ) (d : F.Desc)
    (hQb : ∀ a : ZMod (F.order d), a ≠ 0 →
      let inp := encProd F.encDesc encBits (d, F.encode d (a • F.generator d))
      let Q := c * (n + inp.length + 2) ^ deg
      (R inp).IsQueryBounded Q ∧ Q ≤ QMax) :
    ((ProbComp.eval (gen d)).bind fun msgs =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        if a = 0 then PMF.pure true
        else (ProbOracleComp.runWith
          (F.coSimJointHandler msgLen d (F.coKeysOfExp d a) msgs.1 msgs.2)
          (R (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
          (⟨[], false, none, none, false⟩, false)).map fun x => coBadBool x.2.1) true ≤
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a => PMF.pure (decide (a = 0))) true +
      (((2 * (QMax + 1)) ^ 2 : ℕ) : ENNReal) *
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (ProbComp.eval (F.coToSqDH (fun _ => gen) (fun _ => R) c deg n d
            (F.encode d (a • F.generator d)))).bind fun guess =>
              PMF.pure (decide (guess = F.encode d ((a * a) • F.generator d)))) true := by
  have hzero : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      PMF.pure (decide (a = 0))) true =
      ((ProbComp.eval (gen d)).bind fun _ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a => PMF.pure (decide (a = 0)))
        true := by rw [PMF.bind_const]
  have hsq : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (ProbComp.eval (F.coToSqDH (fun _ => gen) (fun _ => R) c deg n d
        (F.encode d (a • F.generator d)))).bind fun guess =>
          PMF.pure (decide (guess = F.encode d ((a * a) • F.generator d)))) =
      (ProbComp.eval (gen d)).bind fun msgs =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a => ProbComp.eval (do
          let Q := c * (n + (encProd F.encDesc encBits
            (d, F.encode d (a • F.generator d))).length + 2) ^ deg
          let i0 ← ProbComp.sampleDyadicIndex Q
          let i1 ← ProbComp.sampleDyadicIndex Q
          let out ← (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (F.coCutStep msgs.1.length d i0 i1 msgs.1 msgs.2))
            (R (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))).run
              COCutState.init
          pure (decide (F.coCutTarget d out.2 = F.encode d ((a * a) • F.generator d)))) := by
    dsimp only [coToSqDH]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]; rfl
  rw [hzero, hsq]
  refine bind_apply_le_add_mul _ _ _ _ _ true fun msgs hms => ?_
  refine bind_apply_le_add_mul _ _ _ _ _ true fun a _ => ?_
  by_cases ha : a = 0
  · subst ha; simp
  · simp only [ha, ↓reduceIte, decide_false, PMF.pure_apply,
      show (true = false) ↔ False by decide, zero_add]
    rw [show ((⟨[], false, none, none, false⟩, false) : COSimState × Bool) =
        ((coTrackedInit, false).1.sim, (coTrackedInit, false).2) from rfl,
      ← F.runWith_coTrackedHandler_map (st := (coTrackedInit, false)), PMF.map_comp,
      Function.comp_def]
    have ⟨hQb1, hQle⟩ := hQb a ha
    have ⟨hm0, hm1⟩ := hgenLen d msgs hms
    have hwin := F.prob_coTracked_win_le_coCut ha hm0 hm1 hQb1
    rw [hm0]
    refine hwin.trans (mul_le_mul_left ?_ _)
    have hdy : Probability.dyadicSize (c * (n + (encProd F.encDesc encBits
        (d, F.encode d (a • F.generator d))).length + 2) ^ deg) ≤ 2 * (QMax + 1) :=
      (Probability.dyadicSize_le _).trans (by omega)
    exact_mod_cast Nat.pow_le_pow_left hdy 2

private theorem succProbability_coSimBadOrZeroGame_le
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n)
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) {n c deg QMax : ℕ}
    (hQb : ∀ d ∈ (setup n).support, ∀ a : ZMod (F.order d), a ≠ 0 →
      let inp := encProd F.encDesc encBits (d, F.encode d (a • F.generator d))
      let Q := c * (n + inp.length + 2) ^ deg
      (R n inp).IsQueryBounded Q ∧ Q ≤ QMax) :
    (Game.succProbability (F.coSimBadOrZeroGame setup msgLen gen R n) : ℝ) ≤
      Game.succProbability (F.coZeroEventGame setup n) +
        ((2 * (QMax + 1) : ℕ) : ℝ) ^ 2 *
          Game.succProbability
            (F.toPrimeOrderGroupFamily.sqDHWordGame setup (F.coToSqDH gen R c deg) n) := by
  let M : ℕ := (2 * (QMax + 1)) ^ 2
  have hENN : (F.coSimBadOrZeroGame setup msgLen gen R n) true ≤
      (F.coZeroEventGame setup n) true +
        (M : ENNReal) *
          (F.toPrimeOrderGroupFamily.sqDHWordGame setup (F.coToSqDH gen R c deg) n) true := by
    unfold coSimBadOrZeroGame coZeroEventGame PrimeOrderGroupFamily.sqDHWordGame Game.withSetup
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine bind_apply_le_add_mul (setup n) _ _ _ (M : ENNReal) true fun d hd => ?_
    have hco : ∀ pk, F.coToSqDH (fun _ => gen n) (fun _ => R n) c deg n d pk =
        F.coToSqDH gen R c deg n d pk := fun _ => rfl
    simpa only [M, hco, ProbComp.eval_uniform] using
      F.coSimBadOrZero_inner_le (gen n) (hgenLen n) (R n) n d (hQb d hd)
  ennreal_to_real at hENN
  simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, M, Nat.cast_pow] using hENN

/-! ### Reduction to Square-DH and CDH/DDH sender privacy theorems -/

private noncomputable def coTrivialZeroCDH :
    ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool) :=
  fun _ p => pure (F.encode p.1 0)

private theorem isPPTOn_coTrivialZeroCDH :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      fun x => F.coTrivialZeroCDH x.1 x.2 := by
  unfold coTrivialZeroCDH
  have hd : ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool × List Bool => x.2.1)
      F.toPrimeOrderGroupFamily.encWordCDHInput F.encDesc := by fun_prop
  exact (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd).isPPTOn

private theorem succProbability_coZeroEventGame_le_cdhWordGame (setup : ℕ → PMF F.Desc)
    (n : ℕ) :
    Game.succProbability (F.coZeroEventGame setup n) ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup F.coTrivialZeroCDH n) := by
  refine Game.succProbability_mono ?_
  unfold coZeroEventGame PrimeOrderGroupFamily.cdhWordGame Game.withSetup coTrivialZeroCDH
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun d _ =>
    PMF.bind_apply_mono_on_support _ _ fun a _ => ?_
  by_cases ha : a = 0
  · subst ha
    simp [PMF.bind_const]
  · simp [ha]

/-- **Quantitative ROM sender-privacy bound**: for every message-pair sampler `gen` returning
`msgLen n`-bit pairs and every query-bounded receiver `R`, the advantage between
`coSenderRealGame` and `coSenderIdealGame` with universal simulator `coSim` is bounded by
`2 / 2 ^ n`, the trivial zero-exponent CDH success probability, and `(2 * (QMax + 1))²` times the
word-level Square-DH success probability of `coToSqDH`. -/
theorem advantage_coSenderReal_coSenderIdeal_le (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n)
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) {descBound pkBound : ℕ → ℕ}
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n)
    (hpk : ∀ n d (a : ZMod (F.order d)),
      (F.encDesc d).length ≤ descBound n → (F.encode d (a • F.generator d)).length ≤ pkBound n)
    {c deg : ℕ} (hQuery : ∀ n input, (R n input).IsQueryBounded (c * (n + input.length + 2) ^ deg))
    (n : ℕ) :
    let QMax := c * (n + (2 * descBound n + 2 * pkBound n + 3) + 2) ^ deg
    (Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (coSenderIdealGame setup gen (F.coSim msgLen R) n) : ℝ) ≤
      ((1 / 2 ^ n : ℝ≥0) : ℝ) + ((1 / 2 ^ n : ℝ≥0) : ℝ) +
        Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          (fun _ p => pure (F.encode p.1 0)) n) +
        ((2 * (QMax + 1) : ℕ) : ℝ) ^ 2 *
          Game.succProbability
            (F.toPrimeOrderGroupFamily.sqDHWordGame setup (F.coToSqDH gen R c deg) n) := by
  intro QMax
  have hQb : ∀ d ∈ (setup n).support, ∀ a : ZMod (F.order d), a ≠ 0 →
      let inp := encProd F.encDesc encBits (d, F.encode d (a • F.generator d))
      let Q := c * (n + inp.length + 2) ^ deg
      (R n inp).IsQueryBounded Q ∧ Q ≤ QMax := by
    intro d hd a _ inp Q
    refine ⟨hQuery n inp, Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ deg)⟩
    have hlen0 : inp.length ≤
        2 * (F.encDesc d).length + 2 * (F.encode d (a • F.generator d)).length + 3 := by
      dsimp only [inp]
      enc_len
    have h1 := hsetup n d hd
    have h2 := hpk n d a h1
    omega
  have h1 := F.advantage_coSenderRealGame_coRealUniformGame_le setup msgLen gen R n
  have h2 := F.advantage_coRealUniform_coSimJointUniform_le setup msgLen gen hgenLen R n
  have h3 := F.advantage_coSimJointUniform_coSenderIdeal_le setup msgLen gen R n
  have htri : Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (coSenderIdealGame setup gen (F.coSim msgLen R) n) ≤
      (1 / 2 ^ n : ℝ≥0) +
        Game.succProbability (F.coSimBadOrZeroGame setup msgLen gen R n) +
        (1 / 2 ^ n : ℝ≥0) := by
    game_trans [F.coRealUniformGame setup msgLen gen R n,
      F.coSimJointUniformGame setup msgLen gen R n] using [h1, h2, h3]
  have h4 := F.succProbability_coSimBadOrZeroGame_le setup msgLen gen hgenLen R hQb
  have hzero : (Game.succProbability (F.coZeroEventGame setup n) : ℝ) ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
        (fun _ p => pure (F.encode p.1 0)) n) :=
    NNReal.coe_le_coe.mpr (F.succProbability_coZeroEventGame_le_cdhWordGame setup n)
  have htriR := NNReal.coe_le_coe.mpr htri
  simp only [NNReal.coe_add] at htriR
  linarith

/-- **Computational ROM sender privacy for Chou–Orlandi OT under `CDH`**. -/
theorem CDH.coSenderPrivacy {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    {descBound : ℕ → ℕ} (hdesc : PolynomiallyBounded descBound)
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n)
    {msgLen : ℕ → ℕ} (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    F.COSenderPrivacy setup msgLen := by
  intro R hR
  refine ⟨F.coSim msgLen R, F.isOraclePPTOn_coSim hlen hR, fun gen hgen hgenLen => ?_⟩
  obtain ⟨c, deg, hQuery⟩ := hR.query_bounds
  obtain ⟨ce, ke, henc⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  let pkBound (n : ℕ) : ℕ := ce * (descBound n + 1) ^ ke
  have hpkPoly : PolynomiallyBounded pkBound := by dsimp only [pkBound]; fun_prop
  have hpk : ∀ n d (a : ZMod (F.order d)), (F.encDesc d).length ≤ descBound n →
      (F.encode d (a • F.generator d)).length ≤ pkBound n := fun n d a hd =>
    (henc d (a • F.generator d)).trans
      (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) ke))
  let QMax (n : ℕ) : ℕ := c * (n + (2 * descBound n + 2 * pkBound n + 3) + 2) ^ deg
  have hQMaxPoly : PolynomiallyBounded QMax := by dsimp only [QMax]; fun_prop
  have hWCDH := (F.cdh_iff_encoded setup).mp hCDH
  have hZero := hWCDH _ F.isPPTOn_coTrivialZeroCDH
  have hSq := (hWCDH _ (F.toPrimeOrderGroupFamily.isPPTOn_sqDHToCDH
    (F.isPPTOn_coToSqDH hgen hR c deg))).sqrt
  have hBound : ∀ n, (Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (coSenderIdealGame setup gen (F.coSim msgLen R) n) : ℝ) ≤
      ((1 / 2 ^ n : ℝ≥0) : ℝ) + ((1 / 2 ^ n : ℝ≥0) : ℝ) +
        Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          F.coTrivialZeroCDH n) +
        ((2 * (QMax n + 1) : ℕ) : ℝ) ^ 2 * NNReal.sqrt (Game.succProbability
          (F.toPrimeOrderGroupFamily.cdhWordGame setup
            (F.toPrimeOrderGroupFamily.sqDHToCDH (F.coToSqDH gen R c deg)) n)) := fun n => by
    have hadv := F.advantage_coSenderReal_coSenderIdeal_le setup msgLen gen hgenLen R hsetup hpk
      (fun m inp => (hQuery m inp).1) n
    have hsq : (Game.succProbability
        (F.toPrimeOrderGroupFamily.sqDHWordGame setup (F.coToSqDH gen R c deg) n) : ℝ) ≤
        NNReal.sqrt (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          (F.toPrimeOrderGroupFamily.sqDHToCDH (F.coToSqDH gen R c deg)) n)) := by
      rw [Real.coe_sqrt]
      exact Real.le_sqrt_of_sq_le
        (F.toPrimeOrderGroupFamily.sq_succProbability_sqDHWordGame_le_cdhWordGame setup
          (F.coToSqDH gen R c deg) n)
    exact hadv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (by positivity)))
  negligible using hBound

/-- **Computational ROM sender privacy for deterministic group setups (`CDH`)**. -/
theorem CDH.coSenderPrivacy_pure {F : DecodablePrimeOrderGroupFamily}
    {description : ℕ → F.Desc}
    (hCDH : F.toPrimeOrderGroupFamily.CDH fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {msgLen : ℕ → ℕ} (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    F.COSenderPrivacy (fun n => PMF.pure (description n)) msgLen :=
  CDH.coSenderPrivacy hCDH hdescription
    (fun _ d hd => by rw [PMF.mem_support_pure_iff] at hd; rw [hd]) hlen

/-- **Computational ROM sender privacy under `DDH`** when `1 / order` is negligibly bounded. -/
theorem DDH.coSenderPrivacy {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    {descBound : ℕ → ℕ} (hdesc : PolynomiallyBounded descBound)
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0))
    {msgLen : ℕ → ℕ} (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    F.COSenderPrivacy setup msgLen :=
  CDH.coSenderPrivacy (hDDH.cdh hm0 hm hinv) hdesc hsetup hlen

end

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
