/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.ComposeStep
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.LinearMask
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Languages.Probabilistic.QueryCount.Uniform
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.UpdateSimp

/-!
# Eager Real Machine and Straight-Line Simulator for String OT

This module defines the eager deterministic dynamic-session reduction (`stringOTRealEager`) of
`corruptRouter C (stringOTProtocol len κ C)`, the single-step `closeEval` equations for the real
execution, and the universal constant-budget (`≤ 8`) straight-line simulator `stringOTSim len`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.StringOTCompNetQ`, `Cslib.Crypto.Protocols.UC.StringOTCompNetR`:
  composed network query and reply types of `stringOTProtocol`.
* `Cslib.Crypto.Protocols.UC.stringOTSim`: universal straight-line dummy-adversary simulator
  handling all four static corruption sets `C : Finset (Fin 2)` in at most `8` calls per activation.

## Main results

* `Cslib.Crypto.Protocols.UC.stringOTSim_polyBounded`: `(stringOTSim len).PolyBounded 8`.
* `Cslib.Crypto.Protocols.UC.StringOT.eval_exec_stringOT_of_kernel`,
  `Cslib.Crypto.Protocols.UC.StringOT.closeTo_exec_stringOT_of_kernel`: kernel-based exact and
  budgeted statistical closeness bridges from `stringOTProtocol` to `fotFixedLen` with
  `stringOTSim`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open Cslib.BitString
open Cslib.Crypto.Protocols.UC.StringOT

/-- Composed network query type of `stringOTProtocol len`. -/
abbrev StringOTCompNetQ : Type :=
  DynNetQ ℕ StringOTNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)

/-- Composed network reply type of `stringOTProtocol len`. -/
abbrev StringOTCompNetR : Type :=
  StringOTNetR ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply

namespace StringOT

/-! ### Eager dynamic-session real machine and bit-OT loop semantics -/

/-- Pure party-port transition of `fot Bool`. -/
@[expose] def fotBoolInput (i : Fin 2) (x : OTInput Bool) (s : OTState Bool) :
    Option (OTOutput Bool) × OTState Bool :=
  if i = 0 then
    match x with
    | .send msgs =>
      if s.senderMsgs.isNone then (none, { s with senderMsgs := some msgs }) else (none, s)
    | _ => (none, s)
  else
    match x with
    | .choose b =>
      if s.receiverChoice.isNone then (none, { s with receiverChoice := some b }) else (none, s)
    | .query => (s.receiverOutput, s)
    | _ => (none, s)

/-- Pure backdoor transition of `fot Bool`. -/
@[expose] def fotBoolBackdoor (q : OTBackdoor) (s : OTState Bool) :
    OTBackdoorReply × OTState Bool :=
  match q with
  | .query => (.status s.status, s)
  | .deliver =>
    if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
      (.ack, { s with delivered := true })
    else (.ack, s)
  | .abort => if !s.delivered then (.ack, { s with aborted := true }) else (.ack, s)

private theorem fotBool_onInput_eq (i : Fin 2) (x : OTInput Bool) (s : OTState Bool) :
    ((fot Bool).onInput i x).run s = pure (fotBoolInput i x s) := by
  fin_cases i <;> cases x <;> dsimp [fot, fotBoolInput, StateT.run] <;> split_ifs <;> rfl

private theorem fotBool_onBackdoor_eq (q : OTBackdoor) (s : OTState Bool) :
    ((fot Bool).onBackdoor q).run s = pure (fotBoolBackdoor q s) := by
  cases q with
  | query => rfl
  | deliver =>
    dsimp [fot, fotBoolBackdoor, StateT.run]
    split_ifs <;> rfl
  | abort =>
    dsimp [fot, fotBoolBackdoor, StateT.run]
    split_ifs <;> rfl

/-- Eager deterministic dynamic-session router for `fot Bool` (`State := ℕ → OTState Bool`). -/
abbrev eagerDynRouter (C : Finset (Fin 2)) :=
  eagerDynSessionRouter (SID := ℕ) C ({} : OTState Bool) fotBoolInput fotBoolBackdoor

/-- Eager-subroutine real machine equivalent to `corruptRouter C (stringOTProtocol len κ C)`. -/
abbrev stringOTRealEager (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :=
  corruptRouter C ((dynHybridWrap (stringOTHybrid len κ C)).comp (eagerDynRouter C))

/-- Running `corruptRouter C (stringOTProtocol len κ C)` equals running the eager-subroutine
machine `stringOTRealEager len κ C`. -/
theorem eval_run_corruptRouter_stringOTProtocol_eq_eager (len : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) Bool) :
    ((corruptRouter C (stringOTProtocol len κ C)).run prog).eval =
      ((stringOTRealEager len κ C).run prog).eval :=
  eval_run_corruptRouter_composeDyn_eq_eager (stringOTHybrid len) (fot Bool) κ C
    rfl fotBool_onInput_eq fotBool_onBackdoor_eq prog

/-- Pure effect of `sendBitOTLoop r0 r1 k` on eager `ℕ → OTState Bool`. -/
@[expose] def sendSubState (r0 r1 : List Bool) (k : ℕ) (sub : ℕ → OTState Bool) :
    ℕ → OTState Bool := fun sid =>
  if sid < k then
    if (sub sid).senderMsgs.isNone then
      { sub sid with senderMsgs := some ⟨r0.getD sid false, r1.getD sid false⟩ }
    else sub sid
  else sub sid

/-- Pure effect of `chooseBitOTLoop b k` on eager `ℕ → OTState Bool`. -/
@[expose] def chooseSubState (b : Bool) (k : ℕ) (sub : ℕ → OTState Bool) :
    ℕ → OTState Bool := fun sid =>
  if sid < k then
    if (sub sid).receiverChoice.isNone then
      { sub sid with receiverChoice := some b }
    else sub sid
  else sub sid

/-- Pure result of `pollBitOTLoop k` on eager `ℕ → OTState Bool`. -/
@[expose] def pollSubState (sub : ℕ → OTState Bool) : ℕ → OTPollResult
  | 0 => .ready []
  | k + 1 =>
    match pollSubState sub k, (sub k).receiverOutput with
    | .aborted, _ => .aborted
    | _, some .aborted => .aborted
    | .ready bits, some (.delivered bit) => .ready (bits ++ [bit])
    | _, _ => .pending

/-- Running `eagerDynRouter C` on `sendBitOTLoop r0 r1 k` for honest sender `0 ∉ C` updates
subroutine states purely via `sendSubState`. -/
private theorem runFrom_eagerDynRouter_sendBitOTLoop {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (r0 r1 : List Bool) :
    ∀ (k : ℕ) (sub : ℕ → OTState Bool),
      (eagerDynRouter C).runFrom (liftDynParty (sendBitOTLoop r0 r1 k)) sub =
        pure ((), sendSubState r0 r1 k sub)
  | 0, sub => by
    have hsub : sendSubState r0 r1 0 sub = sub := funext fun sid => by simp [sendSubState]
    rw [sendBitOTLoop, liftDynParty_pure, hsub]
    erw [Machine.runFrom_pure]
    rfl
  | k + 1, sub => by
    have hbody : sendBitOTLoop r0 r1 (k + 1) =
        sendBitOTLoop r0 r1 k >>= fun _ =>
          ProbOracleComp.query (spec := BitOTDynSpec)
            ⟨k, 0, .send ⟨r0.getD k false, r1.getD k false⟩⟩ >>= fun _ => pure () := rfl
    rw [hbody, liftDynParty_bind]
    erw [Machine.runFrom_bind]
    rw [runFrom_eagerDynRouter_sendBitOTLoop h0 r0 r1 k sub]
    erw [pure_bind]
    rw [liftDynParty_bind]
    erw [Machine.runFrom_bind]
    rw [liftDynParty_query]
    erw [runFrom_eagerDynSessionRouter_query_inl]
    simp only [h0, ↓reduceIte, fotBoolInput, liftDynParty_pure]
    erw [pure_bind, Machine.runFrom_pure]
    congr 2
    refine _root_.funext fun sid => ?_
    by_cases hk : sid = k
    · subst hk
      simp only [Function.update_self, sendSubState, lt_self_iff_false, ↓reduceIte,
        Nat.lt_add_one]
      split_ifs <;> rfl
    · simp only [Function.update_of_ne hk, sendSubState]
      by_cases hlt : sid < k
      · have hlt' : sid < k + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ (sid < k + 1) := by omega
        simp [hlt, hlt']

private theorem runFrom_eagerDynRouter_chooseBitOTLoop {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (b : Bool) :
    ∀ (k : ℕ) (sub : ℕ → OTState Bool),
      (eagerDynRouter C).runFrom (liftDynParty (chooseBitOTLoop b k)) sub =
        pure ((), chooseSubState b k sub)
  | 0, sub => by
    have hsub : chooseSubState b 0 sub = sub := funext fun sid => by simp [chooseSubState]
    rw [chooseBitOTLoop, liftDynParty_pure, hsub]
    erw [Machine.runFrom_pure]
    rfl
  | k + 1, sub => by
    have hbody : chooseBitOTLoop b (k + 1) =
        chooseBitOTLoop b k >>= fun _ =>
          ProbOracleComp.query (spec := BitOTDynSpec) ⟨k, 1, .choose b⟩ >>= fun _ => pure () := rfl
    rw [hbody, liftDynParty_bind]
    erw [Machine.runFrom_bind]
    rw [runFrom_eagerDynRouter_chooseBitOTLoop h1 b k sub]
    erw [pure_bind]
    rw [liftDynParty_bind]
    erw [Machine.runFrom_bind]
    rw [liftDynParty_query]
    erw [runFrom_eagerDynSessionRouter_query_inl]
    simp only [h1, ↓reduceIte, fotBoolInput, show (1 : Fin 2) ≠ 0 by decide, liftDynParty_pure]
    erw [pure_bind, Machine.runFrom_pure]
    congr 2
    refine _root_.funext fun sid => ?_
    by_cases hk : sid = k
    · subst hk
      simp only [Function.update_self, chooseSubState, lt_self_iff_false, ↓reduceIte,
        Nat.lt_add_one]
      split_ifs <;> rfl
    · simp only [Function.update_of_ne hk, chooseSubState]
      by_cases hlt : sid < k
      · have hlt' : sid < k + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ (sid < k + 1) := by omega
        simp [hlt, hlt']

private theorem runFrom_eagerDynRouter_pollBitOTLoop {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) :
    ∀ (k : ℕ) (sub : ℕ → OTState Bool),
      (eagerDynRouter C).runFrom (liftDynParty (pollBitOTLoop k)) sub =
        pure (pollSubState sub k, sub)
  | 0, sub => by
    rw [pollBitOTLoop, liftDynParty_pure, pollSubState]
    erw [Machine.runFrom_pure]
    rfl
  | k + 1, sub => by
    have hbody : pollBitOTLoop (k + 1) =
        pollBitOTLoop k >>= fun acc =>
          ProbOracleComp.query (spec := BitOTDynSpec) ⟨k, 1, .query⟩ >>= fun o =>
            pure (match acc, o with
              | OTPollResult.aborted, _ => OTPollResult.aborted
              | _, some OTOutput.aborted => OTPollResult.aborted
              | OTPollResult.ready bits, some (OTOutput.delivered bit) =>
                OTPollResult.ready (bits ++ [bit])
              | _, _ => OTPollResult.pending) := rfl
    rw [hbody, liftDynParty_bind]
    erw [Machine.runFrom_bind]
    rw [runFrom_eagerDynRouter_pollBitOTLoop h1 k sub]
    erw [pure_bind]
    rw [liftDynParty_bind]
    erw [Machine.runFrom_bind]
    rw [liftDynParty_query]
    erw [runFrom_eagerDynSessionRouter_query_inl]
    simp only [h1, ↓reduceIte, fotBoolInput, show (1 : Fin 2) ≠ 0 by decide,
      Function.update_eq_self, liftDynParty_pure, pollSubState]
    erw [pure_bind, Machine.runFrom_pure]
    dsimp only
    cases pollSubState sub k <;> cases (sub k).receiverOutput with
    | none => rfl
    | some o => cases o <;> rfl

private theorem pollSubState_eq_aborted {sub : ℕ → OTState Bool} {k : ℕ}
    (h : ∃ i < k, (sub i).aborted = true) :
    pollSubState sub k = .aborted := by
  induction k with
  | zero =>
    obtain ⟨i, hi, _⟩ := h
    omega
  | succ k ih =>
    obtain ⟨i, hi, hab⟩ := h
    by_cases hik : i < k
    · simp [pollSubState, ih ⟨i, hik, hab⟩]
    · have heq : i = k := by omega
      subst heq
      have hout : (sub i).receiverOutput = some .aborted := by simp [OTState.receiverOutput, hab]
      simp only [pollSubState, hout]
      cases pollSubState sub i <;> rfl

theorem pollSubState_eq_ready {sub : ℕ → OTState Bool} {k : ℕ} {bits : ℕ → Bool}
    (h : ∀ i < k, (sub i).receiverOutput = some (.delivered (bits i))) :
    pollSubState sub k = .ready (List.ofFn fun i : Fin k => bits i.val) := by
  induction k with
  | zero => simp [pollSubState]
  | succ k ih =>
    rw [pollSubState, ih (fun i hi => h i (by omega)), h k (by omega), List.ofFn_succ',
      List.concat_eq_append]
    rfl

private theorem receiverOutput_ne_aborted {st : OTState Bool} (h : st.aborted = false) :
    st.receiverOutput ≠ some .aborted := by
  simp only [OTState.receiverOutput, h, Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · cases st.senderMsgs <;> cases st.receiverChoice <;> simp
  · simp

private theorem pollSubState_ne_aborted {sub : ℕ → OTState Bool} {k : ℕ}
    (hnoAb : ∀ i < k, (sub i).aborted = false) :
    pollSubState sub k ≠ .aborted := by
  induction k with
  | zero => simp [pollSubState]
  | succ m ihm =>
    intro hab
    have hm : (sub m).aborted = false := hnoAb m (by omega)
    have hprev := ihm (fun j hj => hnoAb j (by omega))
    have hokm := receiverOutput_ne_aborted hm
    cases hp : pollSubState sub m with
    | aborted => exact hprev hp
    | pending | ready _ =>
      rw [pollSubState, hp] at hab
      cases hro : (sub m).receiverOutput with
      | none => simp [hro] at hab
      | some o =>
        cases o with
        | delivered _ => simp [hro] at hab
        | aborted => exact hokm hro

private theorem pollSubState_eq_pending {sub : ℕ → OTState Bool} {k : ℕ}
    (hnoAb : ∀ i < k, (sub i).aborted = false)
    (hpend : ∃ i < k, (sub i).delivered = false) :
    pollSubState sub k = .pending := by
  induction k with
  | zero =>
    obtain ⟨i, hi, _⟩ := hpend
    omega
  | succ k ih =>
    have hnoK : (sub k).aborted = false := hnoAb k (by omega)
    by_cases hpk : ∃ i < k, (sub i).delivered = false
    · rw [pollSubState, ih (fun i hi => hnoAb i (by omega)) hpk]
      cases hok : (sub k).receiverOutput with
      | none => rfl
      | some o =>
        cases o with
        | delivered _ => rfl
        | aborted => exact absurd hok (receiverOutput_ne_aborted hnoK)
    · push Not at hpk
      obtain ⟨i, hi, hnd⟩ := hpend
      have hik : i = k := by
        by_contra hne
        have := hpk i (by omega)
        simp [hnd] at this
      subst hik
      have hok : (sub i).receiverOutput = none := by simp [OTState.receiverOutput, hnoK, hnd]
      have hprev := pollSubState_ne_aborted (k := i) (fun j hj => hnoAb j (by omega))
      rw [pollSubState, hok]
      cases hp : pollSubState sub i with
      | aborted => exact absurd hp hprev
      | pending => rfl
      | ready _ => rfl

/-! ### Simulator state and straight-line handlers -/

/-- Internal state of `stringOTSim len κ C` for `N := stringOTCount len κ`. -/
structure StringOTSimState (N : ℕ) : Type where
  /-- Simulated per-session state of dynamic `fot Bool` instances. -/
  sub : ℕ → OTState Bool := fun _ => {}
  /-- Wire ciphertext emitted by the honest sender, if `deliverCipher` has fired. -/
  sentCipher : Option StringOTCipher := none
  /-- Wire ciphertext delivered to the honest receiver, if any. -/
  recvCipher : Option StringOTCipher := none
  /-- Whether the outer receiver-abort backdoor has fired. -/
  outerAborted : Bool := false
  /-- Whether the simulator has already triggered ideal `fotFixedLen` delivery. -/
  idealDelivered : Bool := false
  /-- Whether the simulator has already triggered ideal `fotFixedLen` abort. -/
  idealAborted : Bool := false
  /-- Coordinates in `Fin N` whose branch-`0` random mask bits have been revealed to corrupt `1`. -/
  rev0 : Finset (Fin N) := ∅
  /-- Coordinates in `Fin N` whose branch-`1` random mask bits have been revealed to corrupt `1`. -/
  rev1 : Finset (Fin N) := ∅
  /-- Recorded branch-`0` mask bit values on `rev0`. -/
  val0 : BitString N := 0
  /-- Recorded branch-`1` mask bit values on `rev1`. -/
  val1 : BitString N := 0
  /-- Extracted branch bit and sampled full preimage once corrupt `1` collapses one branch. -/
  extracted : Option (Bool × BitString N) := none

/-- Revealed coordinate set for branch `b` (`false ↦ rev0`, `true ↦ rev1`). -/
@[expose] def StringOTSimState.rev {N : ℕ} (s : StringOTSimState N) (b : Bool) : Finset (Fin N) :=
  if b then s.rev1 else s.rev0

/-- Recorded mask-bit vector for branch `b` (`false ↦ val0`, `true ↦ val1`). -/
@[expose] def StringOTSimState.val {N : ℕ} (s : StringOTSimState N) (b : Bool) : BitString N :=
  if b then s.val1 else s.val0

/-- Record revealed coordinate `idx` with value `bit` on branch `b`. -/
@[expose] def StringOTSimState.recordRev {N : ℕ} (s : StringOTSimState N) (b : Bool)
    (idx : Fin N) (bit : Bool) : StringOTSimState N :=
  if b then
    { s with rev1 := insert idx s.rev1, val1 := Function.update s.val1 idx bit }
  else
    { s with rev0 := insert idx s.rev0, val0 := Function.update s.val0 idx bit }

/-- Whether all `N` dynamic `fot Bool` sessions `0, …, N - 1` have been delivered. -/
@[expose] def StringOTSimState.allDelivered {N : ℕ} (s : StringOTSimState N) : Bool :=
  (List.finRange N).all fun i => (s.sub i.val).delivered

theorem allDelivered_eq_true_iff {N : ℕ} (s : StringOTSimState N) :
    s.allDelivered = true ↔ ∀ i : Fin N, (s.sub i.val).delivered = true := by
  simp [StringOTSimState.allDelivered, List.all_eq_true]

/-- Extract the corrupted sender's effective string pair `(m₀, m₁)` from wire ciphertext `c` and
recorded bit-OT inputs in `s.sub`. -/
@[expose] def StringOTSimState.extractMsgs {N : ℕ} (s : StringOTSimState N) (l M : ℕ)
    (c : StringOTCipher) : OTMessages (List Bool) :=
  let r0 := List.ofFn fun i : Fin N => ((s.sub i.val).senderMsgs.map (·.m₀)).getD false
  let r1 := List.ofFn fun i : Fin N => ((s.sub i.val).senderMsgs.map (·.m₁)).getD false
  ⟨maskMsg false l M c.ct0 c.seed0 r0, maskMsg true l M c.ct1 c.seed1 r1⟩

theorem fitOTMessages_extractMsgs {N : ℕ} (s : StringOTSimState N) (l M : ℕ)
    (c : StringOTCipher) :
    fitOTMessages l (s.extractMsgs l M c) = s.extractMsgs l M c :=
  fitOTMessages_eq (length_maskMsg false l M _ _ _) (length_maskMsg true l M _ _ _)

/-- Oracle specification for ideal-world backdoor and corrupted-party queries to `fotFixedLen`. -/
abbrev IdealNetSpec :=
  netSpec (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)

/-- Poll `fotFixedLen`'s backdoor status (`1` oracle call). -/
@[expose] def queryIdealStatus : ProbOracleComp IdealNetSpec OTStatus := do
  match ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .query) with
  | .inr (.status st) => return st
  | _ => return ⟨false, false, false, false⟩

/-- Submit choice `b`, deliver, and query `fotFixedLen` as corrupt receiver `1` (`3` calls). -/
@[expose] def extractIdealMsg (b : Bool) : ProbOracleComp IdealNetSpec (List Bool) := do
  let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inl (1, .choose b))
  let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
  match ← ProbOracleComp.query (spec := IdealNetSpec) (.inl (1, .query)) with
  | .inl (some (.delivered m)) => return m
  | _ => return []

private theorem queryIdealStatus_isQueryBounded :
    OracleComp.IsQueryBounded queryIdealStatus 1 :=
  (OracleComp.IsCostBounded.query _).bind_zero_right fun r => by
    rcases r with _ | (_ | _) <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem extractIdealMsg_isQueryBounded (b : Bool) :
    OracleComp.IsQueryBounded (extractIdealMsg b) 3 :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_zero_right fun r => by
        rcases r with (_ | (_ | _)) | _ <;> exact OracleComp.IsCostBounded.pure _ 0

/-- Post-seed branch of `simDeliverCipher` for a corrupted receiver (`C = {1}`, `≤ 5` calls). -/
@[expose] noncomputable def simDeliverCipherCorruptRecv (len : ℕ → ℕ) (κ : ℕ)
    (seed0 seed1 : List Bool) (s : StringOTSimState (stringOTCount len κ)) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
        StringOTSimState (stringOTCount len κ)) :=
  let l := len κ
  let M := stringOTHashInput len κ
  let A0 := branchMat false l M (block (ofList (l * M) seed0))
  let A1 := branchMat true l M (block (ofList (l * M) seed1))
  letI : Decidable (IsSurjOn A0 s.rev0) := Classical.propDecidable _
  letI : Decidable (IsSurjOn A1 s.rev1) := Classical.propDecidable _
  if IsSurjOn A0 s.rev0 ∧ IsSurjOn A1 s.rev1 then do
    let ct0 ← ProbOracleComp.sample (uniformBits l)
    let ct1 ← ProbOracleComp.sample (uniformBits l)
    let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
    return (.inr (.inl (.cipher (some c))),
      { s with sentCipher := some c, extracted := none })
  else if ¬ IsSurjOn A0 s.rev0 ∧ IsSurjOn A1 s.rev1 then do
    let m0 ← extractIdealMsg false
    let r0 ← ProbOracleComp.sample
      (ProbComp.sampleFinset (affSet s.rev0 s.val0) (affSet_nonempty _ _))
    let ct1 ← ProbOracleComp.sample (uniformBits l)
    let c : StringOTCipher :=
      { seed0, seed1, ct0 := maskMsg false l M m0 seed0 (List.ofFn r0), ct1 }
    return (.inr (.inl (.cipher (some c))),
      { s with sentCipher := some c, extracted := some (false, r0) })
  else if IsSurjOn A0 s.rev0 ∧ ¬ IsSurjOn A1 s.rev1 then do
    let m1 ← extractIdealMsg true
    let r1 ← ProbOracleComp.sample
      (ProbComp.sampleFinset (affSet s.rev1 s.val1) (affSet_nonempty _ _))
    let ct0 ← ProbOracleComp.sample (uniformBits l)
    let c : StringOTCipher :=
      { seed0, seed1, ct0, ct1 := maskMsg true l M m1 seed1 (List.ofFn r1) }
    return (.inr (.inl (.cipher (some c))),
      { s with sentCipher := some c, extracted := some (true, r1) })
  else do
    let ct0 ← ProbOracleComp.sample (uniformBits l)
    let ct1 ← ProbOracleComp.sample (uniformBits l)
    let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
    return (.inr (.inl (.cipher (some c))), { s with sentCipher := some c })

/-- Helper handling `deliverCipher` in `stringOTSim` (`≤ 8` calls). -/
@[expose] noncomputable def simDeliverCipher (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : StringOTSimState (stringOTCount len κ)) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
        StringOTSimState (stringOTCount len κ)) :=
  let l := len κ
  let M := stringOTHashInput len κ
  if (0 : Fin 2) ∈ C || s.sentCipher.isSome then pure (.inr (.inl (.cipher none)), s)
  else do
    let st ← queryIdealStatus
    if !st.senderReady then return (.inr (.inl (.cipher none)), s)
    else do
      let seed0 ← ProbOracleComp.sample (uniformBits (l * M))
      let seed1 ← ProbOracleComp.sample (uniformBits (l * M))
      if (1 : Fin 2) ∉ C then do
        let ct0 ← ProbOracleComp.sample (uniformBits l)
        let ct1 ← ProbOracleComp.sample (uniformBits l)
        let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
        let sr' := if !s.outerAborted && s.recvCipher.isNone then some c else s.recvCipher
        let s1 := { s with sentCipher := some c, recvCipher := sr' }
        if s1.allDelivered && s1.recvCipher.isSome && !s1.outerAborted &&
            !s1.idealDelivered && !s1.idealAborted then do
          let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
          return (.inr (.inl (.cipher (some c))), { s1 with idealDelivered := true })
        else return (.inr (.inl (.cipher (some c))), s1)
      else
        simDeliverCipherCorruptRecv len κ seed0 seed1 s

/-- Helper handling `sub sid (.inr .deliver)` for `C = {1}` (`≤ 5` calls). -/
@[expose] noncomputable def simDeliverSubCorruptRecv (len : ℕ → ℕ) (κ : ℕ)
    (sid : ℕ) (hsid : sid < stringOTCount len κ)
    (s : StringOTSimState (stringOTCount len κ)) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
        StringOTSimState (stringOTCount len κ)) :=
  let l := len κ
  let M := stringOTHashInput len κ
  let idx : Fin (stringOTCount len κ) := ⟨sid, hsid⟩
  match (s.sub sid).receiverChoice with
  | none => pure (.inr (.inr (.inr .ack)), s)
  | some b => do
    let st ← queryIdealStatus
    if !st.senderReady then return (.inr (.inr (.inr .ack)), s)
    else
      let setBit (bit : Bool) (st0 : StringOTSimState (stringOTCount len κ)) :
          StringOTSimState (stringOTCount len κ) :=
        let st1 := st0.recordRev b idx bit
        let prev' : OTState Bool :=
          { st1.sub sid with senderMsgs := some ⟨bit, bit⟩, delivered := true }
        { st1 with sub := Function.update st1.sub sid prev' }
      match s.sentCipher with
      | none => do
        let bit ← ProbOracleComp.sample (ProbComp.uniform Bool)
        return (.inr (.inr (.inr .ack)), setBit bit s)
      | some c =>
        match s.extracted with
        | some (b0, r_ext) =>
          if b = b0 then
            return (.inr (.inr (.inr .ack)), setBit (r_ext idx) s)
          else do
            let bit ← ProbOracleComp.sample (ProbComp.uniform Bool)
            return (.inr (.inr (.inr .ack)), setBit bit s)
        | none =>
          let A := branchMat b l M (block (ofList (l * M) (c.seed b)))
          letI : Decidable (IsSurjOn A (insert idx (s.rev b))) := Classical.propDecidable _
          if IsSurjOn A (insert idx (s.rev b)) then do
            let bit ← ProbOracleComp.sample (ProbComp.uniform Bool)
            return (.inr (.inr (.inr .ack)), setBit bit s)
          else do
            let mb ← extractIdealMsg b
            let y := ofList l (c.ct b) + ofList l mb
            let F := fibSet A (s.rev b) (s.val b) y
            if hF : F.Nonempty then do
              let rb ← ProbOracleComp.sample (ProbComp.sampleFinset F hF)
              let s' := setBit (rb idx) s
              return (.inr (.inr (.inr .ack)), { s' with extracted := some (b, rb) })
            else
              return (.inr (.inr (.inr .ack)), s)

/-- Helper handling `sub sid (.inr .deliver)` for all `C` (`≤ 5` calls). -/
@[expose] noncomputable def simDeliverSub (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (s : StringOTSimState (stringOTCount len κ)) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
        StringOTSimState (stringOTCount len κ)) :=
  let l := len κ
  let M := stringOTHashInput len κ
  let N := stringOTCount len κ
  let prev := s.sub sid
  if prev.delivered || prev.aborted then
    pure (.inr (.inr (.inr .ack)), s)
  else if hsid : sid < N then
    if (0 : Fin 2) ∈ C then
      if (1 : Fin 2) ∈ C then
        if prev.senderMsgs.isSome && prev.receiverChoice.isSome then
          pure (.inr (.inr (.inr .ack)),
            { s with sub := Function.update s.sub sid { prev with delivered := true } })
        else pure (.inr (.inr (.inr .ack)), s)
      else
        if prev.senderMsgs.isNone then pure (.inr (.inr (.inr .ack)), s)
        else do
          let st ← queryIdealStatus
          if !st.receiverReady then return (.inr (.inr (.inr .ack)), s)
          else
            let s1 := { s with sub := Function.update s.sub sid { prev with delivered := true } }
            if s1.allDelivered && !s1.outerAborted && !s1.idealDelivered && !s1.idealAborted then
              match s1.recvCipher with
              | some c => do
                let _ ← ProbOracleComp.query (spec := IdealNetSpec)
                  (.inl (0, .send (s1.extractMsgs l M c)))
                let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
                return (.inr (.inr (.inr .ack)), { s1 with idealDelivered := true })
              | none => return (.inr (.inr (.inr .ack)), s1)
            else return (.inr (.inr (.inr .ack)), s1)
    else
      if (1 : Fin 2) ∈ C then
        simDeliverSubCorruptRecv len κ sid hsid s
      else do
        let st ← queryIdealStatus
        if st.senderReady && st.receiverReady then
          let s1 := { s with sub := Function.update s.sub sid { prev with delivered := true } }
          if s1.allDelivered && s1.recvCipher.isSome && !s1.outerAborted &&
              !s1.idealDelivered && !s1.idealAborted then do
            let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
            return (.inr (.inr (.inr .ack)), { s1 with idealDelivered := true })
          else return (.inr (.inr (.inr .ack)), s1)
        else return (.inr (.inr (.inr .ack)), s)
  else
    if (0 : Fin 2) ∈ C && (1 : Fin 2) ∈ C && prev.senderMsgs.isSome &&
        prev.receiverChoice.isSome then
      pure (.inr (.inr (.inr .ack)),
        { s with sub := Function.update s.sub sid { prev with delivered := true } })
    else pure (.inr (.inr (.inr .ack)), s)

private theorem isQueryBounded_if {α : Type} {p : Prop} [Decidable p]
    {a b : ProbOracleComp IdealNetSpec α} {k : ℕ}
    (ha : OracleComp.IsQueryBounded a k) (hb : OracleComp.IsQueryBounded b k) :
    OracleComp.IsQueryBounded (if p then a else b) k := by
  split_ifs
  · exact ha
  · exact hb

private theorem simDeliverCipher_isQueryBounded (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : StringOTSimState (stringOTCount len κ)) :
    OracleComp.IsQueryBounded (simDeliverCipher len κ C s) 8 := by
  have hbits (m : ℕ) :
      OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := IdealNetSpec) (uniformBits m)) 1 :=
    Machine.isQueryBounded_sample (uniformBits_isQueryBounded m)
  dsimp only [simDeliverCipher, simDeliverCipherCorruptRecv]
  refine isQueryBounded_if (OracleComp.IsCostBounded.pure _ _)
    ((queryIdealStatus_isQueryBounded.bind (m := 7) fun _ =>
      isQueryBounded_if (OracleComp.IsCostBounded.pure _ _)
        (((hbits _).bind (m := 6) fun _ => (hbits _).bind (m := 5) fun _ =>
          isQueryBounded_if
            (((hbits _).bind (m := 4) fun _ => (hbits _).bind (m := 3) fun _ => by
              split_ifs <;> first
                | exact ((OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)
                | exact OracleComp.IsCostBounded.pure _ _).mono (by omega))
            (by
              split_ifs <;> first
                | exact ((hbits _).bind fun _ => (hbits _).bind fun _ =>
                    OracleComp.IsCostBounded.pure _ 0).mono (by omega)
                | exact ((extractIdealMsg_isQueryBounded _).bind fun _ =>
                    (Machine.isQueryBounded_sample
                      (ProbComp.sampleFinset_isQueryBounded _ (affSet_nonempty _ _))).bind fun _ =>
                      (hbits _).bind_pure).mono (by omega))).mono (by omega))).mono (by omega))

private theorem simDeliverSubCorruptRecv_isQueryBounded (len : ℕ → ℕ) (κ : ℕ)
    (sid : ℕ) (hsid : sid < stringOTCount len κ)
    (s : StringOTSimState (stringOTCount len κ)) :
    OracleComp.IsQueryBounded (simDeliverSubCorruptRecv len κ sid hsid s) 8 := by
  have hunif : OracleComp.IsQueryBounded
      (ProbOracleComp.sample (spec := IdealNetSpec) (ProbComp.uniform Bool)) 1 :=
    Machine.isQueryBounded_sample
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))
  dsimp only [simDeliverSubCorruptRecv]
  cases (s.sub sid).receiverChoice with
  | none => exact OracleComp.IsCostBounded.pure _ _
  | some b =>
    refine (queryIdealStatus_isQueryBounded.bind (m := 7) fun _ =>
      isQueryBounded_if (OracleComp.IsCostBounded.pure _ _) ?_).mono (by omega)
    cases s.sentCipher with
    | none => exact (hunif.bind_pure).mono (by omega)
    | some _ =>
      cases s.extracted with
      | some _ =>
        exact isQueryBounded_if (OracleComp.IsCostBounded.pure _ _)
          ((hunif.bind_pure).mono (by omega))
      | none =>
        dsimp only
        split_ifs
        · exact (hunif.bind_pure).mono (by omega)
        · exact ((extractIdealMsg_isQueryBounded b).bind (m := 4) fun _ => by
            split_ifs
            · exact ((Machine.isQueryBounded_sample
                (ProbComp.sampleFinset_isQueryBounded _ _)).bind_pure).mono (by omega)
            · exact OracleComp.IsCostBounded.pure _ _).mono (by omega)

private theorem simDeliverSub_isQueryBounded (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sid : ℕ) (s : StringOTSimState (stringOTCount len κ)) :
    OracleComp.IsQueryBounded (simDeliverSub len κ C sid s) 8 := by
  dsimp only [simDeliverSub]
  refine isQueryBounded_if (OracleComp.IsCostBounded.pure _ _) ?_
  by_cases hsid : sid < stringOTCount len κ
  · rw [dite_eq_left hsid]
    refine isQueryBounded_if (isQueryBounded_if
        (isQueryBounded_if (OracleComp.IsCostBounded.pure _ _) (OracleComp.IsCostBounded.pure _ _))
        (isQueryBounded_if (OracleComp.IsCostBounded.pure _ _)
          ((queryIdealStatus_isQueryBounded.bind (m := 7) fun _ =>
            isQueryBounded_if (OracleComp.IsCostBounded.pure _ _) (by
              split_ifs
              · cases s.recvCipher <;> first
                  | exact OracleComp.IsCostBounded.pure _ _
                  | exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
                      (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)
              · exact OracleComp.IsCostBounded.pure _ _)).mono (by omega))))
      (isQueryBounded_if (simDeliverSubCorruptRecv_isQueryBounded len κ sid hsid s)
        ((queryIdealStatus_isQueryBounded.bind (m := 7) fun _ =>
          isQueryBounded_if (by
            split_ifs <;> first
              | exact ((OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)
              | exact OracleComp.IsCostBounded.pure _ _)
            (OracleComp.IsCostBounded.pure _ _)).mono (by omega)))
  · rw [dite_eq_right hsid]
    exact isQueryBounded_if (OracleComp.IsCostBounded.pure _ _) (OracleComp.IsCostBounded.pure _ _)

/-! ### Ideal-oracle evaluation helpers -/

/-- Ideal-world backdoor and corrupted-party oracle for `fotFixedLen len`. -/
@[expose] noncomputable def stringOTIdealOracle (len : ℕ → ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (s : FixedLenOTState) :
    PMF (IdealNetSpec q × FixedLenOTState) :=
  idealNetOracle (fotFixedLen len) C q s

theorem runWith_idealBackdoor (len : ℕ → ℕ) (C : Finset (Fin 2)) (bq : OTBackdoor)
    (sF : FixedLenOTState) :
    ProbOracleComp.runWith (stringOTIdealOracle len C)
      (ProbOracleComp.query (spec := IdealNetSpec) (.inr bq)) sF =
      PMF.pure (.inr (fotFixedLenBackdoor bq sF).1, (fotFixedLenBackdoor bq sF).2) := by
  rw [ProbOracleComp.runWith_query, stringOTIdealOracle]
  erw [idealNetOracle_inr]
  simp [fotFixedLen, StateT.run, ProbComp.eval_pure]

theorem runWith_idealCorruptInput (len : ℕ → ℕ) {C : Finset (Fin 2)} {i : Fin 2}
    (hi : i ∈ C) (x : OTInput (List Bool)) (sF : FixedLenOTState) :
    ProbOracleComp.runWith (stringOTIdealOracle len C)
      (ProbOracleComp.query (spec := IdealNetSpec) (.inl (i, x))) sF =
      PMF.pure (.inl (fotFixedLenInput i x sF).1, (fotFixedLenInput i x sF).2) := by
  rw [ProbOracleComp.runWith_query, stringOTIdealOracle]
  erw [idealNetOracle_inl]
  simp [hi, fotFixedLen, StateT.run, ProbComp.eval_pure]

theorem runWith_queryIdealStatus (len : ℕ → ℕ) (C : Finset (Fin 2)) (sF : FixedLenOTState) :
    ProbOracleComp.runWith (stringOTIdealOracle len C) queryIdealStatus sF =
      PMF.pure (sF.ot.status, sF) := by
  dsimp only [queryIdealStatus]
  rw [ProbOracleComp.runWith_bind, runWith_idealBackdoor]
  simp only [PMF.pure_bind, fotFixedLenBackdoor, ProbOracleComp.runWith_pure]

theorem runWith_extractIdealMsg (len : ℕ → ℕ) {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C)
    (b : Bool) {sF : FixedLenOTState} {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) (hrc : sF.ot.receiverChoice = none)
    (hab : sF.ot.aborted = false) :
    ProbOracleComp.runWith (stringOTIdealOracle len C) (extractIdealMsg b) sF =
      PMF.pure (msgs.select b,
        { sF with ot := { sF.ot with receiverChoice := some b, delivered := true } }) := by
  dsimp only [extractIdealMsg]
  rw [ProbOracleComp.runWith_bind, runWith_idealCorruptInput len h1]
  simp only [PMF.pure_bind, fotFixedLenInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hrc,
    Option.isNone_none]
  rw [ProbOracleComp.runWith_bind, runWith_idealBackdoor]
  simp only [PMF.pure_bind, fotFixedLenBackdoor, hsm, Option.isSome_some, hab, Bool.not_false,
    Bool.and_self, ↓reduceIte]
  rw [ProbOracleComp.runWith_bind, runWith_idealCorruptInput len h1]
  simp only [PMF.pure_bind, fotFixedLenInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
    OTState.receiverOutput, Bool.false_eq_true, ProbOracleComp.runWith_pure]

end StringOT

/-- Constant-budget (`≤ 8` calls per activation) straight-line dummy-adversary simulator realizing
`fotFixedLen len` from `stringOTProtocol len`.

This simulator is `noncomputable` (sampling uniformly from finite linear fibers and testing
finite-dimensional surjectivity via `Classical.propDecidable`), matching this library's
call-bounded statistical UC model (`EmulatesWithin` / `Realizes`). -/
@[expose] noncomputable def stringOTSim (len : ℕ → ℕ) :
    Adversary 2
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) :=
  fun κ C =>
    let l := len κ
    let M := stringOTHashInput len κ
    let N := stringOTCount len κ
    { State := StringOTSimState N
      init := pure {}
      handle
        | .inl _ => fun s => pure (.inl none, s)
        | .inr (.outer .deliverCipher) => simDeliverCipher len κ C
        | .inr (.outer (.corruptCipher c)) => fun s =>
          if (0 : Fin 2) ∈ C && (1 : Fin 2) ∉ C && !s.outerAborted && s.recvCipher.isNone then
            let s1 := { s with recvCipher := some c }
            if s1.allDelivered && !s1.idealDelivered && !s1.idealAborted then do
              let _ ← ProbOracleComp.query (spec := IdealNetSpec)
                (.inl (0, .send (s1.extractMsgs l M c)))
              let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
              return (.inr (.inl .ack), { s1 with idealDelivered := true })
            else pure (.inr (.inl .ack), s1)
          else pure (.inr (.inl .ack), s)
        | .inr (.outer .abort) => fun s =>
          if (1 : Fin 2) ∈ C || s.outerAborted then pure (.inr (.inl .ack), s)
          else if s.allDelivered && s.recvCipher.isSome then pure (.inr (.inl .ack), s)
          else
            let s1 := { s with outerAborted := true }
            if !s1.idealDelivered && !s1.idealAborted then do
              let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .abort)
              return (.inr (.inl .ack), { s1 with idealAborted := true })
            else pure (.inr (.inl .ack), s1)
        | .inr (.sub sid (.inl (i, x))) => fun s =>
          if i ∈ C then
            let p := fotBoolInput i x (s.sub sid)
            pure (.inr (.inr (.inl p.1)), { s with sub := Function.update s.sub sid p.2 })
          else pure (.inr (.inr (.inl none)), s)
        | .inr (.sub sid (.inr .query)) => fun s =>
          if sid < N && ((0 : Fin 2) ∉ C || (1 : Fin 2) ∉ C) then do
            let st ← queryIdealStatus
            let base := (s.sub sid).status
            return (.inr (.inr (.inr (.status
              { base with
                senderReady := if (0 : Fin 2) ∉ C then st.senderReady else base.senderReady
                receiverReady :=
                  if (1 : Fin 2) ∉ C then st.receiverReady else base.receiverReady }))), s)
          else pure (.inr (.inr (.inr (.status (s.sub sid).status))), s)
        | .inr (.sub sid (.inr .abort)) => fun s =>
          let prev := s.sub sid
          if prev.delivered then pure (.inr (.inr (.inr .ack)), s)
          else
            let s1 := { s with sub := Function.update s.sub sid { prev with aborted := true } }
            if sid < N && (1 : Fin 2) ∉ C && !s1.idealDelivered && !s1.idealAborted then do
              let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .abort)
              return (.inr (.inr (.inr .ack)), { s1 with idealAborted := true })
            else pure (.inr (.inr (.inr .ack)), s1)
        | .inr (.sub sid (.inr .deliver)) => simDeliverSub len κ C sid }

/-- `stringOTSim len` makes at most `8` oracle calls and private samples per activation,
uniformly in `len`, `κ`, and `C`. -/
theorem stringOTSim_polyBounded (len : ℕ → ℕ) : (stringOTSim len).PolyBounded 8 := by
  intro κ C
  rw [Polynomial.eval_ofNat]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with _ | (nq | ⟨sid, sq⟩)
  · exact OracleComp.IsCostBounded.pure _ _
  · cases nq with
    | deliverCipher => exact simDeliverCipher_isQueryBounded len κ C s
    | corruptCipher _ =>
      dsimp only [stringOTSim, StateT.run]
      split_ifs <;> first
        | exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)
        | exact OracleComp.IsCostBounded.pure _ _
    | abort =>
      dsimp only [stringOTSim, StateT.run]
      split_ifs <;> first
        | exact ((OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)
        | exact OracleComp.IsCostBounded.pure _ _
  · rcases sq with _ | (query | deliver | abort)
    · dsimp only [stringOTSim, StateT.run]
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ _
    · exact isQueryBounded_if ((queryIdealStatus_isQueryBounded.bind_pure).mono (by omega))
        (OracleComp.IsCostBounded.pure _ _)
    · exact simDeliverSub_isQueryBounded len κ C sid s
    · dsimp only [stringOTSim, StateT.run]
      split_ifs <;> first
        | exact ((OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)
        | exact OracleComp.IsCostBounded.pure _ _

namespace StringOT

/-- Initial state distribution of `stringOTRealEager len κ C`. -/
theorem eval_init_stringOTRealEager (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (stringOTRealEager len κ C).init.eval =
      PMF.pure (({} : StringOTState), fun _ : ℕ => ({} : OTState Bool)) := by
  have hinit : (stringOTRealEager len κ C).init =
      (pure ({}, fun _ => {}) : ProbComp (StringOTState × (ℕ → OTState Bool))) := by
    simp [stringOTRealEager, corruptRouter, Machine.comp, dynHybridWrap, hybridWrapWith,
      stringOTHybrid, eagerDynRouter, eagerDynSessionRouter]
  exact (congrArg ProbComp.eval hinit).trans (ProbComp.eval_pure _)

theorem eval_init_stringOTIdeal (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C).init.eval =
      PMF.pure (({} : StringOTSimState (stringOTCount len κ)),
        ({ msgLen := len κ } : FixedLenOTState)) := by
  have hinit : (execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C).init =
      (pure ({}, { msgLen := len κ }) :
        ProbComp (StringOTSimState (stringOTCount len κ) × FixedLenOTState)) := by
    simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, stringOTSim, corruptRouter,
      IdealFunctionality.toProtocol, fotFixedLen]
  exact (congrArg ProbComp.eval hinit).trans (ProbComp.eval_pure _)

/-- Combined query type of the string-OT dummy-adversary execution environment. -/
abbrev StringOTExecQ :=
  Fin 2 × OTInput (List Bool) ⊕ RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ

/-- Oracle specification of the string-OT dummy-adversary execution environment. -/
abbrev StringOTExecSpec :=
  execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
    (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)

/-- One closed step of the eager real-world execution `stringOTRealEager len κ C`. -/
@[expose] noncomputable def realStep (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : StringOTExecQ)
    (s : StringOTState × (ℕ → OTState Bool)) :
    PMF (StringOTExecSpec q × (StringOTState × (ℕ → OTState Bool))) :=
  Machine.closeEval (((stringOTRealEager len κ C).handle q).run s)

/-- One closed step of the ideal-world execution `fotFixedLen len` with `stringOTSim len`. -/
@[expose] noncomputable def idealStep (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : StringOTExecQ)
    (s : StringOTSimState (stringOTCount len κ) × FixedLenOTState) :
    PMF (StringOTExecSpec q × (StringOTSimState (stringOTCount len κ) × FixedLenOTState)) :=
  Machine.closeEval
    (((execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C).handle q).run s)

theorem realStep_inl (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (x : OTInput (List Bool)) (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inl (i, x)) s =
      if i ∈ C then PMF.pure (none, s)
      else (Machine.closeEval ((eagerDynRouter C).runFrom
        (liftDynParty (((stringOTHybrid len κ C).handle (.inl (i, x))).run s.1)) s.2)).map
        fun ((r, sH'), sub') => (r, (sH', sub')) := by
  unfold realStep
  rcases s with ⟨sH, sub⟩
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
    erw [corruptRouter_handle_inl_of_mem _ _ hi, Machine.closeEval_pure]
    rfl
  · simp only [hi, ↓reduceIte]
    erw [corruptRouter_handle_inl_of_notMem _ _ hi, Machine.closeEval_comp_handle]
    rfl

theorem realStep_inr_inl (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (x : OTInput (List Bool)) (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inr (.inl (i, x))) s = PMF.pure (.inl none, s) := by
  unfold realStep
  rcases s with ⟨sH, sub⟩
  by_cases hi : i ∈ C
  · erw [closeEval_corruptRouter_inr_inl_mem _ _ hi, Machine.closeEval_comp_handle]
    have h0 : ((stringOTHybrid len κ C).handle (.inl (i, x))).run sH = pure (none, sH) := by
      fin_cases i
      · change (0 : Fin 2) ∈ C at hi
        simp [stringOTHybrid, hi, StateT.run]
      · change (1 : Fin 2) ∈ C at hi
        simp [stringOTHybrid, hi, StateT.run]
    change PMF.map _ (PMF.map _ (Machine.closeEval ((eagerDynRouter C).runFrom
      (liftDynParty (((stringOTHybrid len κ C).handle (.inl (i, x))).run sH)) sub))) = _
    rw [h0]
    erw [liftDynParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map,
      PMF.pure_map]
    rfl
  · exact closeEval_corruptRouter_inr_inl_notMem _ _ hi _ _

theorem realStep_outer (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (nq : StringOTNetQ)
    (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inr (.inr (.outer nq))) s =
      (Machine.closeEval ((eagerDynRouter C).runFrom
        (liftDynParty (((stringOTHybrid len κ C).handle (.inr nq)).run s.1)) s.2)).map
        fun ((r, sH'), sub') => (.inr (.inl r), (sH', sub')) := by
  unfold realStep
  rcases s with ⟨sH, sub⟩
  have hhandle :
      ((dynHybridWrap (NQ := RoutedNetQ 2 (OTInput Bool) OTBackdoor)
          (NR := RoutedNetR (OTOutput Bool) OTBackdoorReply)
          (stringOTHybrid len κ C)).handle (.inr (.outer nq))).run sH =
        (fun p => (Sum.inl p.1, p.2)) <$>
          liftDynParty (NQ := RoutedNetQ 2 (OTInput Bool) OTBackdoor)
            (NR := RoutedNetR (OTOutput Bool) OTBackdoorReply)
            (((stringOTHybrid len κ C).handle (.inr nq)).run sH) :=
    (congrArg
      (liftDynParty (NQ := RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (NR := RoutedNetR (OTOutput Bool) OTBackdoorReply))
      (StateT.run_map _ _ (sH : (stringOTHybrid len κ C).State))).trans
      (OracleComp.interpret_map _ _ _)
  erw [closeEval_corruptRouter_inr_inr, Machine.closeEval_comp_handle, hhandle,
    Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  rfl

theorem realStep_sub (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor) (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inr (.inr (.sub sid sq))) s =
      let p := routedPure C fotBoolInput fotBoolBackdoor sq (s.2 sid)
      PMF.pure (.inr (.inr p.1), (s.1, Function.update s.2 sid p.2)) := by
  unfold realStep
  rcases s with ⟨sH, sub⟩
  erw [closeEval_corruptRouter_inr_inr, Machine.closeEval_comp_handle]
  change PMF.map _ (PMF.map _ (Machine.closeEval ((eagerDynRouter C).runFrom
    (ProbOracleComp.query (sid, Sum.inr sq) >>= fun r => pure (Sum.inr r, sH)) sub))) = _
  erw [Machine.runFrom_bind, runFrom_eagerDynSessionRouter_query_inr, pure_bind,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
  rfl

theorem idealStep_inr (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) :
    idealStep len κ C (.inr q) (sS, sF) =
      (ProbOracleComp.runWith (stringOTIdealOracle len C)
        ((stringOTSim len κ C).handle q sS) sF).map
        (fun ((r, sS'), sF') => (r, (sS', sF'))) :=
  closeEval_execMachine_ideal_inr (fotFixedLen len) (stringOTSim len) κ C q sS sF

theorem idealStep_inl_of_mem (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∈ C) (x : OTInput (List Bool))
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) :
    idealStep len κ C (.inl (i, x)) (sS, sF) = PMF.pure (none, (sS, sF)) :=
  closeEval_execMachine_ideal_inl_of_mem (fotFixedLen len) (stringOTSim len) κ hi x (sS, sF)

theorem idealStep_inl_of_notMem (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : OTInput (List Bool))
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) :
    idealStep len κ C (.inl (i, x)) (sS, sF) =
      let p := fotFixedLenInput i x sF
      PMF.pure (p.1, (sS, p.2)) := by
  refine (closeEval_execMachine_ideal_inl_of_notMem (fotFixedLen len)
    (stringOTSim len) κ hi x (sS, sF)).trans ?_
  simp only [fotFixedLen, StateT.run, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem eq_init_of_mem_support_stringOTIdeal {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s : (execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C).State}
    (hs : s ∈ (execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C).init.eval.support) :
    (s : StringOTSimState (stringOTCount len κ) × FixedLenOTState) =
      ({}, { msgLen := len κ }) := by
  let s' : StringOTSimState (stringOTCount len κ) × FixedLenOTState := s
  have h' : s' ∈ (PMF.pure (({} : StringOTSimState (stringOTCount len κ)),
      ({ msgLen := len κ } : FixedLenOTState))).support :=
    (congrArg (fun p : PMF (StringOTSimState (stringOTCount len κ) × FixedLenOTState) =>
      s' ∈ p.support) (eval_init_stringOTIdeal len κ C)).mp hs
  exact (PMF.mem_support_pure_iff _ _).mp h'

theorem eval_exec_stringOT_of_kernel (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (Inv : StringOTSimState (stringOTCount len κ) × FixedLenOTState → Prop)
    (μ : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool)))
    (hstep : ∀ q (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState),
      Inv (sS, sF) →
      (μ (sS, sF)).bind (fun t => realStep len κ C q t) =
      (idealStep len κ C q (sS, sF)).bind fun y => (μ y.2).map fun t => (y.1, t))
    (hkeep : ∀ q (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState),
      Inv (sS, sF) → ∀ y ∈ (idealStep len κ C q (sS, sF)).support, Inv y.2)
    (hinit : PMF.pure (({} : StringOTState), fun _ : ℕ => ({} : OTState Bool)) =
      μ ({}, { msgLen := len κ }))
    (hinitInv : Inv ({}, { msgLen := len κ }))
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (z : List Bool) :
    (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval := by
  rw [exec_dummyAdversary, eval_run_corruptRouter_stringOTProtocol_eq_eager]
  refine Machine.eval_run_eq_of_kernel (stringOTRealEager len κ C)
    (execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C) Inv μ
    (fun q s hs => hstep q s.1 s.2 hs)
    (fun q s hs y hy => hkeep q s.1 s.2 hs y hy) ?_ ?_ (Z κ z)
  · erw [eval_init_stringOTRealEager, eval_init_stringOTIdeal, PMF.pure_bind]
    exact hinit
  · intro s hs
    exact eq_init_of_mem_support_stringOTIdeal hs ▸ hinitInv

theorem closeTo_exec_stringOT_of_kernel (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (Inv : StringOTSimState (stringOTCount len κ) × FixedLenOTState → Prop)
    (μ : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool)))
    (budget : StringOTSimState (stringOTCount len κ) × FixedLenOTState → ENNReal)
    (δ : ENNReal)
    (hinit : PMF.pure (({} : StringOTState), fun _ : ℕ => ({} : OTState Bool)) =
      μ ({}, { msgLen := len κ }))
    (hinitInv : Inv ({}, { msgLen := len κ }) ∧ budget ({}, { msgLen := len κ }) ≤ δ)
    (hstep : ∀ q (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState)
      (k₁ : StringOTExecSpec q × (StringOTState × (ℕ → OTState Bool)) → PMF Bool)
      (k₂ : StringOTExecSpec q ×
        (StringOTSimState (stringOTCount len κ) × FixedLenOTState) → PMF Bool),
      Inv (sS, sF) →
      (∀ r (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState),
        Inv (sS', sF') →
        Cslib.Probability.CloseTo
          ((μ (sS', sF')).bind fun t => k₁ (r, t)) (k₂ (r, (sS', sF'))) (budget (sS', sF'))) →
      Cslib.Probability.CloseTo
        ((μ (sS, sF)).bind fun t => (realStep len κ C q t).bind k₁)
        ((idealStep len κ C q (sS, sF)).bind k₂)
        (budget (sS, sF)))
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (z : List Bool) :
    Cslib.Probability.CloseTo
      (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval δ := by
  rw [exec_dummyAdversary, eval_run_corruptRouter_stringOTProtocol_eq_eager]
  refine Machine.closeTo_eval_run_of_kernel (stringOTRealEager len κ C)
    (execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C) Inv μ budget δ (Z κ z)
    ?_ ?_ (fun q s k₁ k₂ hs hk =>
      hstep q s.1 s.2 k₁ k₂ hs (fun r sS' sF' h => hk r (sS', sF') h))
  · erw [eval_init_stringOTRealEager, eval_init_stringOTIdeal, PMF.pure_bind]
    exact hinit
  · intro s hs
    exact eq_init_of_mem_support_stringOTIdeal hs ▸ hinitInv

/-! ### Shared `fot Bool` and honest-receiver polling helpers across corruption cases -/

theorem fotBoolInput_delivered (i : Fin 2) (x : OTInput Bool) (s : OTState Bool) :
    (fotBoolInput i x s).2.delivered = s.delivered := by
  fin_cases i <;> cases x <;> simp [fotBoolInput] <;> split_ifs <;> rfl

theorem fotBoolInput_aborted (i : Fin 2) (x : OTInput Bool) (s : OTState Bool) :
    (fotBoolInput i x s).2.aborted = s.aborted := by
  fin_cases i <;> cases x <;> simp [fotBoolInput] <;> split_ifs <;> rfl

theorem fotBoolInput_senderMsgs_of_one (x : OTInput Bool) (s : OTState Bool) :
    (fotBoolInput 1 x s).2.senderMsgs = s.senderMsgs := by
  cases x <;> simp [fotBoolInput]
  split_ifs <;> rfl

theorem fotBoolInput_receiverChoice_of_zero (x : OTInput Bool) (s : OTState Bool) :
    (fotBoolInput 0 x s).2.receiverChoice = s.receiverChoice := by
  cases x <;> simp [fotBoolInput]
  split_ifs <;> rfl

theorem fotBoolInput_senderMsgs_mono (x : OTInput Bool) {s : OTState Bool}
    (hs : s.senderMsgs.isSome = true) :
    (fotBoolInput 0 x s).2.senderMsgs = s.senderMsgs := by
  cases x <;> simp [fotBoolInput, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.mp hs]

theorem fotBoolInput_receiverChoice_mono (x : OTInput Bool) {s : OTState Bool}
    (hs : s.receiverChoice.isSome = true) :
    (fotBoolInput 1 x s).2.receiverChoice = s.receiverChoice := by
  cases x <;> simp [fotBoolInput, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.mp hs]

theorem realStep_sub_abort_noop (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    {s : StringOTState × (ℕ → OTState Bool)} (hdel : (s.2 sid).delivered = true) :
    realStep len κ C (.inr (.inr (.sub sid (.inr .abort)))) s =
      PMF.pure (.inr (.inr (.inr .ack)), s) := by
  rw [realStep_sub]
  simp only [routedPure_inr, fotBoolBackdoor, hdel, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Function.update_eq_self]

theorem realStep_sub_deliver_noop (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    {s : StringOTState × (ℕ → OTState Bool)}
    (h : ((s.2 sid).delivered || (s.2 sid).aborted) = true ∨
      (s.2 sid).senderMsgs.isSome = false ∨ (s.2 sid).receiverChoice.isSome = false) :
    realStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) s =
      PMF.pure (.inr (.inr (.inr .ack)), s) := by
  rw [realStep_sub]
  simp only [routedPure_inr, fotBoolBackdoor]
  rcases h with hda | hsm | hrc
  · rcases Bool.or_eq_true _ _ |>.mp hda with hd | ha
    · have hupd : Function.update s.2 sid { s.2 sid with delivered := true } = s.2 :=
        Function.update_eq_self_iff.mpr <| by
          rcases h' : s.2 sid with ⟨sm, rc, d, a⟩
          simp_all
      split_ifs <;> simp [hupd]
    · simp only [ha, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Function.update_eq_self]
  · simp only [hsm, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
  · simp only [hrc, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Function.update_eq_self]

private theorem allDelivered_of_pollSubState_ready {N : ℕ} {sS : StringOTSimState N}
    {sub : ℕ → OTState Bool} {bits : List Bool}
    (hdelEq : ∀ i : Fin N, (sub i.val).delivered = (sS.sub i.val).delivered)
    (habEq : ∀ i : Fin N, (sub i.val).aborted = (sS.sub i.val).aborted)
    (hp : pollSubState sub N = .ready bits) :
    sS.allDelivered = true := by
  refine (allDelivered_eq_true_iff sS).mpr fun i => ?_
  by_contra hnd
  have hnd' : (sS.sub i.val).delivered = false := Bool.eq_false_iff.mpr hnd
  by_cases hab : ∃ j : Fin N, (sS.sub j.val).aborted = true
  · obtain ⟨j, hj⟩ := hab
    have hpa := pollSubState_eq_aborted (sub := sub) (k := N)
      ⟨j.val, j.isLt, by rw [habEq j, hj]⟩
    rw [hpa] at hp
    exact OTPollResult.noConfusion hp
  · push Not at hab
    have hpp := pollSubState_eq_pending (sub := sub) (k := N)
      (fun j hj => (habEq ⟨j, hj⟩).trans (Bool.eq_false_iff.mpr (hab ⟨j, hj⟩)))
      ⟨i.val, i.isLt, by rw [hdelEq i, hnd']⟩
    rw [hpp] at hp
    exact OTPollResult.noConfusion hp

theorem receiver_query_of_sub_eq {l M : ℕ} {sS : StringOTSimState (2 * l + M)}
    {sF : FixedLenOTState} {sub : ℕ → OTState Bool}
    (hdelEq : ∀ i : Fin (2 * l + M), (sub i.val).delivered = (sS.sub i.val).delivered)
    (habEq : ∀ i : Fin (2 * l + M), (sub i.val).aborted = (sS.sub i.val).aborted)
    (hidealDel : sF.ot.delivered = sS.idealDelivered)
    (hidealAb : sF.ot.aborted = sS.idealAborted)
    (habIff : sS.idealAborted = true ↔
      sS.outerAborted = true ∨ ∃ i : Fin (2 * l + M), (sS.sub i.val).aborted = true)
    (hdelIff : sS.idealDelivered = true → sS.allDelivered = true)
    (hready : sS.idealAborted = false → sS.outerAborted = false → sS.allDelivered = true →
      (∀ i : Fin (2 * l + M), (sS.sub i.val).aborted = false) →
      (match pollSubState sub (2 * l + M) with
        | .aborted => some .aborted
        | .pending => none
        | .ready bits =>
          match sF.ot.receiverChoice, sS.recvCipher with
          | some b, some c => some (.delivered (maskMsg b l M (c.ct b) (c.seed b) bits))
          | _, _ => none) = sF.ot.receiverOutput) :
    (if sS.outerAborted then some .aborted
     else match pollSubState sub (2 * l + M) with
       | .aborted => some .aborted
       | .pending => none
       | .ready bits =>
         match sF.ot.receiverChoice, sS.recvCipher with
         | some b, some c => some (.delivered (maskMsg b l M (c.ct b) (c.seed b) bits))
         | _, _ => none) = sF.ot.receiverOutput := by
  by_cases hab : sS.idealAborted = true
  · have hF : sF.ot.receiverOutput = some .aborted := by
      simp [OTState.receiverOutput, hidealAb, hab]
    rw [hF]
    rcases habIff.mp hab with ho | ⟨i, hi⟩
    · simp [ho]
    · by_cases ho : sS.outerAborted = true
      · simp [ho]
      · simp only [ho, Bool.false_eq_true, ↓reduceIte]
        have hp : pollSubState sub (2 * l + M) = .aborted :=
          pollSubState_eq_aborted ⟨i.val, i.isLt, by rw [habEq i, hi]⟩
        simp [hp]
  · have habF : sS.idealAborted = false := Bool.eq_false_iff.mpr hab
    have hnoOut : sS.outerAborted = false := by
      by_contra h
      exact hab (habIff.mpr (Or.inl (Bool.eq_true_of_not_eq_false h)))
    have hnoSub : ∀ i : Fin (2 * l + M), (sS.sub i.val).aborted = false := fun i => by
      by_contra h
      exact hab (habIff.mpr (Or.inr ⟨i, Bool.eq_true_of_not_eq_false h⟩))
    simp only [hnoOut, Bool.false_eq_true, ↓reduceIte]
    by_cases hdel : sS.allDelivered = true
    · exact hready habF hnoOut hdel hnoSub
    · have hnd : sS.idealDelivered = false := by
        by_contra h
        exact hdel (hdelIff (Bool.eq_true_of_not_eq_false h))
      have hex : ∃ i < 2 * l + M, (sub i).delivered = false := by
        have hnotall : ¬ ∀ i : Fin (2 * l + M), (sS.sub i.val).delivered = true :=
          fun h => hdel ((allDelivered_eq_true_iff sS).mpr h)
        push Not at hnotall
        obtain ⟨i, hi⟩ := hnotall
        exact ⟨i.val, i.isLt, (hdelEq i).trans (Bool.eq_false_iff.mpr hi)⟩
      have hp := pollSubState_eq_pending
        (fun i hi => (habEq ⟨i, hi⟩).trans (hnoSub ⟨i, hi⟩)) hex
      simp [hp, OTState.receiverOutput, hidealAb, habF, hidealDel, hnd]

theorem uniformOfFinset_affSet_empty {N : ℕ} (v : BitString N) :
    Probability.PMF.uniformOfFinset (affSet ∅ v) (affSet_nonempty _ _) =
      Probability.PMF.uniformOfFintype (BitString N) := by
  ext r
  simp [affSet_empty, Probability.PMF.uniformOfFinset_apply,
    Probability.PMF.uniformOfFintype_apply]

theorem uniform_mask_disintegrate_pair {l M : ℕ}
    {S0 S1 : Finset (Fin (2 * l + M))} {k0 k1 : BitString (2 * l + M)}
    (m0 m1 seed0 seed1 : List Bool)
    (hs0 : IsSurjOn (branchMat false l M (block (ofList (l * M) seed0))) S0)
    (hs1 : IsSurjOn (branchMat true l M (block (ofList (l * M) seed1))) S1)
    {β : Type} (f : List Bool → List Bool → BitString (2 * l + M) → BitString (2 * l + M) → PMF β) :
    ((Probability.PMF.uniformOfFinset (affSet S0 k0) (affSet_nonempty _ _)).bind fun r0 =>
      (Probability.PMF.uniformOfFinset (affSet S1 k1) (affSet_nonempty _ _)).bind fun r1 =>
        f (maskMsg false l M m0 seed0 (List.ofFn r0))
          (maskMsg true l M m1 seed1 (List.ofFn r1)) r0 r1) =
      (uniformList l).bind fun ct0 => (uniformList l).bind fun ct1 =>
        (Probability.PMF.uniformOfFinset
            (fibSet (branchMat false l M (block (ofList (l * M) seed0)))
              S0 k0 (ofList l ct0 + ofList l m0)) (fibSet_nonempty hs0 _ _)).bind fun r0 =>
          (Probability.PMF.uniformOfFinset
              (fibSet (branchMat true l M (block (ofList (l * M) seed1)))
                S1 k1 (ofList l ct1 + ofList l m1)) (fibSet_nonempty hs1 _ _)).bind fun r1 =>
            f ct0 ct1 r0 r1 := by
  rw [uniform_mask_disintegrate (l := l) (M := M) false m0 seed0 (k := k0) hs0
    (f := fun ct0 r0 =>
      (Probability.PMF.uniformOfFinset (affSet S1 k1) (affSet_nonempty _ _)).bind fun r1 =>
        f ct0 (maskMsg true l M m1 seed1 (List.ofFn r1)) r0 r1)]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ct0 _ => ?_
  rw [_root_.PMF.bind_comm (Probability.PMF.uniformOfFinset _ _),
    uniform_mask_disintegrate (l := l) (M := M) true m1 seed1 (k := k1) hs1
      (f := fun ct1 r1 =>
        (Probability.PMF.uniformOfFinset
          (fibSet (branchMat false l M (block (ofList (l * M) seed0)))
            S0 k0 (ofList l ct0 + ofList l m0)) (fibSet_nonempty hs0 _ _)).bind fun r0 =>
          f ct0 ct1 r0 r1)]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ct1 _ => ?_
  exact _root_.PMF.bind_comm (Probability.PMF.uniformOfFinset _ _) _ _

private theorem realStep_party0_choose_or_query (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {x : OTInput (List Bool)} (hx : ∀ m, x ≠ .send m)
    (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inl (0, x)) s = PMF.pure (none, s) := by
  cases x with
  | send m => exact absurd rfl (hx m)
  | choose _ | query =>
    rw [realStep_inl]
    simp only [h0, ↓reduceIte, stringOTHybrid, StateT.run, liftDynParty_pure]
    uc_norm

private theorem realStep_party0_send_of_some (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (msgs : OTMessages (List Bool))
    {s : StringOTState × (ℕ → OTState Bool)} {m0 : OTMessages (List Bool)}
    (hsm : s.1.sender.msgs = some m0) :
    realStep len κ C (.inl (0, .send msgs)) s = PMF.pure (none, s) := by
  rw [realStep_inl]
  simp only [h0, ↓reduceIte, stringOTHybrid, StateT.run, hsm, liftDynParty_pure]
  uc_norm

/-- Real-world step of `stringOTRealEager` on honest sender `0`'s first `.send` input. -/
theorem realStep_party0_send_of_none (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (msgs : OTMessages (List Bool))
    {s : StringOTState × (ℕ → OTState Bool)} (hsm : s.1.sender.msgs = none) :
    realStep len κ C (.inl (0, .send msgs)) s =
      (Probability.PMF.uniformOfFintype (BitString (stringOTCount len κ))).bind fun r0 =>
      (Probability.PMF.uniformOfFintype (BitString (stringOTCount len κ))).map fun r1 =>
        (none, ({ s.1 with
          sender := { s.1.sender with
            msgs := some (fitOTMessages (len κ) msgs)
            masks := some (List.ofFn r0, List.ofFn r1) } },
          sendSubState (List.ofFn r0) (List.ofFn r1) (stringOTCount len κ) s.2)) := by
  rw [realStep_inl]
  simp only [h0, ↓reduceIte, stringOTHybrid, StateT.run, hsm,
    closeEval_runFrom_liftDynParty_sample_bind, eval_uniformBits, PMF.map_bind, uniformList,
    PMF.bind_map, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r0 _ => ?_
  rw [PMF.map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r1 _ => ?_
  rw [liftDynParty_bind]
  uc_norm
  rw [runFrom_eagerDynRouter_sendBitOTLoop h0]
  uc_norm
  simp only [liftDynParty_pure]
  uc_norm

theorem realStep_party1_send (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (msgs : OTMessages (List Bool))
    (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inl (1, .send msgs)) s = PMF.pure (none, s) := by
  rw [realStep_inl]
  simp only [h1, ↓reduceIte, stringOTHybrid, show (1 : Fin 2) ≠ 0 by decide, StateT.run,
    liftDynParty_pure]
  uc_norm

theorem realStep_party1_choose_of_none (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (b : Bool) {s : StringOTState × (ℕ → OTState Bool)}
    (hrc : s.1.receiver.choice.isNone = true) :
    realStep len κ C (.inl (1, .choose b)) s =
      PMF.pure (none,
        ({ s.1 with receiver := { s.1.receiver with choice := some b } },
          chooseSubState b (stringOTCount len κ) s.2)) := by
  rw [realStep_inl]
  simp only [h1, ↓reduceIte, stringOTHybrid, show (1 : Fin 2) ≠ 0 by decide, StateT.run, hrc]
  change (Machine.closeEval ((eagerDynRouter C).runFrom
    (liftDynParty (chooseBitOTLoop b (stringOTCount len κ) >>= _)) _)).map _ = _
  rw [liftDynParty_bind]
  uc_norm
  rw [runFrom_eagerDynRouter_chooseBitOTLoop h1 b]
  uc_norm
  simp only [liftDynParty_pure]
  uc_norm

theorem realStep_party1_choose_of_some (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (b : Bool) {s : StringOTState × (ℕ → OTState Bool)}
    (hrc : s.1.receiver.choice.isNone = false) :
    realStep len κ C (.inl (1, .choose b)) s = PMF.pure (none, s) := by
  rw [realStep_inl]
  simp only [h1, ↓reduceIte, stringOTHybrid, show (1 : Fin 2) ≠ 0 by decide, StateT.run, hrc,
    Bool.false_eq_true, ↓reduceIte, liftDynParty_pure]
  uc_norm

theorem realStep_party1_query (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inl (1, .query)) s =
      PMF.pure
        (if s.1.receiver.aborted then some .aborted
         else match pollSubState s.2 (stringOTCount len κ) with
           | .aborted => some .aborted
           | .pending => none
           | .ready bits =>
             match s.1.receiver.choice, s.1.receiver.recvCipher with
             | some b, some c =>
               some (.delivered (maskMsg b (len κ) (stringOTHashInput len κ)
                 (c.ct b) (c.seed b) bits))
             | _, _ => none,
         s) := by
  rw [realStep_inl]
  simp only [h1, ↓reduceIte, stringOTHybrid, show (1 : Fin 2) ≠ 0 by decide, StateT.run]
  by_cases ho : s.1.receiver.aborted = true
  · simp only [ho, ↓reduceIte, liftDynParty_pure]
    uc_norm
  · simp only [ho, Bool.false_eq_true, ↓reduceIte]
    change (Machine.closeEval ((eagerDynRouter C).runFrom
      (liftDynParty (pollBitOTLoop (stringOTCount len κ) >>= _)) _)).map _ = _
    rw [liftDynParty_bind]
    uc_norm
    rw [runFrom_eagerDynRouter_pollBitOTLoop h1]
    uc_norm
    cases pollSubState s.2 (stringOTCount len κ) with
    | aborted | pending =>
      simp only [liftDynParty_pure]
      uc_norm
    | ready bits =>
      cases s.1.receiver.choice <;> cases s.1.receiver.recvCipher <;> (
        simp only [liftDynParty_pure]
        uc_norm)

theorem realStep_outer_deliverCipher_noop (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {s : StringOTState × (ℕ → OTState Bool)}
    (h : ((0 : Fin 2) ∈ C || s.1.sender.sentCipher.isSome) = true ∨
      s.1.sender.msgs = none) :
    realStep len κ C (.inr (.inr (.outer .deliverCipher))) s =
      PMF.pure (.inr (.inl (.cipher none)), s) := by
  rw [realStep_outer]
  rcases h with hguard | hsm
  · simp only [stringOTHybrid, StateT.run, hguard, ↓reduceIte, liftDynParty_pure]
    uc_norm
  · simp only [stringOTHybrid, StateT.run, hsm]
    split_ifs <;> (simp only [liftDynParty_pure]; uc_norm)

theorem realStep_outer_deliverCipher_active (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {s : StringOTState × (ℕ → OTState Bool)}
    {msgs : OTMessages (List Bool)} {r0 r1 : List Bool}
    (hsc : s.1.sender.sentCipher = none) (hsm : s.1.sender.msgs = some msgs)
    (hm : s.1.sender.masks = some (r0, r1)) :
    realStep len κ C (.inr (.inr (.outer .deliverCipher))) s =
      (uniformList (len κ * stringOTHashInput len κ)).bind fun seed0 =>
      (uniformList (len κ * stringOTHashInput len κ)).map fun seed1 =>
        let c : StringOTCipher :=
          { seed0, seed1
            ct0 := maskMsg false (len κ) (stringOTHashInput len κ) msgs.m₀ seed0 r0
            ct1 := maskMsg true (len κ) (stringOTHashInput len κ) msgs.m₁ seed1 r1 }
        let recv' :=
          if (1 : Fin 2) ∉ C && !s.1.receiver.aborted && s.1.receiver.recvCipher.isNone then
            { s.1.receiver with recvCipher := some c }
          else s.1.receiver
        (.inr (.inl (.cipher (some c))),
          ({ sender := { s.1.sender with sentCipher := some c }, receiver := recv' }, s.2)) := by
  rw [realStep_outer]
  simp only [stringOTHybrid, StateT.run, h0, decide_false, hsc, Option.isSome_none, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, hsm, hm, closeEval_runFrom_liftDynParty_sample_bind,
    eval_uniformBits, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun seed0 _ => ?_
  rw [PMF.map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun seed1 _ => ?_
  simp only [liftDynParty_pure]
  uc_norm

theorem realStep_outer_corruptCipher_noop (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (c : StringOTCipher) (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inr (.inr (.outer (.corruptCipher c)))) s =
      PMF.pure (.inr (.inl .ack), s) := by
  rw [realStep_outer]
  simp only [stringOTHybrid, StateT.run, h0, decide_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, liftDynParty_pure]
  uc_norm

theorem realStep_outer_abort_noop (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {s : StringOTState × (ℕ → OTState Bool)}
    (h : ((1 : Fin 2) ∈ C || s.1.receiver.aborted) = true) :
    realStep len κ C (.inr (.inr (.outer .abort))) s = PMF.pure (.inr (.inl .ack), s) := by
  rw [realStep_outer]
  simp only [stringOTHybrid, StateT.run, h, ↓reduceIte, liftDynParty_pure]
  uc_norm

private theorem realStep_outer_abort_of_ready (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {s : StringOTState × (ℕ → OTState Bool)}
    (hnoOut : s.1.receiver.aborted = false) (hrcF : s.1.receiver.choice.isSome = true)
    (hrcS : s.1.receiver.recvCipher.isSome = true) {bits : List Bool}
    (hp : pollSubState s.2 (stringOTCount len κ) = .ready bits) :
    realStep len κ C (.inr (.inr (.outer .abort))) s = PMF.pure (.inr (.inl .ack), s) := by
  rw [realStep_outer]
  simp only [stringOTHybrid, StateT.run, h1, hnoOut, decide_false, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, hrcF, hrcS, Bool.and_self, liftDynParty_bind]
  uc_norm
  rw [runFrom_eagerDynRouter_pollBitOTLoop h1]
  uc_norm
  simp only [hp, liftDynParty_pure]
  uc_norm

private theorem realStep_outer_abort_of_not_ready (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {s : StringOTState × (ℕ → OTState Bool)}
    (hnoOut : s.1.receiver.aborted = false)
    (hnot : ¬ (s.1.receiver.choice.isSome = true ∧ s.1.receiver.recvCipher.isSome = true ∧
      ∃ bits, pollSubState s.2 (stringOTCount len κ) = .ready bits)) :
    realStep len κ C (.inr (.inr (.outer .abort))) s =
      PMF.pure (.inr (.inl .ack),
        ({ s.1 with receiver := { s.1.receiver with aborted := true } }, s.2)) := by
  rw [realStep_outer]
  simp only [stringOTHybrid, StateT.run, h1, hnoOut, decide_false, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  by_cases hcr : (s.1.receiver.choice.isSome && s.1.receiver.recvCipher.isSome) = true
  · simp only [hcr, ↓reduceIte, liftDynParty_bind]
    uc_norm
    rw [runFrom_eagerDynRouter_pollBitOTLoop h1]
    uc_norm
    cases hp : pollSubState s.2 (stringOTCount len κ) with
    | ready bits =>
      exact absurd ⟨(Bool.and_eq_true _ _ |>.mp hcr).1,
        (Bool.and_eq_true _ _ |>.mp hcr).2, bits, hp⟩ hnot
    | aborted | pending =>
      simp only [liftDynParty_pure]
      uc_norm
  · simp only [hcr, Bool.false_eq_true, ↓reduceIte, liftDynParty_pure]
    uc_norm

theorem realStep_sub_query_eq (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inr (.inr (.sub sid (.inr .query)))) s =
      PMF.pure (.inr (.inr (.inr (.status (s.2 sid).status))), s) := by
  rw [realStep_sub]
  simp only [routedPure_inr, fotBoolBackdoor, Function.update_eq_self]

theorem idealStep_sub_abort_noop (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} (sF : FixedLenOTState)
    (hdel : (sS.sub sid).delivered = true) :
    idealStep len κ C (.inr (.inr (.sub sid (.inr .abort)))) (sS, sF) =
      PMF.pure (.inr (.inr (.inr .ack)), (sS, sF)) := by
  simp [idealStep_inr, stringOTSim, hdel, ProbOracleComp.runWith_pure]

theorem idealStep_sub_deliver_noop_da (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} (sF : FixedLenOTState)
    (hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = true) :
    idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      PMF.pure (.inr (.inr (.inr .ack)), (sS, sF)) := by
  simp [idealStep_inr, stringOTSim, simDeliverSub, hda, ProbOracleComp.runWith_pure]

private theorem idealStep_outer_abort_not_ready (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hguard : ((1 : Fin 2) ∈ C || sS.outerAborted) = false)
    (hready : (sS.allDelivered && sS.recvCipher.isSome) = false)
    (hnd : sS.idealDelivered = false)
    (hdelEq : sF.ot.delivered = sS.idealDelivered) (habEq : sF.ot.aborted = sS.idealAborted) :
    idealStep len κ C (.inr (.inr (.outer .abort))) (sS, sF) =
      PMF.pure (.inr (.inl .ack),
        ({ sS with outerAborted := true, idealAborted := true },
          { sF with ot := { sF.ot with aborted := true } })) := by
  by_cases hab : sS.idealAborted = true
  · rw [idealStep_inr]
    simp only [stringOTSim, hguard, hready, Bool.false_eq_true, ↓reduceIte, hab, Bool.not_true,
      Bool.and_false, ProbOracleComp.runWith_pure, PMF.pure_map]
    cases sS
    rcases sF with ⟨ml, ⟨sm, rc, d, a⟩⟩
    obtain rfl : a = true := habEq.trans hab
    simp_all
  · have habF : sS.idealAborted = false := Bool.eq_false_iff.mpr hab
    rw [idealStep_inr]
    simp only [stringOTSim, hguard, hready, Bool.false_eq_true, ↓reduceIte, hnd, habF,
      Bool.not_false, Bool.and_self, ProbOracleComp.runWith_bind]
    rw [runWith_idealBackdoor]
    simp [fotFixedLenBackdoor, hdelEq, hnd, ProbOracleComp.runWith_pure]

theorem step_party0_of_kernel (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (x : OTInput (List Bool))
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hml : sF.msgLen = len κ)
    (realState : StringOTSimState (stringOTCount len κ) → FixedLenOTState →
      Option (BitString (stringOTCount len κ) × BitString (stringOTCount len κ)) →
      StringOTState × (ℕ → OTState Bool))
    (maskLaw : OTMessages (List Bool) → StringOTSimState (stringOTCount len κ) →
      PMF (BitString (stringOTCount len κ) × BitString (stringOTCount len κ)))
    (kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool)))
    (P : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop)
    (hker : ∀ sF', kernel (sS, sF') = match sF'.ot.senderMsgs with
      | none => PMF.pure (realState sS sF' none)
      | some m => (maskLaw m sS).map fun p => realState sS sF' (some p))
    (hmsgs : ∀ om, (realState sS sF om).1.sender.msgs = sF.ot.senderMsgs)
    (hmaskNone : ∀ msgs, sF.ot.senderMsgs = none →
      maskLaw (fitOTMessages (len κ) msgs) sS =
        (Probability.PMF.uniformOfFintype (BitString (stringOTCount len κ))).bind fun r0 =>
          (Probability.PMF.uniformOfFintype (BitString (stringOTCount len κ))).map
            fun r1 => (r0, r1))
    (hupd : ∀ msgs (r0 r1 : BitString (stringOTCount len κ)), sF.ot.senderMsgs = none →
      let sF' : FixedLenOTState :=
        { sF with ot := { sF.ot with senderMsgs := some (fitOTMessages (len κ) msgs) } }
      ({ (realState sS sF none).1 with sender :=
          { (realState sS sF none).1.sender with
            msgs := some (fitOTMessages (len κ) msgs)
            masks := some (List.ofFn r0, List.ofFn r1) } },
        sendSubState (List.ofFn r0) (List.ofFn r1) (stringOTCount len κ)
          (realState sS sF none).2) =
        realState sS sF' (some (r0, r1)))
    (hP0 : P sS sF)
    (hP1 : ∀ msgs, sF.ot.senderMsgs = none →
      P sS { sF with ot := { sF.ot with senderMsgs := some (fitOTMessages (len κ) msgs) } }) :
    (kernel (sS, sF)).bind (realStep len κ C (.inl (0, x))) =
      (idealStep len κ C (.inl (0, x)) (sS, sF)).bind
        (fun (r, st') => (kernel st').map (r, ·)) ∧
    ∀ r sS' sF', (r, (sS', sF')) ∈ (idealStep len κ C (.inl (0, x)) (sS, sF)).support →
      P sS' sF' := by
  have hnoop (hnot : ∀ msgs, x ≠ .send msgs) :
      (kernel (sS, sF)).bind (realStep len κ C (.inl (0, x))) =
        (idealStep len κ C (.inl (0, x)) (sS, sF)).bind
          (fun (r, st') => (kernel st').map (r, ·)) ∧
      ∀ r sS' sF', (r, (sS', sF')) ∈ (idealStep len κ C (.inl (0, x)) (sS, sF)).support →
        P sS' sF' := by
    have hideal : idealStep len κ C (.inl (0, x)) (sS, sF) = PMF.pure (none, (sS, sF)) := by
      cases x with
      | send msgs => exact absurd rfl (hnot msgs)
      | choose _ | query => simp [idealStep_inl_of_notMem len κ h0, fotFixedLenInput]
    refine ⟨?_, fun r sS' sF' hy => ?_⟩
    · rw [hideal, PMF.pure_bind]
      dsimp only
      rw [hker sF]
      cases sF.ot.senderMsgs with
      | none =>
        rw [PMF.pure_bind, realStep_party0_choose_or_query len κ h0 hnot, PMF.pure_map]
      | some m =>
        rw [PMF.bind_map, PMF.map_comp]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun p _ => ?_
        exact realStep_party0_choose_or_query len κ h0 hnot _
    · simp only [hideal, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
      obtain ⟨_, rfl, rfl⟩ := hy
      exact hP0
  cases x with
  | choose _ | query => exact hnoop (fun _ h => by cases h)
  | send msgs =>
    cases hsm : sF.ot.senderMsgs with
    | some m0 =>
      have hideal : idealStep len κ C (.inl (0, .send msgs)) (sS, sF) =
          PMF.pure (none, (sS, sF)) := by
        simp [idealStep_inl_of_notMem len κ h0, fotFixedLenInput, hsm]
      refine ⟨?_, fun r sS' sF' hy => ?_⟩
      · rw [hideal, PMF.pure_bind]
        dsimp only
        rw [hker sF, hsm]
        dsimp only
        rw [PMF.bind_map, PMF.map_comp]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun p _ => ?_
        exact realStep_party0_send_of_some len κ h0 msgs (m0 := m0) ((hmsgs (some p)).trans hsm)
      · simp only [hideal, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
        obtain ⟨_, rfl, rfl⟩ := hy
        exact hP0
    | none =>
      have hideal : idealStep len κ C (.inl (0, .send msgs)) (sS, sF) =
          PMF.pure (none, (sS, { sF with ot :=
            { sF.ot with senderMsgs := some (fitOTMessages (len κ) msgs) } })) := by
        rw [idealStep_inl_of_notMem len κ h0]
        simp [fotFixedLenInput, hsm, hml]
      refine ⟨?_, fun r sS' sF' hy => ?_⟩
      · rw [hideal, PMF.pure_bind]
        dsimp only
        rw [hker sF, hsm, PMF.pure_bind, hker _]
        dsimp only
        rw [realStep_party0_send_of_none len κ h0 msgs ((hmsgs none).trans hsm), hmaskNone msgs hsm]
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun r0 _ => ?_
        rw [PMF.map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun r1 _ => ?_
        dsimp only [Function.comp_def]
        rw [hupd msgs r0 r1 hsm]
      · simp only [hideal, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
        obtain ⟨_, rfl, rfl⟩ := hy
        exact hP1 msgs hsm

theorem honestRecv_abort_ready_iff {N : ℕ}
    {sS : StringOTSimState N} {sF : FixedLenOTState} {sub : ℕ → OTState Bool}
    (hsubDel : ∀ i : Fin N, (sub i.val).delivered = (sS.sub i.val).delivered)
    (hsubAb : ∀ i : Fin N, (sub i.val).aborted = (sS.sub i.val).aborted)
    (hready : sS.allDelivered = true →
      sF.ot.receiverChoice.isSome = true ∧
      ∃ bits : ℕ → Bool, ∀ i < N, (sub i).receiverOutput = some (.delivered (bits i))) :
    (sF.ot.receiverChoice.isSome = true ∧ sS.recvCipher.isSome = true ∧
        ∃ bits, pollSubState sub N = .ready bits) ↔
      (sS.allDelivered = true ∧ sS.recvCipher.isSome = true) := by
  constructor
  · rintro ⟨_, hrcS, _, hp⟩
    exact ⟨allDelivered_of_pollSubState_ready hsubDel hsubAb hp, hrcS⟩
  · rintro ⟨hall, hrcS⟩
    obtain ⟨hrcF, bits, hsubOut⟩ := hready hall
    exact ⟨hrcF, hrcS, List.ofFn fun i : Fin N => bits i.val, pollSubState_eq_ready hsubOut⟩

theorem idealAborted_false_of_allDelivered_update {N : ℕ}
    {sS : StringOTSimState N} (sid : ℕ)
    (ho : sS.outerAborted = false) (hna : (sS.sub sid).aborted = false)
    (habIff : sS.idealAborted = true ↔
      sS.outerAborted = true ∨ ∃ j : Fin N, (sS.sub j.val).aborted = true)
    (hnotBoth : ∀ j : Fin N, ¬ ((sS.sub j.val).delivered = true ∧ (sS.sub j.val).aborted = true))
    (hall1 :
      ({ sS with
          sub := Function.update sS.sub sid { sS.sub sid with delivered := true } }).allDelivered =
        true) :
    sS.idealAborted = false := by
  refine Bool.eq_false_iff.mpr fun ha => ?_
  rcases habIff.mp ha with ho' | ⟨j, hj⟩
  · simp [ho'] at ho
  · have hdj := (allDelivered_eq_true_iff _).mp hall1 j
    by_cases heq : j.val = sid
    · simp [heq, hna] at hj
    · update_simp at hdj
      exact hnotBoth j ⟨hdj, hj⟩

theorem realStep_sub_backdoor_of_proj (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (bq : OTBackdoor) {s s' : StringOTState × (ℕ → OTState Bool)} {v : OTState Bool}
    (h1 : s'.1 = s.1)
    (hbq : fotBoolBackdoor bq (s.2 sid) = (.ack, v))
    (h2 : ∀ j, s'.2 j = Function.update s.2 sid v j) :
    realStep len κ C (.inr (.inr (.sub sid (.inr bq)))) s =
      PMF.pure (.inr (.inr (.inr .ack)), s') := by
  rw [realStep_sub, routedPure_inr, hbq]
  dsimp only
  congr 1
  exact Prod.ext rfl (Prod.ext h1.symm (funext fun j => (h2 j).symm))

theorem step_honestRecv_outer_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool)))
    (P : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop)
    (hdelEq : sF.ot.delivered = sS.idealDelivered)
    (habEq : sF.ot.aborted = sS.idealAborted)
    (hdelIff : sS.idealDelivered = true → sS.allDelivered = true ∧ sS.recvCipher.isSome = true)
    (hrecvAb : ∀ t ∈ (kernel (sS, sF)).support, t.1.receiver.aborted = sS.outerAborted)
    (hreadyIff : ∀ t ∈ (kernel (sS, sF)).support,
      (t.1.receiver.choice.isSome = true ∧ t.1.receiver.recvCipher.isSome = true ∧
          ∃ bits, pollSubState t.2 (stringOTCount len κ) = .ready bits) ↔
        (sS.allDelivered = true ∧ sS.recvCipher.isSome = true))
    (hkerAb : kernel ({ sS with outerAborted := true, idealAborted := true },
        { sF with ot := { sF.ot with aborted := true } }) =
      (kernel (sS, sF)).map fun t =>
        ({ t.1 with receiver := { t.1.receiver with aborted := true } }, t.2))
    (hP0 : P sS sF)
    (hP1 : sS.idealDelivered = false →
      P { sS with outerAborted := true, idealAborted := true }
        { sF with ot := { sF.ot with aborted := true } }) :
    (kernel (sS, sF)).bind (realStep len κ C (.inr (.inr (.outer .abort)))) =
      (idealStep len κ C (.inr (.inr (.outer .abort))) (sS, sF)).bind
        (fun (r, st') => (kernel st').map (r, ·)) ∧
    ∀ r sS' sF', (r, (sS', sF')) ∈
        (idealStep len κ C (.inr (.inr (.outer .abort))) (sS, sF)).support →
      P sS' sF' := by
  by_cases ho : sS.outerAborted = true
  · have hideal : idealStep len κ C (.inr (.inr (.outer .abort))) (sS, sF) =
        PMF.pure (.inr (.inl .ack), (sS, sF)) := by
      simp [idealStep_inr, stringOTSim, h1, ho, ProbOracleComp.runWith_pure]
    refine ⟨?_, fun _ _ _ hy => by
      simp only [hideal, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
      obtain ⟨_, rfl, rfl⟩ := hy
      exact hP0⟩
    rw [hideal, PMF.pure_bind]
    dsimp only
    rw [PMF.map]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun t ht =>
      realStep_outer_abort_noop len κ C (by simp [hrecvAb t ht, ho])
  · have hnoOut : sS.outerAborted = false := Bool.eq_false_iff.mpr ho
    have hguard : ((1 : Fin 2) ∈ C || sS.outerAborted) = false := by simp [h1, hnoOut]
    by_cases hready : (sS.allDelivered && sS.recvCipher.isSome) = true
    · have hideal : idealStep len κ C (.inr (.inr (.outer .abort))) (sS, sF) =
          PMF.pure (.inr (.inl .ack), (sS, sF)) := by
        simp [idealStep_inr, stringOTSim, hguard, hready, ProbOracleComp.runWith_pure]
      refine ⟨?_, fun _ _ _ hy => by
        simp only [hideal, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
        obtain ⟨_, rfl, rfl⟩ := hy
        exact hP0⟩
      rw [hideal, PMF.pure_bind]
      dsimp only
      rw [PMF.map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun t ht => ?_
      obtain ⟨hrcF, hrcS, _, hp⟩ := (hreadyIff t ht).mpr (Bool.and_eq_true _ _ |>.mp hready)
      exact realStep_outer_abort_of_ready len κ h1 ((hrecvAb t ht).trans hnoOut) hrcF hrcS hp
    · have hnotBoth : ¬ (sS.allDelivered = true ∧ sS.recvCipher.isSome = true) :=
        fun h => hready (Bool.and_eq_true _ _ |>.mpr h)
      have hnd : sS.idealDelivered = false :=
        Bool.eq_false_iff.mpr fun h => hnotBoth (hdelIff h)
      have hideal := idealStep_outer_abort_not_ready len κ hguard (Bool.eq_false_iff.mpr hready)
        hnd hdelEq habEq
      refine ⟨?_, fun _ _ _ hy => by
        simp only [hideal, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
        obtain ⟨_, rfl, rfl⟩ := hy
        exact hP1 hnd⟩
      rw [hideal, PMF.pure_bind]
      dsimp only
      rw [hkerAb, PMF.map_comp, PMF.map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun t ht => ?_
      exact realStep_outer_abort_of_not_ready len κ h1 ((hrecvAb t ht).trans hnoOut)
        fun h => hnotBoth ((hreadyIff t ht).mp h)

theorem update_sub_field_eq {α : Type} (f : OTState Bool → α) (sub : ℕ → OTState Bool)
    (sid : ℕ) (v : OTState Bool) (hv : f v = f (sub sid)) (j : ℕ) :
    f (Function.update sub sid v j) = f (sub j) := by
  by_cases hj : j = sid
  · subst hj
    update_simp using hv
  · update_simp

theorem idealStep_sub_abort_trig (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (sid : ℕ) (hlt : sid < stringOTCount len κ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hnd : (sS.sub sid).delivered = false) (hdelEq : sF.ot.delivered = sS.idealDelivered)
    (hnotDel : sS.idealDelivered = false) (habF : sS.idealAborted = false) :
    idealStep len κ C (.inr (.inr (.sub sid (.inr .abort)))) (sS, sF) =
      PMF.pure (.inr (.inr (.inr .ack)),
        ({ sS with
            sub := Function.update sS.sub sid { sS.sub sid with aborted := true }
            idealAborted := true },
          { sF with ot := { sF.ot with aborted := true } })) := by
  rw [idealStep_inr]
  simp only [stringOTSim, hnd, Bool.false_eq_true, ↓reduceIte, hlt, decide_true, h1,
    not_false_eq_true, hnotDel, habF, Bool.not_false, Bool.and_self, ProbOracleComp.runWith_bind]
  rw [runWith_idealBackdoor]
  simp [fotFixedLenBackdoor, hdelEq, hnotDel, ProbOracleComp.runWith_pure]

end StringOT

end Cslib.Crypto.Protocols.UC
