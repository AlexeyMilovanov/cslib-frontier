/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Functionality.FirstWriteTableConcrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# UC Public-Key Encryption: Prefix-Replay Lemma, Core State, and Pre-Key Alignment

This module supplies the reusable building blocks for the single-challenge 1CCA hybrid reduction in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Reduction`:

1. A deterministic-tree prefix-replay equality (`map_fst_run_interpret_splitFullOracle`) tailored
   to the saved-coin UC PKE hybrid split: a two-phase adversary on fixed coins logs Phase-1 oracle
   replies, freezes its state once a single trigger query fires (avoiding duplication of the core
   state), injects a challenge word at the trigger during Phase-2 replay, and finishes executing
   under a Phase-2 oracle that agrees with the original oracle on post-injection states. It is
   kept locally in `UCPKE` because `Adversary` and `Reduction` are its only consumers.
2. Internal secret-key-free core hybrid state (`UCPKEInternal.CorePKEState`), its binary encodings,
   total decoding, and pre-key alignment lifting `E.keyGen κ` out of `hybridOracle`, shared across
   the UCPKE reduction modules via `UCPKEInternal`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SplitP1State`, `Cslib.Crypto.Protocols.UC.SplitP2State`,
  `Cslib.Crypto.Protocols.UC.splitFullOracle`, `Cslib.Crypto.Protocols.UC.splitP1Oracle`,
  `Cslib.Crypto.Protocols.UC.splitP2Oracle`, `Cslib.Crypto.Protocols.UC.runSplit`: two-phase
  prefix-replay state and semantic oracles on a deterministic function-oracle tree.

## Main results

* `Cslib.Crypto.Protocols.UC.map_fst_run_interpret_splitFullOracle`: exact output-law identity for
  two-phase prefix replay on deterministic `OracleComp` trees.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1 and Definition 12.2, pp. 467–468).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Generic two-phase prefix replay on deterministic function-oracle trees -/

/-- Phase-1 prefix-logging state for deterministic-tree replay (fields in serialized wire order).
Once `challenge = some m`, both `core` and `revLog` stay frozen, so the pre-trigger state is
preserved without duplicating `core`. -/
structure SplitP1State (S M : Type) : Type where
  /-- Trigger payload captured at the unique split query, if reached. -/
  challenge : Option M := none
  /-- Phase-1 replies recorded in reverse order (`head` is the most recent reply). -/
  revLog : List (List Bool) := []
  /-- Current (or frozen pre-trigger) core state. -/
  core : S
  deriving DecidableEq, Repr

/-- Phase-2 replay state for deterministic-tree replay (fields in serialized wire order). -/
structure SplitP2State (S : Type) : Type where
  /-- Whether the challenge word has already been injected at the trigger query. -/
  injected : Bool := false
  /-- Remaining Phase-1 replies to replay verbatim, in forward order. -/
  replay : List (List Bool) := []
  /-- Frozen pre-trigger core state (during replay) or live post-injection core state. -/
  core : S
  deriving DecidableEq, Repr

section GenericReplay

variable {Q S M α : Type}

/-- Full single-pass stateful function oracle with a single trigger handler `chal` / `inject`. -/
@[expose] noncomputable def splitFullOracle (chal : M → PMF (List Bool))
    (step : Q → S → PMF (List Bool × S)) (trig : Q → S → Option M)
    (inject : Q → S → M → List Bool → List Bool × S) (q : Q) : StateT S PMF (List Bool) :=
  fun s =>
    match trig q s with
    | some m => (chal m).map (inject q s m)
    | none => step q s

/-- Phase-1 stateful function oracle that logs replies in reverse and freezes upon `trig`. -/
@[expose] noncomputable def splitP1Oracle (step : Q → S → PMF (List Bool × S))
    (trig : Q → S → Option M) (q : Q) : StateT (SplitP1State S M) PMF (List Bool) :=
  fun st =>
    match st.challenge with
    | some _ => PMF.pure ([], st)
    | none =>
      match trig q st.core with
      | some m => PMF.pure ([], { st with challenge := some m })
      | none => (step q st.core).map fun p =>
          (p.1, { st with core := p.2, revLog := p.1 :: st.revLog })

/-- Phase-2 stateful function oracle that pops `replay`, injects `ct` at the first post-replay
trigger query via `trig2`, and then delegates to `step2 ct`. -/
@[expose] noncomputable def splitP2Oracle (step2 : List Bool → Q → S → PMF (List Bool × S))
    (trig2 : Q → S → Option M) (inject : Q → S → M → List Bool → List Bool × S)
    (ct : List Bool) (q : Q) : StateT (SplitP2State S) PMF (List Bool) :=
  fun st =>
    match st.replay with
    | r :: rest => PMF.pure (r, { st with replay := rest })
    | [] =>
      if st.injected then
        (step2 ct q st.core).map fun p => (p.1, { st with core := p.2 })
      else
        match trig2 q st.core with
        | some m =>
          let p := inject q st.core m ct
          PMF.pure (p.1, { core := p.2, replay := [], injected := true })
        | none => (step2 ct q st.core).map fun p => (p.1, { st with core := p.2 })

/-- Two-phase split-and-replay execution of a deterministic oracle tree `t`. -/
@[expose] noncomputable def runSplit (chal : M → PMF (List Bool))
    (step : Q → S → PMF (List Bool × S)) (step2 : List Bool → Q → S → PMF (List Bool × S))
    (trig trig2 : Q → S → Option M) (inject : Q → S → M → List Bool → List Bool × S)
    (t : OracleComp (fun _ : Q => List Bool) α) (s : S) : PMF α :=
  ((OracleComp.interpret (splitP1Oracle step trig) t).run ⟨none, [], s⟩).bind fun p =>
    match p.2.challenge with
    | some m => (chal m).bind fun ct =>
        ((OracleComp.interpret (splitP2Oracle step2 trig2 inject ct) t).run
          ⟨false, p.2.revLog.reverse, p.2.core⟩).map Prod.fst
    | none => PMF.pure p.1

private theorem runP1_frozen (step : Q → S → PMF (List Bool × S)) (trig : Q → S → Option M)
    (t : OracleComp (fun _ : Q => List Bool) α) :
    ∃ a, ∀ (s : S) (rev : List (List Bool)) (m : M),
      (OracleComp.interpret (splitP1Oracle step trig) t).run ⟨some m, rev, s⟩ =
        PMF.pure (a, ⟨some m, rev, s⟩) := by
  induction t using OracleComp.induction with
  | pure a => exact ⟨a, fun _ _ _ => rfl⟩
  | query_bind q cont ih =>
    obtain ⟨a, ha⟩ := ih []
    refine ⟨a, fun s rev m => ?_⟩
    change ((splitP1Oracle step trig q ⟨some m, rev, s⟩).bind fun p =>
      (OracleComp.interpret (splitP1Oracle step trig) (cont p.1)).run p.2) = _
    simp only [splitP1Oracle, PMF.pure_bind]
    exact ha s rev m

private theorem runP1_shift (step : Q → S → PMF (List Bool × S)) (trig : Q → S → Option M)
    (t : OracleComp (fun _ : Q => List Bool) α) (s : S) (rev suf : List (List Bool)) :
    (OracleComp.interpret (splitP1Oracle step trig) t).run ⟨none, rev ++ suf, s⟩ =
      ((OracleComp.interpret (splitP1Oracle step trig) t).run ⟨none, rev, s⟩).map
        fun p => (p.1, { p.2 with revLog := p.2.revLog ++ suf }) := by
  induction t using OracleComp.induction generalizing s rev with
  | pure a =>
    change PMF.pure (a, SplitP1State.mk none (rev ++ suf) s) =
      (PMF.pure (a, SplitP1State.mk none rev s)).map _
    simp only [PMF.pure_map]
  | query_bind q cont ih =>
    change ((splitP1Oracle step trig q ⟨none, rev ++ suf, s⟩).bind fun p =>
        (OracleComp.interpret (splitP1Oracle step trig) (cont p.1)).run p.2) =
      (((splitP1Oracle step trig q ⟨none, rev, s⟩).bind fun p =>
        (OracleComp.interpret (splitP1Oracle step trig) (cont p.1)).run p.2)).map _
    dsimp only [splitP1Oracle]
    cases htr : trig q s with
    | some m =>
      obtain ⟨a, ha⟩ := runP1_frozen step trig (cont [])
      simp only [PMF.pure_bind, ha, PMF.pure_map]
    | none =>
      simp only [PMF.bind_map, PMF.map_bind, Function.comp_def, ← List.cons_append]
      exact congrArg _ (funext fun p => ih p.1 p.2 (p.1 :: rev))

private theorem runP2_injected (chal : M → PMF (List Bool))
    (step : Q → S → PMF (List Bool × S)) (step2 : List Bool → Q → S → PMF (List Bool × S))
    (trig trig2 : Q → S → Option M) (inject : Q → S → M → List Bool → List Bool × S)
    (Inv : List Bool → S → Prop)
    (htrig_none : ∀ ct s, Inv ct s → ∀ q, trig q s = none)
    (hstep_eq : ∀ ct s, Inv ct s → ∀ q, step2 ct q s = step q s)
    (hstep_inv : ∀ ct s, Inv ct s → ∀ q r s', (r, s') ∈ (step q s).support → Inv ct s')
    (ct : List Bool) (t : OracleComp (fun _ : Q => List Bool) α) (s : S) (hinv : Inv ct s) :
    ((OracleComp.interpret (splitP2Oracle step2 trig2 inject ct) t).run ⟨true, [], s⟩).map
        Prod.fst =
      ((OracleComp.interpret (splitFullOracle chal step trig inject) t).run s).map Prod.fst := by
  induction t using OracleComp.induction generalizing s with
  | pure a =>
    change (PMF.pure (a, SplitP2State.mk true [] s)).map Prod.fst = (PMF.pure (a, s)).map Prod.fst
    simp only [PMF.pure_map]
  | query_bind q cont ih =>
    change (((splitP2Oracle step2 trig2 inject ct q ⟨true, [], s⟩).bind fun p =>
        (OracleComp.interpret (splitP2Oracle step2 trig2 inject ct) (cont p.1)).run p.2)).map
        Prod.fst =
      (((splitFullOracle chal step trig inject q s).bind fun p =>
        (OracleComp.interpret (splitFullOracle chal step trig inject) (cont p.1)).run p.2)).map
        Prod.fst
    simp only [splitP2Oracle, ↓reduceIte, splitFullOracle, htrig_none ct s hinv q,
      hstep_eq ct s hinv q, PMF.bind_map, PMF.map_bind, Function.comp_def]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hm =>
      ih r s' (hstep_inv ct s hinv q r s' hm)

/-- Exact two-phase prefix-replay equality on any deterministic oracle tree `t`, assuming `trig2`
agrees with `trig` on triggered queries, injection establishes a post-injection invariant `Inv`
that disables further triggers and is preserved by `step`, and `step2` agrees with `step` under
`Inv`. -/
theorem map_fst_run_interpret_splitFullOracle (chal : M → PMF (List Bool))
    (step : Q → S → PMF (List Bool × S)) (step2 : List Bool → Q → S → PMF (List Bool × S))
    (trig trig2 : Q → S → Option M) (inject : Q → S → M → List Bool → List Bool × S)
    (Inv : List Bool → S → Prop)
    (htrig2 : ∀ q s m, trig q s = some m → trig2 q s = some m)
    (hinj : ∀ q s m ct, trig q s = some m → Inv ct (inject q s m ct).2)
    (htrig_none : ∀ ct s, Inv ct s → ∀ q, trig q s = none)
    (hstep_eq : ∀ ct s, Inv ct s → ∀ q, step2 ct q s = step q s)
    (hstep_inv : ∀ ct s, Inv ct s → ∀ q r s', (r, s') ∈ (step q s).support → Inv ct s')
    (t : OracleComp (fun _ : Q => List Bool) α) (s : S) :
    ((OracleComp.interpret (splitFullOracle chal step trig inject) t).run s).map Prod.fst =
      runSplit chal step step2 trig trig2 inject t s := by
  induction t using OracleComp.induction generalizing s with
  | pure a =>
    change (PMF.pure (a, s)).map Prod.fst = (PMF.pure (a, SplitP1State.mk none [] s)).bind _
    simp only [pmf_norm]
  | query_bind q cont ih =>
    unfold runSplit
    change (((splitFullOracle chal step trig inject q s).bind fun p =>
        (OracleComp.interpret (splitFullOracle chal step trig inject) (cont p.1)).run p.2)).map
        Prod.fst =
      (((splitP1Oracle step trig q ⟨none, [], s⟩).bind fun p =>
        (OracleComp.interpret (splitP1Oracle step trig) (cont p.1)).run p.2)).bind _
    dsimp only [splitFullOracle, splitP1Oracle]
    cases htr : trig q s with
    | some m =>
      obtain ⟨a, ha⟩ := runP1_frozen step trig (cont [])
      simp only [pmf_norm, ha, List.reverse_nil]
      refine congrArg _ (funext fun ct => ?_)
      change ((OracleComp.interpret (splitFullOracle chal step trig inject)
          (cont (inject q s m ct).1)).run (inject q s m ct).2).map Prod.fst =
        (((splitP2Oracle step2 trig2 inject ct q ⟨false, [], s⟩).bind fun p =>
          (OracleComp.interpret (splitP2Oracle step2 trig2 inject ct) (cont p.1)).run p.2)).map
          Prod.fst
      simp only [splitP2Oracle, Bool.false_eq_true, ↓reduceIte, htrig2 q s m htr, PMF.pure_bind]
      exact (runP2_injected chal step step2 trig trig2 inject Inv htrig_none hstep_eq hstep_inv ct
        (cont (inject q s m ct).1) (inject q s m ct).2 (hinj q s m ct htr)).symm
    | none =>
      simp only [pmf_norm]
      refine congrArg _ (funext fun ⟨r, s'⟩ => ?_)
      have hsh := runP1_shift step trig (cont r) s' [] [r]
      simp only [List.nil_append] at hsh
      rw [hsh, PMF.bind_map]
      refine (ih r s').trans (congrArg _ (funext fun ⟨out1, st1⟩ => ?_))
      cases hch : st1.challenge with
      | none => simp only [Function.comp_def, hch]
      | some m =>
        simp only [Function.comp_def, hch, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.singleton_append]
        refine congrArg _ (funext fun ct => ?_)
        change _ = (((splitP2Oracle step2 trig2 inject ct q
          ⟨false, r :: st1.revLog.reverse, st1.core⟩).bind fun p =>
            (OracleComp.interpret (splitP2Oracle step2 trig2 inject ct) (cont p.1)).run p.2)).map
            Prod.fst
        simp only [splitP2Oracle, PMF.pure_bind]

end GenericReplay

namespace UCPKEInternal

/-! ### Secret-key-free core hybrid state and total `Decoder` codecs -/

/-- Secret-key-free core state shared by the pre-key hybrid oracle and the 1CCA reduction
(fields declared in serialized wire order so the growing `table` sits last). -/
structure CorePKEState : Type where
  /-- Whether the single challenge public key `pk` has been installed via `.deliver0`. -/
  keyInstalled : Bool := false
  /-- Pending decryptor request awaiting `.deliver0`. -/
  pending0 : Option PKEPending0 := none
  /-- Delivered decryptor result readable via `.poll`. -/
  ready0 : Option PKEReady0 := none
  /-- Pending encryption request `(pk', m)` awaiting `.deliver1`. -/
  pending1 : Option (List Bool × List Bool) := none
  /-- Delivered encryptor output readable via `.poll`. -/
  ready1 : Option PKEOutput := none
  /-- Number of honest-key encryptions delivered so far (unary-framed before `table`). -/
  encCount : ℕ := 0
  /-- First-write-wins table recording `(c, m)` for honest-key encryptions. -/
  table : List (List Bool × List Bool) := []
  deriving DecidableEq, Repr

/-- Equivalence identifying `PKEPending0` with the binary sum `Unit ⊕ List Bool`. -/
@[expose] def pkePending0Equiv : PKEPending0 ≃ Unit ⊕ List Bool where
  toFun | .keyGen => .inl () | .decrypt c => .inr c
  invFun | .inl () => .keyGen | .inr c => .decrypt c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | _ <;> rfl

/-- Equivalence identifying `PKEReady0` with `List Bool ⊕ List Bool ⊕ Option (List Bool)`. -/
@[expose] def pkeReady0Equiv : PKEReady0 ≃ List Bool ⊕ List Bool ⊕ Option (List Bool) where
  toFun
    | .publicKey pk => .inl pk
    | .decryptTable c => .inr (.inl c)
    | .plaintext m? => .inr (.inr m?)
  invFun
    | .inl pk => .publicKey pk
    | .inr (.inl c) => .decryptTable c
    | .inr (.inr m?) => .plaintext m?
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

/-- Tagged-sum binary encoding for `PKEPending0` (`Unit ⊕ List Bool`). -/
@[expose] def encPKEPending0 : PKEPending0 ↪ List Bool :=
  pkePending0Equiv.toEmbedding.trans (encSum encUnit encBits)

/-- Tagged-sum binary encoding for `PKEReady0` (`List Bool ⊕ List Bool ⊕ Option (List Bool)`). -/
@[expose] def encPKEReady0 : PKEReady0 ↪ List Bool :=
  pkeReady0Equiv.toEmbedding.trans (encSum encBits (encSum encBits (encSilentOption encBits)))

/-- Nested pair encoding of `CorePKEState`: 1-bit `keyInstalled`, optional `pending0`/`ready0`/
`pending1`/`ready1`, unary `encCount` (`encUnary`), and delimited ciphertext-plaintext `table`. -/
dec_structure encCorePKEState decCorePKEState : CorePKEState where
  keyInstalled : Decoder.bool,
  pending0 : (Decoder.option (enc := encPKEPending0)
    ((Decoder.sum Decoder.unit Decoder.bits).mapEquiv pkePending0Equiv)),
  ready0 : (Decoder.option (enc := encPKEReady0)
    ((Decoder.sum Decoder.bits (Decoder.sum Decoder.bits (Decoder.option Decoder.bits))).mapEquiv
      pkeReady0Equiv)),
  pending1 : (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)),
  ready1 : (Decoder.option pkeInputPort.replyDecoder), encCount : Decoder.unary,
  table : (Decoder.list (Decoder.pair Decoder.bits Decoder.bits))

/-- Each stored plaintext value in `tbl` is no longer than `encFirstWriteTable tbl`. -/
theorem length_snd_le_encFirstWriteTable {tbl : List (List Bool × List Bool)}
    {entry : List Bool × List Bool} (hmem : entry ∈ tbl) :
    entry.2.length ≤ (encFirstWriteTable tbl).length :=
  (by simp only [length_encProd, encBits_apply]; omega :
      entry.2.length ≤ (encProd encBits encBits entry).length).trans
    (SizedListEncoding.length_elem_le (encL := encFirstWriteTable) tbl entry hmem)

/-- Exact bit length of `encCorePKEState s` decomposed by wire field. -/
theorem length_encCorePKEState (s : CorePKEState) :
    (encCorePKEState s).length =
      2 * (encBool s.keyInstalled).length + 1 +
      (2 * (encSilentOption encPKEPending0 s.pending0).length + 1 +
      (2 * (encSilentOption encPKEReady0 s.ready0).length + 1 +
      (2 * (encSilentOption (encProd encBits encBits) s.pending1).length + 1 +
      (2 * (encSilentOption pkeInputPort.reply s.ready1).length + 1 +
      (2 * s.encCount + 1 + (encFirstWriteTable s.table).length))))) := by
  simp only [encCorePKEState_apply, length_encProd, encUnary_apply, List.length_replicate]

/-! ### Pre-sampled key hybrid oracle and exact alignment with `hybridOracle` -/

/-- Deterministic party-input transition on the secret-key-free `CorePKEState`. -/
@[expose] def corePartyStep (validMsg : List Bool → Bool) (i : Fin 2) (x : PKEInput)
    (s : CorePKEState) : Option PKEOutput × CorePKEState :=
  if i = 0 then
    match x with
    | .keyGen => (none, if !s.keyInstalled && s.pending0.isNone then
        { s with pending0 := some .keyGen } else s)
    | .decrypt c => (none, if s.keyInstalled && s.pending0.isNone then
        { s with pending0 := some (.decrypt c) } else s)
    | .poll => match s.ready0 with
      | none => (none, s)
      | some (.publicKey pk) => (some (.publicKey pk), s)
      | some (.decryptTable c) => (some (.plaintext (s.table.lookup c)), s)
      | some (.plaintext m?) => (some (.plaintext m?), s)
    | .encrypt _ _ => (none, s)
  else
    match x with
    | .encrypt pk' m => (none, if s.pending1.isNone && validMsg m then
        { s with pending1 := some (pk', m) } else s)
    | .poll => (s.ready1, s)
    | _ => (none, s)

/-- Protocol-level step oracle on `CorePKEState` given pre-sampled challenge key pair `keys`. -/
@[expose] noncomputable def coreProtocolStep (E : WordPKEScheme) (split κ : ℕ)
    (keys : List Bool × List Bool) :
    (q : (Fin 2 × PKEInput) ⊕ PKENetQ) → StateT CorePKEState PMF
      (protocolSpec 2 PKEInput PKEOutput PKENetQ Unit q)
  | .inl (i, x), s => PMF.pure (corePartyStep (E.validMsg κ) i x s)
  | .inr .deliver0, s =>
    match s.pending0 with
    | some .keyGen =>
      PMF.pure ((), { s with
        keyInstalled := true, pending0 := none, ready0 := some (.publicKey keys.1) })
    | some (.decrypt c) =>
      let r0' := if (s.table.lookup c).isSome then PKEReady0.decryptTable c
        else PKEReady0.plaintext (if s.keyInstalled then E.decrypt κ keys.2 c else none)
      PMF.pure ((), { s with pending0 := none, ready0 := some r0' })
    | none => PMF.pure ((), s)
  | .inr .deliver1, s =>
    match s.pending1 with
    | some (pk', m) =>
      if s.keyInstalled && (keys.1 == pk') then
        let msg := if s.encCount < split then E.dummy κ m else m
        (E.encrypt κ pk' msg).eval.map fun c => ((), { s with
          pending1 := none, ready1 := some (.ciphertext c)
          table := insertTableIfAbsent s.table c m, encCount := s.encCount + 1 })
      else
        (E.encrypt κ pk' m).eval.map fun c =>
          ((), { s with pending1 := none, ready1 := some (.ciphertext c) })
    | none => PMF.pure ((), s)

/-- Corruption-routed execution step oracle on `CorePKEState` with pre-sampled `keys`. -/
@[expose] noncomputable def coreHybridOracle (E : WordPKEScheme) (split κ : ℕ) (C : Finset (Fin 2))
    (keys : List Bool × List Bool) :
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) → StateT CorePKEState PMF
      (execSpec 2 PKEInput PKEOutput
        (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit) q)
  | .inl (i, x), s =>
    if i ∈ C then PMF.pure (none, s) else coreProtocolStep E split κ keys (.inl (i, x)) s
  | .inr (.inl (i, x)), s =>
    if i ∈ C then (coreProtocolStep E split κ keys (.inl (i, x)) s).map fun p => (.inl p.1, p.2)
    else PMF.pure (.inl none, s)
  | .inr (.inr nq), s =>
    (coreProtocolStep E split κ keys (.inr nq) s).map fun p => (.inr p.1, p.2)

private def hybridToCore (h : HybridPKEState) : CorePKEState where
  keyInstalled := h.keys.isSome
  pending0 := h.pending0
  ready0 := h.ready0.map toPKEReady0
  pending1 := h.pending1
  ready1 := h.ready1
  encCount := h.encCount
  table := h.table

private noncomputable def relatePreKey (E : WordPKEScheme) (κ : ℕ) (h : HybridPKEState) :
    PMF ((List Bool × List Bool) × CorePKEState) :=
  match h.keys with
  | none => (E.keyGen κ).eval.map fun ks => (ks, hybridToCore h)
  | some ks => PMF.pure (ks, hybridToCore h)

private theorem preKey_protocol_step (E : WordPKEScheme) (split κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ PKENetQ) (s : HybridPKEState)
    (hinv : s.pending0 = some .keyGen → s.keys = none) :
    (Machine.closeEval (((hybridMachine E split κ C).handle q).run s)).bind
      (fun p => (relatePreKey E κ p.2).map (p.1, ·)) =
      (relatePreKey E κ s).bind fun ⟨ks, cs⟩ =>
        (coreProtocolStep E split κ ks q cs).map fun p => (p.1, ks, p.2) := by
  rcases s with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
  rcases q with ⟨i, x⟩ | (_ | _)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · cases x with
      | keyGen => cases keys <;> cases p0 <;>
          simp [hybridMachine, coreProtocolStep, corePartyStep, relatePreKey, hybridToCore,
            StateT.run, PMF.map]
      | decrypt _ => cases keys <;> cases p0 <;>
          simp [hybridMachine, coreProtocolStep, corePartyStep, relatePreKey, hybridToCore,
            StateT.run, PMF.map]
      | poll => cases keys <;> rcases r0 with _ | (_ | _ | _) <;>
          simp [hybridMachine, coreProtocolStep, corePartyStep, relatePreKey, hybridToCore,
            toPKEReady0, StateT.run, PMF.map]
      | encrypt _ _ => cases keys <;>
          simp [hybridMachine, coreProtocolStep, corePartyStep, relatePreKey, hybridToCore,
            StateT.run, PMF.map]
    · cases x with
      | encrypt _ m => cases keys <;> cases p1 <;> cases hv : E.validMsg κ m <;>
          simp [hybridMachine, coreProtocolStep, corePartyStep, relatePreKey, hybridToCore,
            StateT.run, hv, PMF.map]
      | poll | keyGen | decrypt _ => cases keys <;>
          simp [hybridMachine, coreProtocolStep, corePartyStep, relatePreKey, hybridToCore,
            StateT.run, PMF.map]
  · rcases p0 with _ | (_ | c)
    · cases keys <;>
        simp [hybridMachine, coreProtocolStep, relatePreKey, hybridToCore, StateT.run, PMF.map]
    · have hk : keys = none := hinv rfl; subst hk
      simp [hybridMachine, coreProtocolStep, relatePreKey, hybridToCore, toPKEReady0,
        StateT.run, PMF.map]
    · cases keys <;> cases hlu : (tbl.lookup c).isSome <;>
        simp [hybridMachine, coreProtocolStep, relatePreKey, hybridToCore, toPKEReady0,
          StateT.run, hlu, PMF.map]
  · rcases p1 with _ | ⟨pk', m⟩
    · cases keys <;>
        simp [hybridMachine, coreProtocolStep, relatePreKey, hybridToCore, StateT.run, PMF.map]
    · cases keys with
      | none =>
        simp only [hybridMachine, coreProtocolStep, relatePreKey, hybridToCore, StateT.run,
          Option.map_none, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          reduceCtorEq, beq_iff_eq, Machine.closeEval_bind, Machine.closeEval_sample,
          Machine.closeEval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        exact PMF.bind_comm _ _ _
      | some ks =>
        by_cases hmatch : ks.1 = pk' <;>
          simp [hybridMachine, coreProtocolStep, relatePreKey, hybridToCore, StateT.run, hmatch,
            PMF.map, Function.comp_def]

/-- Lifting `E.keyGen κ` out of `hybridOracle` yields the pre-sampled `coreHybridOracle`. -/
theorem eval_runWith_hybridOracle_eq_preKey (E : WordPKEScheme) (split κ : ℕ)
    (C : Finset (Fin 2)) {α : Type} (prog : FunctionOracleComp pkeExecWire.Channel α) :
    (ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle E split κ C)) prog {}).map
        Prod.fst =
      (E.keyGen κ).eval.bind fun keys =>
        (ProbOracleComp.runWith (pkeExecWire.encodeOracle (coreHybridOracle E split κ C keys))
          prog {}).map Prod.fst := by
  let oR : pkeExecWire.Channel × List Bool →
      StateT ((List Bool × List Bool) × CorePKEState) PMF (List Bool) := fun q ⟨ks, cs⟩ =>
    (pkeExecWire.encodeOracle (coreHybridOracle E split κ C ks) q cs).map fun p => (p.1, ks, p.2)
  have hpres : ∀ q s, hybridKeyGenInv s → ∀ r t,
      (r, t) ∈ (pkeExecWire.encodeOracle (hybridOracle E split κ C) q s).support →
        hybridKeyGenInv t := fun q s hs _ t ht => by
    rw [WordInterface.encodeOracle_apply] at ht
    obtain ⟨⟨a, u⟩, hu, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
    exact (hybridStep_count_and_inv E split κ C (pkeExecWire.decodeQuery q.1 q.2) s hs a u hu).1
  have hstep : ∀ q s, hybridKeyGenInv s → (pkeExecWire.encodeOracle (hybridOracle E split κ C)
      q s).bind (fun p => (relatePreKey E κ p.2).map (p.1, ·)) = (relatePreKey E κ s).bind (oR q) :=
    fun ⟨ch, w⟩ s hs => by
      let oP : (pq : (Fin 2 × PKEInput) ⊕ PKENetQ) →
          StateT ((List Bool × List Bool) × CorePKEState) PMF _ := fun pq ⟨ks, cs⟩ =>
        (coreProtocolStep E split κ ks pq cs).map fun p => (p.1, ks, p.2)
      simp only [oR, WordInterface.encodeOracle_apply]
      refine (sim_step_map (relatePreKey E κ) s (pkeExecWire.reply (pkeExecWire.decodeQuery ch w))
        _ _ (sim_step_corruptRouter C (hybridMachine E split κ C) (relatePreKey E κ) oP s
          (preKey_protocol_step E split κ C · s hs) (pkeExecWire.decodeQuery ch w))).trans
        (congrArg (PMF.bind _) (funext fun ⟨ks, cs⟩ => ?_))
      rcases pkeExecWire.decodeQuery ch w with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩ <;>
        dsimp only [routeOracle, coreHybridOracle, oP] <;> (try split_ifs) <;>
        simp only [pmf_norm]
  have hsim := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_simulation_of_invariant
    (pkeExecWire.encodeOracle (hybridOracle E split κ C)) oR (relatePreKey E κ) hybridKeyGenInv
    hpres hstep prog {} (fun h => by cases h))
  rw [show relatePreKey E κ {} = (E.keyGen κ).eval.map (·, ({} : CorePKEState)) from rfl,
    PMF.bind_map] at hsim
  refine (by simpa only [PMF.map, pmf_norm, PMF.bind_const] using hsim :
      _ = (E.keyGen κ).eval.bind fun ks =>
      (ProbOracleComp.runWith oR prog (ks, {})).map Prod.fst).trans
    (congrArg (PMF.bind _) (funext fun ks => ?_))
  have hfix := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state_of_invariant oR
    (pkeExecWire.encodeOracle (coreHybridOracle E split κ C ks)) Prod.snd (fun st => st.1 = ks)
    (fun _ ⟨_, _⟩ hk _ ⟨_, _⟩ hm => by
      obtain ⟨_, _, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm; cases hEq; exact hk)
    (fun _ ⟨_, _⟩ hk => by
      subst hk; simp only [oR, PMF.map_comp, Function.comp_def]; exact PMF.map_id _)
    prog (ks, {}) rfl)
  simpa only [PMF.map_comp, Function.comp_def] using hfix

end UCPKEInternal

end Cslib.Crypto.Protocols.UC
