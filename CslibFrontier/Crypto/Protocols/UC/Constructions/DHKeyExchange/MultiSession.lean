/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Defs
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Corrupted
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Reduction
public import
  CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Certificates
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Tight Multi-Session UC Realization of Diffie–Hellman Key Exchange from DDH

This module lifts the exact corrupted-case simulation of
`CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Corrupted`, the
tight factor-`1` concrete DDH reduction of
`CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Reduction`, and the
uniform strict-PPT certificates of
`CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Certificates` to the
top-level `Computational.EmulatesOn` realization theorem for `dhMultiReal F gen SID` against
`(fkeGroupMulti F gen SID).toProtocol` (#11047, #8377, #6043, #5293).

## Model boundary

All security statements here live in `cslib-frontier`'s static-corruption, pull-based,
profile-restricted uniform strict-PPT word UC model (`Computational.EmulatesOn`). No equivalence
with polynomial-time ITM UC ([Canetti2020]) is claimed.

* **Profile restriction (`dhMultiSource`):** identical in shape to single-session `dhSource`,
  `dhMultiSource` requires `DhMultiAdversaryAdmissible` (`SteadyAdversaryAdmissible` relative to
  `dhMultiRealNetPort`) on adversaries and `Computational.AdversaryCap` on testers; neither
  predicate mentions `dhMultiSim` or `compSim`. Against `dummyAdversary`,
  `dhMultiSource_eligible_dummy` and `dhMultiSource_tests_dummy` hold unconditionally for every
  strict-PPT environment `Z`.
* **PPT group generator (`hgen : IsPPTOn encUnary F.encDesc gen`):** the top-level realization
  theorems assume `hgen` alongside `F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)` so
  that all honest group descriptions and encoded group elements returned on `C = ∅` have
  polynomially bounded bit-lengths in `κ`, enabling a polynomial reply truncation bound `L κ` and a
  polynomial query bound `Q κ` for the `MultiDDH` random self-reducibility reduction.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal

section Profiles

/-- Real-world computational UC profile for `dhMultiReal F gen SID` with control port `control`
(#11047, #8377, #5293). Uses `dhMultiRealNetPort F descDecoder sidDecoder`, admits adversaries
satisfying `DhMultiAdversaryAdmissible`, and admits testers satisfying
`Computational.AdversaryCap`. Neither predicate mentions `dhMultiSim` or `compSim`.

**Excluded adversaries:** because `DhMultiAdversaryAdmissible` requires both
reply-bound-independent additive state growth (`steady`) and a uniform `sendCap κ req` on
unlowered `handle` across all states and untruncated oracle replies (`sends`), `dhMultiSource`
excludes stateful adversaries that store `d` or leaked peer shares across activations, as well as
stateless active corrupted-party adversaries that read `d` and send `shareWord F d b` (when
group-element encodings grow with `d`) or replay a leaked share `m`. Against `dummyAdversary`,
`dhMultiSource_eligible_dummy` and `dhMultiSource_tests_dummy` admit every strict-PPT environment
`Z` and sampler `draw` unconditionally (including active environments that observe `d` and inject
corrupted shares); removing the admissibility restriction for general adversaries is tracked in
#5293. -/
@[expose] def dhMultiSource (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR where
  network := dhMultiRealNetPort F descDecoder sidDecoder
  adversary := DhMultiAdversaryAdmissible F descDecoder sidDecoder control
  tester A C Z :=
    Computational.AdversaryCap (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder) control A C Z

/-- Ideal-world computational UC profile for `(fkeGroupMulti F gen SID).toProtocol` with control
port types `AdvQ`, `AdvR` (#11047, #8377, #5293). Uses `dhMultiIdealNetPort` and imposes no extra
profile predicates beyond strict PPT. -/
@[expose] def dhMultiTarget (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    (AdvQ AdvR : Type) :
    Computational.Profile 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) AdvQ AdvR :=
  Computational.Profile.all (dhMultiIdealNetPort F descDecoder sidDecoder)

/-- The dummy adversary is unconditionally eligible under `dhMultiSource`. -/
theorem dhMultiSource_eligible_dummy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    (dhMultiSource F descDecoder sidDecoder (dhMultiRealNetPort F descDecoder sidDecoder)).Eligible
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 (dhMultiRealNetPort F descDecoder sidDecoder),
    dhMultiAdversaryAdmissible_dummy F descDecoder sidDecoder⟩

private theorem dhMultiSource_adversaryCap_dummy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) :
    Computational.AdversaryCap (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) C Z := by
  apply Computational.ReplyCap.of_global
  simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
    Machine.isReplyBounded_id (n := 2)
      (WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
        (dhMultiRealNetPort F descDecoder sidDecoder))

/-- Every strict-PPT environment is unconditionally admitted by `dhMultiSource` when paired with
the dummy adversary. -/
theorem dhMultiSource_tests_dummy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)}
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)) :
    (dhMultiSource F descDecoder sidDecoder (dhMultiRealNetPort F descDecoder sidDecoder)).Tests
      (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) C Z :=
  ⟨hZ, dhMultiSource_adversaryCap_dummy F descDecoder sidDecoder C Z⟩

end Profiles

section EmptyHelper

private theorem eval_run_adapt_lowerWith_of_inv {ιE α : Type} {E : ιE → Type}
    (m : Machine OracleSpec.empty E) (iE : WordInterface E) (L : ℕ)
    (Inv : m.State → Prop)
    (hinit : ∀ s0 ∈ m.init.eval.support, Inv s0)
    (hstep : ∀ q s, Inv s → ∀ r s',
      (r, s') ∈ (Machine.closeEval ((m.handle q).run s)).support →
      Inv s' ∧ (iE.reply q r).length ≤ L)
    (prog : ProbOracleComp E α) :
    (m.run (iE.toOracleCodec.adapt (prog.lowerWith iE L))).eval = (m.run prog).eval := by
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun s0 hs0 => ?_
  apply congrArg (PMF.map Prod.fst)
  rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom,
    ← iE.normalizeRequests_lowerWith (program := prog) (limit := L),
    ← iE.runWith_encodeOracle_eq_adapt_normalizeRequests]
  exact ProbOracleComp.runWith_lowerWith_of_inv iE
    (fun q st => Machine.closeEval ((m.handle q).run st)) Inv
    (fun q s hs x hx => (hstep q s hs x.1 x.2 hx).symm) prog s0 (hinit s0 hs0)

/-- Every component (`share0`, `share1`, `key`) of `t` is an encoded group element of `F` at
description `d`. -/
@[expose] def DhTripleValid (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (t : DhTriple) : Prop :=
  (∃ u0 : F.Carrier d, t.share0 = F.encode d u0) ∧
  (∃ u1 : F.Carrier d, t.share1 = F.encode d u1) ∧
  (∃ uk : F.Carrier d, t.key = F.encode d uk)

/-- Every real DH triple sampled by `dhRealTriple F κ d` consists of encoded elements of `F` at
`d`. -/
theorem mem_support_dhRealTriple_valid (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (d : F.Desc) {t : DhTriple} (ht : t ∈ (dhRealTriple F κ d).eval.support) :
    DhTripleValid F d t := by
  supp_cases ht [dhRealTriple] with ⟨x0, -, x1, -, rfl⟩
  exact ⟨⟨(x0 : ZMod (F.order d)) • F.generator d, by
      simpa [shareWord, ZMod.natCast_zmod_val] using F.smul_encode d x0 (F.generator d)⟩,
    ⟨(x1 : ZMod (F.order d)) • F.generator d, by
      simpa [shareWord, ZMod.natCast_zmod_val] using F.smul_encode d x1 (F.generator d)⟩,
    ⟨((x0 : ZMod (F.order d)) * (x1 : ZMod (F.order d))) • F.generator d, rfl⟩⟩

/-- Every random triple sampled by `dhRandomTriple F κ d` consists of encoded elements of `F` at
`d`. -/
theorem mem_support_dhRandomTriple_valid (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (d : F.Desc) {t : DhTriple} (ht : t ∈ (dhRandomTriple F κ d).eval.support) :
    DhTripleValid F d t := by
  supp_cases ht [dhRandomTriple, uniformKey] with ⟨x0, -, x1, -, _, ⟨c, -, rfl⟩, rfl⟩
  exact ⟨⟨(x0 : ZMod (F.order d)) • F.generator d, by
      simpa [shareWord, ZMod.natCast_zmod_val] using F.smul_encode d x0 (F.generator d)⟩,
    ⟨(x1 : ZMod (F.order d)) • F.generator d, by
      simpa [shareWord, ZMod.natCast_zmod_val] using F.smul_encode d x1 (F.generator d)⟩,
    ⟨c • F.generator d, rfl⟩⟩

private theorem exists_replyLen_poly_of_isPPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) :
    ∃ L : ℕ → ℕ, ComputableInPolyTime L encUnary encUnary ∧
      ∀ κ d, d ∈ (gen κ).eval.support →
        ((keGroupMultiPartyPort F descDecoder sidDecoder).reply none).length ≤ L κ ∧
        ((keGroupMultiPartyPort F descDecoder sidDecoder).reply (some (Sum.inl d))).length ≤
          L κ ∧
        (∀ x : F.Carrier d,
          ((keGroupMultiPartyPort F descDecoder sidDecoder).reply
            (some (Sum.inr (F.encode d x)))).length ≤ L κ) ∧
        ((dhMultiRealNetPort F descDecoder sidDecoder).reply (Sum.inl none)).length ≤ L κ ∧
        ((dhMultiRealNetPort F descDecoder sidDecoder).reply
          (Sum.inr (Sum.inl none))).length ≤ L κ ∧
        ((dhMultiRealNetPort F descDecoder sidDecoder).reply
          (Sum.inr (Sum.inl (some d)))).length ≤ L κ ∧
        ((dhMultiRealNetPort F descDecoder sidDecoder).reply
          (Sum.inr (Sum.inr (Sum.inl none)))).length ≤ L κ ∧
        ((dhMultiRealNetPort F descDecoder sidDecoder).reply
          (Sum.inr (Sum.inr (Sum.inr none)))).length ≤ L κ ∧
        (∀ x : F.Carrier d,
          ((dhMultiRealNetPort F descDecoder sidDecoder).reply
            (Sum.inr (Sum.inr (Sum.inr (some (F.encode d x)))))).length ≤ L κ) := by
  obtain ⟨cg, dg, hglen⟩ := hgen.length_le
  obtain ⟨ce, de, helen⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  let db : ℕ → ℕ := fun κ => cg * (κ + 1) ^ dg
  let eb : ℕ → ℕ := fun κ => ce * (db κ + 1) ^ de
  let L : ℕ → ℕ := fun κ =>
    ((keGroupMultiPartyPort F descDecoder sidDecoder).reply none).length +
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply (Sum.inl none)).length +
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply (Sum.inr (Sum.inl none))).length +
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply
      (Sum.inr (Sum.inr (Sum.inl none)))).length +
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply
      (Sum.inr (Sum.inr (Sum.inr none)))).length +
    db κ + eb κ + 4
  refine ⟨L, by dsimp only [L, eb, db]; fun_prop, fun κ d hd => ?_⟩
  have hdb : (F.encDesc d).length ≤ db κ := by
    simpa [db, encUnary_apply, List.length_replicate] using hglen κ d hd
  have heb (x : F.Carrier d) : (F.encode d x).length ≤ eb κ :=
    (helen d x).trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (Nat.succ_le_succ hdb) de))
  have hl1 : ((keGroupMultiPartyPort F descDecoder sidDecoder).reply (some (Sum.inl d))).length =
      (F.encDesc d).length + 2 := by
    simp [keGroupMultiPartyPort_reply, keGroupPartyPort_reply]
  have hl2 (x : F.Carrier d) :
      ((keGroupMultiPartyPort F descDecoder sidDecoder).reply
        (some (Sum.inr (F.encode d x)))).length = (F.encode d x).length + 2 := by
    simp [keGroupMultiPartyPort_reply, keGroupPartyPort_reply]
  have hl3 : ((dhMultiRealNetPort F descDecoder sidDecoder).reply
        (Sum.inr (Sum.inl (some d)))).length = (F.encDesc d).length + 3 := by
    simp [dhMultiRealNetPort, WordPort.sum, dhMultiRawNetPort_reply]
  have hl4 (x : F.Carrier d) :
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply
        (Sum.inr (Sum.inr (Sum.inr (some (F.encode d x)))))).length =
        (F.encode d x).length + 4 := by
    simp [dhMultiRealNetPort, WordPort.sum, dhMultiRawNetPort_reply]
  refine ⟨by dsimp only [L]; omega, by rw [hl1]; dsimp only [L]; omega,
    fun x => by rw [hl2 x]; have := heb x; dsimp only [L]; omega,
    by dsimp only [L]; omega, by dsimp only [L]; omega,
    by rw [hl3]; dsimp only [L]; omega, by dsimp only [L]; omega,
    by dsimp only [L]; omega,
    fun x => by rw [hl4 x]; have := heb x; dsimp only [L]; omega⟩

private theorem parFinLazy_dhUnitResource_step (F : DecodablePrimeOrderGroupFamily)
    (triple : ℕ → F.Desc → ProbComp DhTriple)
    (htriple : ∀ κ d t, t ∈ (triple κ d).eval.support → DhTripleValid F d t)
    (κ : ℕ) (d : F.Desc) {SID : Type} [DecidableEq SID]
    (sP : SID → Option DhTriple) (hs : ∀ sid' t, sP sid' = some t → DhTripleValid F d t)
    (sid : SID) (v : DhTriple) (sP' : SID → Option DhTriple)
    (hvp : (v, sP') ∈ (Machine.closeEval
      (((SSP.parFinLazy fun _ : SID => dhUnitResource (triple κ d)).handle
        (sid, ())).run sP)).support) :
    DhTripleValid F d v ∧ ∀ sid' t, sP' sid' = some t → DhTripleValid F d t := by
  cases hcur : sP sid with
  | none =>
    have hrun : (((SSP.parFinLazy fun _ : SID => dhUnitResource (triple κ d)).handle
        (sid, ())).run sP) =
        (ProbOracleComp.sample (triple κ d) >>= fun a =>
          pure (a, Function.update sP sid (some a))) := by
      simp only [SSP.parFinLazy, dhUnitResource, StateT.run, hcur]
      rfl
    rw [hrun] at hvp
    obtain ⟨t, ht, hvp'⟩ := Machine.mem_support_closeEval_bind.mp hvp
    rw [Machine.closeEval_sample] at ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hvp')
    refine ⟨htriple κ d v ht, fun sid' t' hsid => ?_⟩
    rcases eq_or_ne sid' sid with rfl | hne
    · dsimp only [Function.update] at hsid
      rw [dite_eq_left rfl] at hsid
      obtain rfl := Option.some.inj hsid
      exact htriple κ d v ht
    · dsimp only [Function.update] at hsid
      rw [dite_eq_right hne] at hsid
      exact hs sid' t' hsid
  | some t =>
    have hrun : (((SSP.parFinLazy fun _ : SID => dhUnitResource (triple κ d)).handle
        (sid, ())).run sP) = pure (t, Function.update sP sid (some t)) := by
      simp only [SSP.parFinLazy, dhUnitResource, StateT.run, hcur]
      rfl
    rw [hrun] at hvp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hvp)
    refine ⟨hs sid v hcur, fun sid' t' hsid => ?_⟩
    rcases eq_or_ne sid' sid with rfl | hne
    · dsimp only [Function.update] at hsid
      rw [dite_eq_left rfl] at hsid
      obtain rfl := Option.some.inj hsid
      exact hs sid' _ hcur
    · dsimp only [Function.update] at hsid
      rw [dite_eq_right hne] at hsid
      exact hs sid' t' hsid

private theorem dhMultiTupleMachine_key_step (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (triple : ℕ → F.Desc → ProbComp DhTriple)
    (htriple : ∀ κ d t, t ∈ (triple κ d).eval.support → DhTripleValid F d t)
    (L : ℕ → ℕ) (κ : ℕ) (d : F.Desc)
    (hP0 : ((keGroupMultiPartyPort F descDecoder sidDecoder).reply none).length ≤ L κ)
    (hPk : ∀ x : F.Carrier d,
      ((keGroupMultiPartyPort F descDecoder sidDecoder).reply
        (some (Sum.inr (F.encode d x)))).length ≤ L κ)
    (i : Fin 2) (sid : SID)
    (s : List (SID × DhFlags) × (SID → Option DhTriple))
    (hs : ∀ sid' t, s.2 sid' = some t → DhTripleValid F d t)
    (r : execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) (DhMultiRealQ SID)
      (DhMultiRealR F) (.inl (i, ⟨sid, .key⟩)))
    (s' : List (SID × DhFlags) × (SID → Option DhTriple))
    (hmem : (r, s') ∈ (Machine.closeEval
      ((((dhMultiTupleOracle F SID d).comp
        (SSP.parFinLazy fun _ : SID => dhUnitResource (triple κ d))).handle
        (.inl (i, ⟨sid, .key⟩))).run s)).support) :
    (∀ sid' t, s'.2 sid' = some t → DhTripleValid F d t) ∧
      ((WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
        (dhMultiRealNetPort F descDecoder sidDecoder)).reply (.inl (i, ⟨sid, .key⟩)) r).length ≤
        L κ := by
  have hrun : (((dhMultiTupleOracle F SID d).comp
      (SSP.parFinLazy fun _ : SID => dhUnitResource (triple κ d))).handle
      (.inl (i, ⟨sid, .key⟩))).run s =
      (((SSP.parFinLazy fun _ : SID => dhUnitResource (triple κ d)).handle
        (sid, ())).run s.2) >>= fun x =>
          let fl₁ := ((assocGet s.1 sid).getD {}).setStarted i
          pure (if fl₁.released (1 - i) then some (.inr x.1.key) else none,
            (assocSet s.1 sid fl₁, x.2)) := by
    uc_norm [Machine.comp, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
      Equiv.prodAssoc_apply]
  rw [hrun] at hmem
  obtain ⟨⟨v, sP'⟩, hv, hres⟩ := Machine.mem_support_closeEval_bind.mp hmem
  obtain ⟨hvValid, hsP'⟩ :=
    parFinLazy_dhUnitResource_step F triple htriple κ d s.2 hs sid v sP' hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hres)
  dsimp only
  split_ifs
  · obtain ⟨uk, huk⟩ := hvValid.2.2
    refine ⟨hsP', ?_⟩
    change ((keGroupMultiPartyPort F descDecoder sidDecoder).reply (some (.inr v.key))).length ≤ L κ
    rw [huk]
    exact hPk uk
  · exact ⟨hsP', hP0⟩

private theorem dhMultiTupleMachine_leak_step (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (triple : ℕ → F.Desc → ProbComp DhTriple)
    (htriple : ∀ κ d t, t ∈ (triple κ d).eval.support → DhTripleValid F d t)
    (L : ℕ → ℕ) (κ : ℕ) (d : F.Desc)
    (hN3 : ((dhMultiRealNetPort F descDecoder sidDecoder).reply
      (Sum.inr (Sum.inr (Sum.inr none)))).length ≤ L κ)
    (hNk : ∀ x : F.Carrier d,
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply
        (Sum.inr (Sum.inr (Sum.inr (some (F.encode d x)))))).length ≤ L κ)
    (sid : SID) (slot : Fin 2)
    (s : List (SID × DhFlags) × (SID → Option DhTriple))
    (hs : ∀ sid' t, s.2 sid' = some t → DhTripleValid F d t)
    (r : execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) (DhMultiRealQ SID)
      (DhMultiRealR F) (.inr (.inr (.inr (.inr ⟨sid, .leak slot⟩)))))
    (s' : List (SID × DhFlags) × (SID → Option DhTriple))
    (hmem : (r, s') ∈ (Machine.closeEval
      ((((dhMultiTupleOracle F SID d).comp
        (SSP.parFinLazy fun _ : SID => dhUnitResource (triple κ d))).handle
        (.inr (.inr (.inr (.inr ⟨sid, .leak slot⟩))))).run s)).support) :
    (∀ sid' t, s'.2 sid' = some t → DhTripleValid F d t) ∧
      ((WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
        (dhMultiRealNetPort F descDecoder sidDecoder)).reply
        (.inr (.inr (.inr (.inr ⟨sid, .leak slot⟩)))) r).length ≤ L κ := by
  by_cases hst : ((assocGet s.1 sid).getD {}).started slot
  · have hrun : (((dhMultiTupleOracle F SID d).comp
        (SSP.parFinLazy fun _ : SID => dhUnitResource (triple κ d))).handle
        (.inr (.inr (.inr (.inr ⟨sid, .leak slot⟩))))).run s =
        (((SSP.parFinLazy fun _ : SID => dhUnitResource (triple κ d)).handle
          (sid, ())).run s.2) >>= fun x =>
            pure (.inr (.inr (.inr (some (x.1.share slot)))), (s.1, x.2)) := by
      uc_norm [Machine.comp, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run, hst, ↓reduceIte,
        Equiv.prodAssoc_apply]
    rw [hrun] at hmem
    obtain ⟨⟨v, sP'⟩, hv, hres⟩ := Machine.mem_support_closeEval_bind.mp hmem
    obtain ⟨hvValid, hsP'⟩ :=
      parFinLazy_dhUnitResource_step F triple htriple κ d s.2 hs sid v sP' hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hres)
    fin_cases slot
    · obtain ⟨u0, hu0⟩ := hvValid.1
      refine ⟨hsP', ?_⟩
      change ((dhMultiRealNetPort F descDecoder sidDecoder).reply
        (.inr (.inr (.inr (some (v.share 0)))))).length ≤ L κ
      dsimp only [DhTriple.share]
      rw [hu0]
      exact hNk u0
    · obtain ⟨u1, hu1⟩ := hvValid.2.1
      refine ⟨hsP', ?_⟩
      change ((dhMultiRealNetPort F descDecoder sidDecoder).reply
        (.inr (.inr (.inr (some (v.share 1)))))).length ≤ L κ
      dsimp only [DhTriple.share]
      rw [hu1]
      exact hNk u1
  · have hrun : (((dhMultiTupleOracle F SID d).comp
        (SSP.parFinLazy fun _ : SID => dhUnitResource (triple κ d))).handle
        (.inr (.inr (.inr (.inr ⟨sid, .leak slot⟩))))).run s =
        pure (.inr (.inr (.inr none)), s) := by
      uc_norm [Machine.comp, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run, hst,
        Bool.false_eq_true, ↓reduceIte, Equiv.prodAssoc_apply]
    rw [hrun] at hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hmem)
    exact ⟨hs, hN3⟩

private theorem dhMultiTupleMachine_release_step (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (triple : ℕ → F.Desc → ProbComp DhTriple)
    (L : ℕ → ℕ) (κ : ℕ) (d : F.Desc)
    (hN3 : ((dhMultiRealNetPort F descDecoder sidDecoder).reply
      (Sum.inr (Sum.inr (Sum.inr none)))).length ≤ L κ)
    (sid : SID) (slot : Fin 2)
    (s : List (SID × DhFlags) × (SID → Option DhTriple))
    (hs : ∀ sid' t, s.2 sid' = some t → DhTripleValid F d t)
    (r : execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) (DhMultiRealQ SID)
      (DhMultiRealR F) (.inr (.inr (.inr (.inr ⟨sid, .release slot⟩)))))
    (s' : List (SID × DhFlags) × (SID → Option DhTriple))
    (hmem : (r, s') ∈ (Machine.closeEval
      ((((dhMultiTupleOracle F SID d).comp
        (SSP.parFinLazy fun _ : SID => dhUnitResource (triple κ d))).handle
        (.inr (.inr (.inr (.inr ⟨sid, .release slot⟩))))).run s)).support) :
    (∀ sid' t, s'.2 sid' = some t → DhTripleValid F d t) ∧
      ((WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
        (dhMultiRealNetPort F descDecoder sidDecoder)).reply
        (.inr (.inr (.inr (.inr ⟨sid, .release slot⟩)))) r).length ≤ L κ := by
  have hrun : (((dhMultiTupleOracle F SID d).comp (SSP.parFinLazy fun _ : SID =>
      dhUnitResource (triple κ d))).handle
      (.inr (.inr (.inr (.inr ⟨sid, .release slot⟩))))).run s =
      pure (.inr (.inr (.inr none)),
        (if ((assocGet s.1 sid).getD {}).started slot then
          assocSet s.1 sid (((assocGet s.1 sid).getD {}).setReleased slot) else s.1,
          s.2)) := by
    uc_norm [Machine.comp, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
      Equiv.prodAssoc_apply]
  rw [hrun] at hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hmem)
  exact ⟨hs, hN3⟩

/-- State validity and wire reply-length invariant for the lazy multi-session tuple machine
`(dhMultiTupleOracle F SID d).comp (SSP.parFinLazy fun _ => dhUnitResource (triple κ d))` across
every party and network query whenever `triple` samples `DhTripleValid F d` tuples. -/
theorem dhMultiTupleMachine_inv_and_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (triple : ℕ → F.Desc → ProbComp DhTriple)
    (htriple : ∀ κ d t, t ∈ (triple κ d).eval.support → DhTripleValid F d t)
    (L : ℕ → ℕ) (κ : ℕ) (d : F.Desc)
    (hbound :
      ((keGroupMultiPartyPort F descDecoder sidDecoder).reply none).length ≤ L κ ∧
      ((keGroupMultiPartyPort F descDecoder sidDecoder).reply (some (Sum.inl d))).length ≤ L κ ∧
      (∀ x : F.Carrier d,
        ((keGroupMultiPartyPort F descDecoder sidDecoder).reply
          (some (Sum.inr (F.encode d x)))).length ≤ L κ) ∧
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply (Sum.inl none)).length ≤ L κ ∧
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply (Sum.inr (Sum.inl none))).length ≤
        L κ ∧
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply (Sum.inr (Sum.inl (some d)))).length ≤
        L κ ∧
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply
        (Sum.inr (Sum.inr (Sum.inl none)))).length ≤ L κ ∧
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply
        (Sum.inr (Sum.inr (Sum.inr none)))).length ≤ L κ ∧
      (∀ x : F.Carrier d,
        ((dhMultiRealNetPort F descDecoder sidDecoder).reply
          (Sum.inr (Sum.inr (Sum.inr (some (F.encode d x)))))).length ≤ L κ)) :
    let m : Machine OracleSpec.empty (execSpec 2 (SubSessionInput SID KeGroupInput)
        (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) :=
      (dhMultiTupleOracle F SID d).comp
        (SSP.parFinLazy fun _ : SID => dhUnitResource (triple κ d))
    let iE := WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
    (∀ s0 ∈ m.init.eval.support, ∀ sid t, s0.2 sid = some t → DhTripleValid F d t) ∧
    (∀ q s, (∀ sid t, s.2 sid = some t → DhTripleValid F d t) → ∀ r s',
      (r, s') ∈ (Machine.closeEval ((m.handle q).run s)).support →
      (∀ sid t, s'.2 sid = some t → DhTripleValid F d t) ∧ (iE.reply q r).length ≤ L κ) := by
  dsimp only
  refine ⟨fun s0 hs0 sid t hst => ?_, fun q s hs r s' hmem => ?_⟩
  · supp_cases hs0 [Machine.comp, dhMultiTupleOracle, dhMultiMappedOracle, SSP.parFinLazy]
    simp at hst
  · obtain ⟨hP0, hPd, hPk, hN0, _, hNd, hN2, hN3, hNk⟩ := hbound
    rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
    · cases inp with
      | params =>
        have hrun : (((dhMultiTupleOracle F SID d).comp (SSP.parFinLazy fun _ : SID =>
            dhUnitResource (triple κ d))).handle (.inl (i, ⟨sid, .params⟩))).run s =
            pure (some (.inl d), s) := by
          uc_norm [Machine.comp, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
            Equiv.prodAssoc_apply]
        rw [hrun] at hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hmem)
        exact ⟨hs, hPd⟩
      | key =>
        exact dhMultiTupleMachine_key_step F descDecoder sidDecoder triple htriple L κ d
          hP0 hPk i sid s hs r s' hmem
    · have hrun : (((dhMultiTupleOracle F SID d).comp (SSP.parFinLazy fun _ : SID =>
          dhUnitResource (triple κ d))).handle (.inr (.inl (i, req)))).run s =
          pure (.inl none, s) := by
        uc_norm [Machine.comp, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
          Equiv.prodAssoc_apply]
      rw [hrun] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hmem)
      exact ⟨hs, hN0⟩
    · have hrun : (((dhMultiTupleOracle F SID d).comp (SSP.parFinLazy fun _ : SID =>
          dhUnitResource (triple κ d))).handle (.inr (.inr (.inl ())))).run s =
          pure (.inr (.inl (some d)), s) := by
        uc_norm [Machine.comp, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
          Equiv.prodAssoc_apply]
      rw [hrun] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hmem)
      exact ⟨hs, hNd⟩
    · rcases a with ⟨j, req⟩ | ⟨sid, bk⟩
      · have hrun : (((dhMultiTupleOracle F SID d).comp (SSP.parFinLazy fun _ : SID =>
            dhUnitResource (triple κ d))).handle (.inr (.inr (.inr (.inl (j, req)))))).run s =
            pure (.inr (.inr (.inl none)), s) := by
          uc_norm [Machine.comp, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
            Equiv.prodAssoc_apply]
        rw [hrun] at hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hmem)
        exact ⟨hs, hN2⟩
      · cases bk with
        | leak slot =>
          exact dhMultiTupleMachine_leak_step F descDecoder sidDecoder triple htriple L κ d
            hN3 hNk sid slot s hs r s' hmem
        | release slot =>
          exact dhMultiTupleMachine_release_step F descDecoder sidDecoder triple L κ d
            hN3 sid slot s hs r s' hmem

private theorem isOraclePPTOn_loweredAbsorbed
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)}
    {realNet : WordPort (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)}
    {control : WordPort AdvQ AdvR}
    {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {Z : Environment n In Out AdvQ AdvR} {draw : Computational.Sampler}
    (hA : A.IsPPT realNet control) (hZ : Z.IsPPT party control)
    (hcapA : Computational.AdversaryCap party realNet control A ∅ Z)
    (hdraw : IsPPTOn encUnary encBits draw)
    {L : ℕ → ℕ} (hL : ComputableInPolyTime L encUnary encUnary) :
    let execI := WordInterface.exec party realNet
    IsOraclePPTOn encUnary encBool fun κ =>
      ProbOracleComp.lowerWith execI (L κ)
        (ProbOracleComp.sample (draw κ) >>= fun aux => absorbAdversary ∅ A Z κ aux) := by
  let execI := WordInterface.exec party realNet
  obtain ⟨capA, hcapPoly, hcapReach⟩ := hcapA
  have hAZ : (absorbAdversary ∅ A Z).IsPPT party realNet :=
    hZ.link_of_reachable (hA.liftAdversary (party := party)) ∅ capA hcapPoly hcapReach
  have : Finite execI.Channel := execI.finite
  have _ := hAZ.preprocess (input := encProd encUnary encBits)
    (prepare := fun p : ℕ × List Bool => EnvParam.mk p.1 (L p.1) p.2) (by realize_ppt)
  refine (by realize_ppt : IsOraclePPTOn encUnary encBool fun κ =>
    ProbOracleComp.sample (draw κ) >>= fun aux =>
      ProbOracleComp.lowerWith execI (L κ) (absorbAdversary ∅ A Z κ aux)).of_eq fun κ => ?_
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample]
  rfl

private def adaptLowerHandler {n : ℕ} {In Out NetQ NetR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (realNet : WordPort NetQ NetR)
    (e : EnvParam) (cw : (WordInterface.exec party realNet).Channel × List Bool) :
    FunctionOracleComp (WordInterface.exec party realNet).Channel (List Bool) :=
  let execI := WordInterface.exec party realNet
  if execI.requestNormalize cw.1 cw.2 = cw.2 then
    (fun raw => execI.replyNormalize cw.1 raw) <$>
      (List.take e.replyBound <$>
        ProbOracleComp.query (cw.1, execI.requestNormalize cw.1 cw.2))
  else pure []

private theorem isOraclePPTOn_adaptLowerHandler {n : ℕ} {In Out NetQ NetR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (realNet : WordPort NetQ NetR) :
    let execI := WordInterface.exec party realNet
    let _ : Finite execI.Channel := execI.finite
    IsOraclePPTOn (encProd encEnvParam (encProd (encFinite execI.Channel) encBits)) encBits
      (fun pair => adaptLowerHandler party realNet pair.1 pair.2) := by
  let execI := WordInterface.exec party realNet
  have : Finite execI.Channel := execI.finite
  have _ := execI.computable_requestNormalize
  have _ := execI.computable_replyNormalize
  realize_ppt [adaptLowerHandler]

private theorem adaptLowerHandler_length_le {n : ℕ} {In Out NetQ NetR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (realNet : WordPort NetQ NetR) :
    ∃ res : EnvParam → List Bool → ℕ,
      ComputableInPolyTime (fun pair : EnvParam × List Bool => res pair.1 pair.2)
        (encProd encEnvParam encBits) encUnary ∧
      ∀ e request reply, reply ∈ OracleComp.support (adaptLowerHandler party realNet e request) →
        reply.length ≤ res e request.2 := by
  let execI := WordInterface.exec party realNet
  have : Finite execI.Channel := execI.finite
  obtain ⟨c, d, hlen⟩ := execI.computable_replyNormalize.polyBounded_length.exists_le
  let cC : ℕ := Nat.card execI.Channel
  let res : EnvParam → List Bool → ℕ := fun e _ => c * (2 * cC + 2 * e.replyBound + 5) ^ d
  refine ⟨res, by dsimp only [res]; fun_prop, fun e ⟨ch, w⟩ reply hr => ?_⟩
  dsimp only [adaptLowerHandler] at hr
  split_ifs at hr with hnorm
  · supp_cases hr with ⟨_, ⟨raw0, -, rfl⟩, rfl⟩
    have hl : (execI.replyNormalize ch (List.take e.replyBound raw0)).length ≤
        c * ((encProd (encFinite execI.Channel) encBits
          (ch, List.take e.replyBound raw0)).length + 1) ^ d :=
      hlen (ch, List.take e.replyBound raw0)
    refine hl.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d))
    have hch : (encFinite execI.Channel ch).length ≤ cC := (length_encFinite_lt ch).le
    have htake : (List.take e.replyBound raw0).length ≤ e.replyBound := by simp [List.length_take]
    rw [length_encProd]
    simp only [encBits_apply]
    omega
  · have : reply = [] := by simpa using hr
    subst this
    exact Nat.zero_le _

private theorem adaptLowerHandler_eq_simulate {n : ℕ} {In Out NetQ NetR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (realNet : WordPort NetQ NetR)
    (e : EnvParam) (cw : (WordInterface.exec party realNet).Channel × List Bool) :
    adaptLowerHandler party realNet e cw =
      ProbOracleComp.simulate ((WordInterface.exec party realNet).lowerQuery e.replyBound)
        ((WordInterface.exec party realNet).toOracleCodec.functionOracle ProbOracleComp.query
          cw) := by
  let execI := WordInterface.exec party realNet
  dsimp only [adaptLowerHandler, WordInterface.toOracleCodec, OracleCodec.functionOracle]
  have hch := (execI.request_decodeQuery cw.1 cw.2).1
  have hreq := (execI.request_decodeQuery cw.1 cw.2).2
  by_cases hnorm : execI.requestNormalize cw.1 cw.2 = cw.2
  · have hpair : (execI.channel (execI.decodeQuery cw.1 cw.2),
        execI.request (execI.decodeQuery cw.1 cw.2)) = cw :=
      Prod.ext hch (hreq.trans hnorm)
    rw [ite_eq_left hnorm, ite_eq_left hpair]
    dsimp only
    rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      Functor.map_map, hch, hreq, hnorm]
    refine congrArg (· <$> ProbOracleComp.query cw) (funext fun raw => ?_)
    rw [execI.reply_decodeReply, hch]
  · have hpair : (execI.channel (execI.decodeQuery cw.1 cw.2),
        execI.request (execI.decodeQuery cw.1 cw.2)) ≠ cw := fun h =>
      hnorm (hreq.symm.trans (congrArg Prod.snd h))
    rw [ite_eq_right hnorm, ite_eq_right hpair]
    exact (ProbOracleComp.simulate_pure _ _).symm

private theorem isPPT_adapt_loweredAbsorbed
    {n : ℕ} {In Out NetQ NetR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {realNet : WordPort NetQ NetR}
    {wprog : ℕ → FunctionOracleComp (WordInterface.exec party realNet).Channel Bool}
    (hwprog : IsOraclePPTOn encUnary encBool wprog) :
    Environment.IsPPT
      (fun κ _ => (WordInterface.exec party realNet).toOracleCodec.adapt (wprog κ))
      party realNet := by
  have : Finite (WordInterface.exec party realNet).Channel :=
    (WordInterface.exec party realNet).finite
  obtain ⟨res, hres, hbound⟩ := adaptLowerHandler_length_le party realNet
  refine IsOraclePPTOn.of_eq (hwprog.interpret_preprocess_open'
    (prepare := fun e : EnvParam => e.secParam) (by fun_prop)
    (isOraclePPTOn_adaptLowerHandler party realNet) hres hbound) fun e => ?_
  dsimp only [ProbOracleComp.lowerWith, WordInterface.toOracleCodec, OracleCodec.adapt]
  rw [ProbOracleComp.simulate_simulate]
  dsimp only [ProbOracleComp.simulate]
  rw [OracleComp.substitute_eq_interpret]
  refine congrArg (fun fn => OracleComp.interpret
    (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n)) fn)
    (wprog e.secParam)) (funext fun cw => ?_)
  exact adaptLowerHandler_eq_simulate party realNet e cw

private theorem exists_queryBound_adapt_loweredAbsorbed
    {n : ℕ} {In Out NetQ NetR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {realNet : WordPort NetQ NetR}
    {wprog : ℕ → FunctionOracleComp (WordInterface.exec party realNet).Channel Bool}
    (hwprog : IsOraclePPTOn encUnary encBool wprog) :
    let execI := WordInterface.exec party realNet
    ∃ Q : ℕ → ℕ, ComputableInPolyTime Q encUnary encUnary ∧
      PolynomiallyBounded Q ∧
      ∀ κ, ProbOracleComp.IsQueryBounded (execI.toOracleCodec.adapt (wprog κ)) (Q κ) := by
  let execI := WordInterface.exec party realNet
  obtain ⟨Q, hQComp, hQPoly, hqb⟩ :=
    hwprog.exists_computable_queryBound id (maxLen := id) PolynomiallyBounded.id
  refine ⟨Q, hQComp, hQPoly, fun κ => ?_⟩
  exact (hqb κ (by simp [encUnary_apply])).1.simulate fun ⟨ch, w⟩ => by
      dsimp only [WordInterface.toOracleCodec, OracleCodec.functionOracle]
      split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.query (execI.decodeQuery ch w))
      · exact OracleComp.IsCostBounded.pure _ 1

end EmptyHelper

section Emulation

private theorem sampled_dhMulti_eq_parFinLazy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (L : ℕ → ℕ)
    (hLbound : ∀ κ d, d ∈ (gen κ).eval.support →
      ((keGroupMultiPartyPort F descDecoder sidDecoder).reply none).length ≤ L κ ∧
      ((keGroupMultiPartyPort F descDecoder sidDecoder).reply (some (Sum.inl d))).length ≤ L κ ∧
      (∀ x : F.Carrier d,
        ((keGroupMultiPartyPort F descDecoder sidDecoder).reply
          (some (Sum.inr (F.encode d x)))).length ≤ L κ) ∧
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply (Sum.inl none)).length ≤ L κ ∧
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply (Sum.inr (Sum.inl none))).length ≤
        L κ ∧
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply (Sum.inr (Sum.inl (some d)))).length ≤
        L κ ∧
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply
        (Sum.inr (Sum.inr (Sum.inl none)))).length ≤ L κ ∧
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply
        (Sum.inr (Sum.inr (Sum.inr none)))).length ≤ L κ ∧
      (∀ x : F.Carrier d,
        ((dhMultiRealNetPort F descDecoder sidDecoder).reply
          (Sum.inr (Sum.inr (Sum.inr (some (F.encode d x)))))).length ≤ L κ))
    (triple : ℕ → F.Desc → ProbComp DhTriple)
    (htriple : ∀ κ d t, t ∈ (triple κ d).eval.support → DhTripleValid F d t)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (draw : Computational.Sampler)
    (execDist : ℕ → List Bool → ProbComp Bool)
    (heval : ∀ κ aux,
      (execDist κ aux).eval =
        (gen κ).eval.bind fun d =>
          ((SSP.parFinLazy fun _ : SID => dhUnitResource (triple κ d)).run
            ((dhMultiTupleOracle F SID d).link (absorbAdversary ∅ A Z κ aux))).eval)
    (κ : ℕ) :
    let execI := WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
    let rawProg : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
        (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) Bool :=
      ProbOracleComp.sample (draw κ) >>= fun aux => absorbAdversary ∅ A Z κ aux
    let prog := execI.toOracleCodec.adapt (rawProg.lowerWith execI (L κ))
    Computational.sampled execDist draw κ =
      (gen κ).eval.bind fun d =>
        ((SSP.parFinLazy fun _ : SID => dhUnitResource (triple κ d)).run
          ((dhMultiTupleOracle F SID d).link prog)).eval := by
  let execI := WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
    (dhMultiRealNetPort F descDecoder sidDecoder)
  let rawProg : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) Bool :=
    ProbOracleComp.sample (draw κ) >>= fun aux => absorbAdversary ∅ A Z κ aux
  unfold Computational.sampled
  simp only [heval]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
  simp only [← Machine.run_comp]
  rw [← Machine.eval_run_sample_bind]
  obtain ⟨hi, hs⟩ := dhMultiTupleMachine_inv_and_reply F descDecoder sidDecoder
    triple htriple L κ d (hLbound κ d hd)
  exact (eval_run_adapt_lowerWith_of_inv _ execI (L κ) _ hi hs rawProg).symm

/-- Designated computational UC witness showing `compSim (dhMultiSim F SID) A` simulates any
`dhMultiSource`-eligible adversary `A` over any control port `control` under
`F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)` and a uniform strict-PPT group generator
`hgen : IsPPTOn encUnary F.encDesc gen` (static-corruption, pull-based, profile-restricted uniform
strict-PPT word model, #11047 / #8377 / #6043 / #5293; not ITM UC [Canetti2020]).

* **Corrupted sets (`C.Nonempty`):** exact zero-advantage simulation via
  `eval_exec_dhMulti_eq_of_nonempty`.
* **All-honest case (`C = ∅`):** reduces to a single `F.DDH` call via the factor-`1` reduction
  `advantage_dhMulti_prog_le_of_queryBounded` + `isPPT_dhMultiMultiDDHDistinguisher_prog` +
  `PrimeOrderGroupFamily.isPPT_multiDDHToDDHDistinguisher`, using the polynomial reply truncation
  bound `L κ` from `hgen` and `F.toPrimeOrderGroupFamily.exists_length_encode_le`.

`hA` requires `DhMultiAdversaryAdmissible`, which excludes stateful adversaries storing `d` or
leaked peer shares across activations (`steady`) and even stateless active corrupted-party
adversaries that read `d` and send `shareWord F d b` (when group-element encodings grow with `d`)
or replay a leaked share `m` (`sends`). For `dummyAdversary`, `dhMultiDummyWitness_of_ddh` +
`dhMultiSource_tests_dummy` cover every strict-PPT environment `Z` and strict-PPT sampler `draw`
unconditionally (including active environments that observe `d` and inject corrupted shares);
general adversaries are tracked in #5293. -/
theorem dhMultiWitness_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval))
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (hA : (dhMultiSource F descDecoder sidDecoder control).Eligible control A) :
    Computational.Witness (keGroupMultiPartyPort F descDecoder sidDecoder) control
      (dhMultiSource F descDecoder sidDecoder control)
      (dhMultiTarget F descDecoder sidDecoder AdvQ AdvR)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      A (compSim (dhMultiSim F SID) A) := by
  refine ⟨⟨isPPT_compSim_dhMultiSim F descDecoder sidDecoder hA.2, trivial⟩,
    fun _ _ hZ => ⟨hZ.1, trivial⟩, fun C Z hZ => ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | hC
  · intro draw hdraw
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let realNet := dhMultiRealNetPort F descDecoder sidDecoder
    let execI := WordInterface.exec party realNet
    obtain ⟨L, hL, hLbound⟩ := exists_replyLen_poly_of_isPPTOn F descDecoder sidDecoder gen hgen
    let rawProg : ℕ → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
        (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) Bool :=
      fun κ => ProbOracleComp.sample (draw κ) >>= fun aux => absorbAdversary ∅ A Z κ aux
    let wprog : ℕ → FunctionOracleComp execI.Channel Bool := fun κ => (rawProg κ).lowerWith execI
        (L κ)
    have hwprog := isOraclePPTOn_loweredAbsorbed hA.1 hZ.1 hZ.2 hdraw hL
    have hprogPPT := isPPT_adapt_loweredAbsorbed (party := party) (realNet := realNet) hwprog
    obtain ⟨Q, hQpoly, hQpb, hQ⟩ :=
      exists_queryBound_adapt_loweredAbsorbed (party := party) (realNet := realNet) hwprog
    let prog : ℕ → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
        (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) Bool :=
      fun κ => execI.toOracleCodec.adapt (wprog κ)
    have hD : (F.toPrimeOrderGroupFamily.multiDDHToDDHDistinguisher (fun κ => Q κ + 1) (fun _ => 1)
        (dhMultiMultiDDHDistinguisherProg F SID Q prog)).IsPPT :=
      F.toPrimeOrderGroupFamily.isPPT_multiDDHToDDHDistinguisher (hQpoly.unary_add' (.const 1))
        (.const 1)
        (isPPT_dhMultiMultiDDHDistinguisher_prog F descDecoder sidDecoder Q hQpoly
          (fun κ _ => prog κ) hprogPPT [])
    have hadv (κ : ℕ) :
        Game.advantage (Computational.sampled (exec (dhMultiReal F gen SID) A ∅ Z) draw κ)
            (Computational.sampled
              (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) ∅ Z)
              draw κ) ≤
          Game.advantage
            (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
              (F.toPrimeOrderGroupFamily.multiDDHToDDHDistinguisher (fun n => Q n + 1)
                (fun _ => 1) (dhMultiMultiDDHDistinguisherProg F SID Q prog)) κ)
            (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
              (F.toPrimeOrderGroupFamily.multiDDHToDDHDistinguisher (fun n => Q n + 1)
                (fun _ => 1) (dhMultiMultiDDHDistinguisherProg F SID Q prog)) κ) +
            (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
            (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ := by
      rw [sampled_dhMulti_eq_parFinLazy F descDecoder sidDecoder gen L hLbound (dhRealTriple F)
          (mem_support_dhRealTriple_valid F) A Z draw (exec (dhMultiReal F gen SID) A ∅ Z)
          (fun κ aux => eval_exec_dhMultiReal_empty F gen A Z κ aux) κ,
        sampled_dhMulti_eq_parFinLazy F descDecoder sidDecoder gen L hLbound (dhRandomTriple F)
          (mem_support_dhRandomTriple_valid F) A Z draw
          (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) ∅ Z)
          (fun κ aux => eval_exec_dhMultiIdeal_empty F gen A Z κ aux) κ]
      exact advantage_dhMulti_prog_le_of_queryBounded F gen Q prog κ (hQ κ)
    have _ := hddh _ hD
    have _ := hddh.negligible_expected_inv_order
    negligible using hadv
  · exact Computational.Close.of_eval_eq fun κ aux =>
      eval_exec_dhMulti_eq_of_nonempty F gen C hC A Z κ aux

/-- Named dummy-adversary computational UC witness pairing
`dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)` directly with `dhMultiSim F SID` (without
an outer forwarding wrapper) under DDH and `hgen` (#11047 / #8377 / #6043 / #5293). Combined with
`dhMultiSource_tests_dummy`, this covers every strict-PPT environment `Z` and strict-PPT sampler
`draw` unconditionally. -/
theorem dhMultiDummyWitness_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.Witness (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dhMultiSource F descDecoder sidDecoder (dhMultiRealNetPort F descDecoder sidDecoder))
      (dhMultiTarget F descDecoder sidDecoder (DhMultiRealQ SID) (DhMultiRealR F))
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) (dhMultiSim F SID) := by
  have hw := dhMultiWitness_of_ddh F descDecoder sidDecoder gen hgen
    (dhMultiRealNetPort F descDecoder sidDecoder) hddh
    (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F))
    (dhMultiSource_eligible_dummy F descDecoder sidDecoder)
  refine ⟨⟨isPPT_dhMultiSim F descDecoder sidDecoder, trivial⟩,
    fun _ _ hZ => ⟨hZ.1, trivial⟩, fun C Z hZ draw hdraw => ?_⟩
  refine (hw.close C Z hZ draw hdraw).congr fun κ => ?_
  have heq :
      Computational.sampled
          (exec (fkeGroupMulti F gen SID).toProtocol
            (compSim (dhMultiSim F SID) (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)))
            C Z)
          draw κ =
        Computational.sampled
          (exec (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) C Z) draw κ := by
    unfold Computational.sampled
    congr 1; funext aux
    rw [exec_compSim, absorbAdversary_dummy]
  rw [heq]

/-- **Tight multi-session computational UC emulation over admissible adversaries for arbitrary
control port `control`.** Under `F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)` and a
uniform strict-PPT group generator `hgen : IsPPTOn encUnary F.encDesc gen`,
`dhMultiReal F gen SID` realizes `(fkeGroupMulti F gen SID).toProtocol` on
`dhMultiSource F descDecoder sidDecoder control → dhMultiTarget F descDecoder sidDecoder AdvQ AdvR`
in the static-corruption, pull-based, profile-restricted uniform strict-PPT word model (#11047,
#8377, #6043, #5293; no equivalence with ITM UC [Canetti2020] is claimed).

Corrupted sets (`C.Nonempty`) hold with exact zero distinguishing advantage via
`eval_exec_dhMulti_eq_of_nonempty`, while the all-honest case (`C = ∅`) reduces tightly (factor
`1` on the DDH advantage, independent of the number of sessions `m`) via `MultiDDH` random
self-reducibility.

**Excluded adversaries:** `dhMultiSource` restricts adversaries via `DhMultiAdversaryAdmissible`,
whose `steady` clause excludes stateful adversaries storing `d` or leaked peer shares across
activations and whose `sends` clause (quantified over all states `s` and all untruncated oracle
replies of the unlowered handler) excludes even stateless active corrupted-party adversaries that
read `d` and send `shareWord F d b` (when group-element encodings grow with `d`) or replay a leaked
share `m`. For `dummyAdversary`, `dhMultiDummyWitness_of_ddh` + `dhMultiSource_tests_dummy` already
cover every strict-PPT environment `Z` and strict-PPT sampler `draw` unconditionally (including
active environments that observe `d` and inject corrupted shares). Removing the admissibility
restriction for general adversaries is tracked in #5293. -/
theorem dhMulti_emulatesOn_admissible_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.EmulatesOn (keGroupMultiPartyPort F descDecoder sidDecoder) control
      (dhMultiSource F descDecoder sidDecoder control)
      (dhMultiTarget F descDecoder sidDecoder AdvQ AdvR)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol :=
  fun A hA => ⟨compSim (dhMultiSim F SID) A,
    dhMultiWitness_of_ddh F descDecoder sidDecoder gen hgen control hddh A hA⟩

end Emulation

end Cslib.Crypto.Protocols.UC
