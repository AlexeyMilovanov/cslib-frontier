/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BCS.ROM.StateRestoration.Basic
public import CslibFrontier.Crypto.Protocols.BCS.ROM.StateRestoration.Coupling
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.SuppCases

/-!
# Adaptive BCS random-oracle soundness and knowledge soundness from state restoration

Proves adaptive two-channel BCS random-oracle soundness (`bcsROMSoundness_of_stateRestoration`,
`bcsROMSoundness_of_stateRestoration_of_prover_verifier`) and straight-line knowledge soundness
(`bcsROMKnowledgeSoundness_of_stateRestoration`,
`bcsROMKnowledgeSoundness_of_stateRestoration_of_prover_verifier`) from any state-restoration
sound or straight-line knowledge-sound `PublicCoinIOP` ([BenSassonChiesaSpooner2016];
[ChiesaYogev2024], Version 1.2 (2026-03-25), Chapter 25 Theorem 25.2.1 and Lemma 25.2.2, printed
pp. 278–280 / PDF pp. 294–296; Chapter 26 Theorem 26.1.1 and Lemma 26.1.2, printed pp. 288–290 /
PDF pp. 304–306).

## Implementation notes

* **Joint three-stage execution (`bcsJointExec`):** Packages the prover run, Fiat–Shamir challenge
  derivation (`bcsChallengesProg`), and Merkle opening verification (`bcsVerifyOpeningsProg`) into
  a single `PMF (BCSJointOutcome ...)` so both `bcsSoundnessGame` and `bcsKnowledgeSoundnessGame`
  rewrite into outer measures over one unified outcome record.
* **Good/bad event split (`bcsJointExec_pred_le`):** Splits any joint winning event into
  `¬ FlagBad z.finalState` (where `bcsSRMemHandler` and `bcsSRCoupledHandler` assign equal
  probability by `identicalUntilBad_bcsSRHandlers`, the extracted transcript is unlocked and
  accepted by `iopVerify`, and coin fixing via `ProbOracleComp.coinLaw_bind_runWith_fixCoins` and
  `Probability.PMF.toOuterMeasure_bind_le` applies the state-restoration hypothesis to
  `bcsToSRProver`) plus `FlagBad z.finalState` (bounded directly by
  `toOuterMeasure_run_bcsSRMemHandler_bad_le`).

## Main definitions

* `Cslib.Crypto.Protocols.BCS.BCSJointOutcome`,
  `Cslib.Crypto.Protocols.BCS.BCSJointOutcome.extractedTranscript`,
  `Cslib.Crypto.Protocols.BCS.bcsJointExec`: unified three-stage BCS prover-and-verifier execution
  record, extracted state-restoration transcript, and joint execution PMF.

## Main results

* `Cslib.Crypto.Protocols.BCS.bcsJointExec_map_execROM`,
  `Cslib.Crypto.Protocols.BCS.map_bcsJointExec_coupled`,
  `Cslib.Crypto.Protocols.BCS.bcsJointExec_pred_le_bcsToSRProver`,
  `Cslib.Crypto.Protocols.BCS.bcsJointExec_pred_le`: joint-execution projections onto `bcsExecROM`
  and `bcsToSRProver`, direct concrete reduction bound via `bcsToSRProver`, and generic
  state-restoration winning-predicate bound.
* `Cslib.Crypto.Protocols.BCS.bcsROMSoundness_of_stateRestoration`,
  `Cslib.Crypto.Protocols.BCS.bcsROMSoundness_of_stateRestoration_of_prover_verifier`: adaptive
  BCS ROM soundness from state-restoration soundness ([BenSassonChiesaSpooner2016];
  [ChiesaYogev2024], Theorem 25.2.1, Lemma 25.2.2, and Construction 25.2.3, printed pp. 278–280 /
  PDF pp. 294–296).
* `Cslib.Crypto.Protocols.BCS.bcsROMKnowledgeSoundness_of_stateRestoration`,
  `Cslib.Crypto.Protocols.BCS.bcsROMKnowledgeSoundness_of_stateRestoration_of_prover_verifier`:
  adaptive straight-line BCS ROM knowledge soundness from state-restoration knowledge soundness
  ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024], Theorem 26.1.1, Lemma 26.1.2, and Construction
  26.1.3, printed pp. 288–290 / PDF pp. 304–306).

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Version 1.2 (2026-03-25), Chapter 25 (Remark 25.1.3, Theorem 25.2.1, Lemma 25.2.2, and
  Construction 25.2.3, printed pp. 276, 278–280 / PDF pp. 292, 294–296) and Chapter 26 (Theorem
  26.1.1, Lemma 26.1.2, and Construction 26.1.3, printed pp. 288–290 / PDF pp. 304–306).
-/

public section

namespace Cslib.Crypto.Protocols.BCS

open Cslib.Crypto Turing.MultiTapeTM Cslib.Probability Cslib.OracleComp
open scoped ENNReal

section JointExecution

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

private theorem eq_of_validFSChain_ofFn {tr_FS : List (BCSFSQuery Stmt Chal × Chal)}
    (hnodup : (tr_FS.map Prod.fst).Nodup) {x : Stmt} {roots : Fin r → List Bool}
    {c₁ c₂ : Fin r → Chal}
    (h₁ : ValidFSChain tr_FS x (List.ofFn roots) (List.ofFn c₁))
    (h₂ : ValidFSChain tr_FS x (List.ofFn roots) (List.ofFn c₂)) :
    c₁ = c₂ := by
  suffices ∀ (i : ℕ) (hi : i < r), c₁ ⟨i, hi⟩ = c₂ ⟨i, hi⟩ from funext fun j => this j j.isLt
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have htake : (List.ofFn c₁).take i = (List.ofFn c₂).take i :=
      List.ext_getElem (by simp) fun k hk _ => by
        simp only [List.length_take, List.length_ofFn, min_eq_left hi.le] at hk
        simpa using ih k hk (lt_trans hk hi)
    have hm₂ := htake ▸ h₂.2 i (by simpa using hi)
    simpa using congrArg Prod.snd
      (List.inj_on_of_nodup_map hnodup (h₁.2 i (by simpa using hi)) hm₂ rfl)

/-- Complete trace of the three-stage BCS prover-and-verifier execution under a flag-instrumented
coupled handler. -/
structure BCSJointOutcome (r d : ℕ) (Stmt Sym Chal : Type) where
  /-- Adaptively chosen statement output by the BCS prover. -/
  stmt : Stmt
  /-- BCS proof output by the prover. -/
  proof : BCSProof r Sym
  /-- Coupled state and bad flag immediately after the prover finishes (before verification). -/
  proverState : BCSSRState Stmt Sym Chal d × Bool
  /-- Verifier Fiat–Shamir challenges derived from `(stmt, proof.roots)`. -/
  chals : Fin r → Chal
  /-- Coupled state and bad flag after deriving the Fiat–Shamir challenges. -/
  chalState : BCSSRState Stmt Sym Chal d × Bool
  /-- Acceptance decision returned by `bcsVerifyOpeningsProg`. -/
  accepted : Bool
  /-- Final coupled state and bad flag after Merkle opening verification. -/
  finalState : BCSSRState Stmt Sym Chal d × Bool

/-- State-restoration transcript extracted from the prover's pre-verifier Merkle trace in a joint
BCS execution outcome. -/
@[expose] def BCSJointOutcome.extractedTranscript (decSym : List Bool → Sym) (defaultSym : Sym)
    (z : BCSJointOutcome r d Stmt Sym Chal) : SRIOPTranscript r d Sym Chal where
  oracles := bcsExtractOracles decSym defaultSym z.proverState.1.mt d z.proof.roots
  chals := z.chals

/-- Unified three-stage execution of a two-channel BCS prover `P` followed by Fiat–Shamir
challenge derivation (`bcsChallengesProg`) and Merkle opening verification
(`bcsVerifyOpeningsProg`) against a flag-instrumented coupled handler `handler`. -/
@[expose] noncomputable def bcsJointExec
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym))
    (handler : (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
      StateT (BCSSRState Stmt Sym Chal d × Bool) PMF (BCSROMSpec Stmt Chal q)) :
    PMF (BCSJointOutcome r d Stmt Sym Chal) := do
  let ((x, prf), s₁) ← (OracleComp.interpret handler P).run (BCSSRState.empty, false)
  let (chals, s₂) ←
    (OracleComp.interpret handler (OracleComp.liftRight (spec₁ := MerkleHashSpec)
      (bcsChallengesProg x prf.roots))).run s₁
  let (ok, s₃) ←
    (OracleComp.interpret handler (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
      (bcsVerifyOpeningsProg iop encSym x prf chals))).run s₂
  return ⟨x, prf, s₁, chals, s₂, ok, s₃⟩

private theorem bcsJointExec_bind_verify
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym))
    (handler : (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
      StateT (BCSSRState Stmt Sym Chal d × Bool) PMF (BCSROMSpec Stmt Chal q)) :
    (bcsJointExec iop encSym P handler).map
        (fun z => ((z.stmt, z.proof), z.accepted, z.finalState)) =
      ((OracleComp.interpret handler P).run (BCSSRState.empty, false)).bind fun ((x, prf), s₁) =>
        ((OracleComp.interpret handler (bcsVerifyROM iop encSym x prf)).run s₁).map
          fun (ok, s₃) => ((x, prf), ok, s₃) := by
  simp only [bcsJointExec, bcsVerifyROM, OracleComp.run_interpret_bind, pmf_norm]
  rfl

/-- Projecting a joint execution outcome onto `(((z.stmt, z.proof), z.accepted), z.finalState)`
recovers the interpretation of `bcsExecROM iop encSym P` under `handler`. -/
theorem bcsJointExec_map_execROM
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym))
    (handler : (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
      StateT (BCSSRState Stmt Sym Chal d × Bool) PMF (BCSROMSpec Stmt Chal q)) :
    (bcsJointExec iop encSym P handler).map
        (fun z => (((z.stmt, z.proof), z.accepted), z.finalState)) =
      (OracleComp.interpret handler (bcsExecROM iop encSym P)).run (BCSSRState.empty, false) := by
  have hbv := congrArg (PMF.map fun (xp, ok, s₃) => ((xp, ok), s₃))
    (bcsJointExec_bind_verify iop encSym P handler)
  rw [bcsExecROM]
  simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_pure, pmf_norm] at hbv ⊢
  rw [hbv]
  refine congrArg (PMF.bind _) (funext fun _ => ?_)
  rw [← PMF.bind_pure_comp]
  rfl

/-- Pointwise product formula for the probability mass of a single `BCSJointOutcome`. -/
private theorem bcsJointExec_apply
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym))
    (h : (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
      StateT (BCSSRState Stmt Sym Chal d × Bool) PMF (BCSROMSpec Stmt Chal q))
    (z : BCSJointOutcome r d Stmt Sym Chal) :
    bcsJointExec iop encSym P h z =
      ((OracleComp.interpret h P).run (BCSSRState.empty, false))
          ((z.stmt, z.proof), z.proverState) *
        ((OracleComp.interpret h (OracleComp.liftRight (spec₁ := MerkleHashSpec)
          (bcsChallengesProg z.stmt z.proof.roots))).run z.proverState) (z.chals, z.chalState) *
        ((OracleComp.interpret h (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
          (bcsVerifyOpeningsProg iop encSym z.stmt z.proof z.chals))).run z.chalState)
          (z.accepted, z.finalState) := by
  rcases z with ⟨x, prf, s₁, ch, s₂, ok, s₃⟩
  simp only [bcsJointExec, pmf_norm]
  rw [Probability.PMF.bind_apply_eq_of_unique _ (a₀ := ((x, prf), s₁)) fun _ _ hy =>
      Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun _ _ =>
        Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun _ _ =>
          PMF.pure_apply_of_ne _ _ fun heq =>
            hy (congrArg (fun o => ((o.stmt, o.proof), o.proverState)) heq).symm,
    Probability.PMF.bind_apply_eq_of_unique _ (a₀ := (ch, s₂)) fun _ _ hy =>
      Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun _ _ =>
        PMF.pure_apply_of_ne _ _ fun heq =>
          hy (congrArg (fun o => (o.chals, o.chalState)) heq).symm,
    Probability.PMF.bind_apply_eq_of_unique _ (a₀ := (ok, s₃)) fun _ _ hy =>
      PMF.pure_apply_of_ne _ _ fun heq =>
        hy (congrArg (fun o => (o.accepted, o.finalState)) heq).symm]
  simp [mul_assoc]

private theorem bcsJointExec_apply_eq_of_not_flagBad [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym))
    (z : BCSJointOutcome r d Stmt Sym Chal) (hz : ¬ FlagBad z.finalState) :
    bcsJointExec iop encSym P (bcsSRMemHandler r d decSym defaultSym σ) z =
      bcsJointExec iop encSym P (bcsSRCoupledHandler r d decSym defaultSym σ) z := by
  classical
  have hiub := identicalUntilBad_bcsSRHandlers (r := r) (d := d) (Stmt := Stmt) (Sym := Sym)
    (Chal := Chal) decSym defaultSym σ
  rcases z with ⟨x, prf, s₁, ch, s₂, ok, s₃⟩
  have hs₃ : ¬ FlagBad s₃ := hz
  rw [bcsJointExec_apply, bcsJointExec_apply]
  have hzero {α : Type} (prog : OracleComp (BCSROMSpec Stmt Chal) α)
      (h : (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
        StateT (BCSSRState Stmt Sym Chal d × Bool) PMF (BCSROMSpec Stmt Chal q))
      (habsorb : ∀ q (s : BCSSRState Stmt Sym Chal d × Bool),
        FlagBad s → ∀ y ∈ (h q s).support, FlagBad y.2)
      {s s' : BCSSRState Stmt Sym Chal d × Bool} {a : α}
      (hs : FlagBad s) (hs' : ¬ FlagBad s') :
      ((OracleComp.interpret h prog).run s) (a, s') = 0 :=
    (PMF.apply_eq_zero_iff _ (a, s')).mpr fun hmem =>
      hs' (OracleComp.bad_of_mem_support_run habsorb _ hs (a, s') hmem)
  -- If either intermediate state is already bad, absorption forces both products to zero.
  by_cases hs₂ : FlagBad s₂
  · rw [hzero _ _ hiub.absorb_first hs₂ hs₃, hzero _ _ hiub.absorb_second hs₂ hs₃,
      mul_zero, mul_zero]
  · by_cases hs₁ : FlagBad s₁
    · rw [hzero _ _ hiub.absorb_first hs₁ hs₂, hzero _ _ hiub.absorb_second hs₁ hs₂,
        mul_zero, zero_mul, mul_zero, zero_mul]
    · rw [hiub.run_apply P _ (x, prf) s₁ hs₁,
        hiub.run_apply (OracleComp.liftRight (spec₁ := MerkleHashSpec)
          (bcsChallengesProg x prf.roots)) s₁ ch s₂ hs₂,
        hiub.run_apply (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
          (bcsVerifyOpeningsProg iop encSym x prf ch)) s₂ ok s₃ hs₃]

/-- On every accepting joint execution whose bad flag stays `false`, the transcript extracted from
the prover's pre-verifier Merkle trace is unlocked in the final state and accepted by
`iopVerify`. -/
private theorem bcsJointExec_mem_good_properties [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym))
    {z : BCSJointOutcome r d Stmt Sym Chal}
    (hmem : z ∈ (bcsJointExec iop encSym P (bcsSRMemHandler r d decSym defaultSym σ)).support)
    (hacc_z : z.accepted = true) (hs₃ : ¬ FlagBad z.finalState) :
    SRTranscriptUnlocked z.finalState.1.unlocked z.stmt (z.extractedTranscript decSym defaultSym) ∧
      iopVerify iop z.stmt z.chals (z.extractedTranscript decSym defaultSym).oracles = true := by
  -- Unpack the three execution stages and propagate `BCSCoupledInv` to `s₃`.
  supp_cases hmem [bcsJointExec] with
    ⟨⟨⟨x, prf⟩, s₁⟩, hP, ⟨chals, s₂⟩, hch, ⟨ok, s₃⟩, hopen, rfl⟩
  dsimp only at hacc_z hs₃
  subst hacc_z
  have hflag₃ : s₃.2 = false := Bool.eq_false_iff.mpr hs₃
  have hinv_fn {α : Type} (prog : OracleComp (BCSROMSpec Stmt Chal) α) :=
    OracleComp.run_interpret_invariant
      (bcsSRMemHandler (Stmt := Stmt) (Chal := Chal) r d decSym defaultSym σ)
      (fun p => p.2 = false → BCSCoupledInv r d decSym defaultSym p.1)
      (fun q p hp a p' hm => bcsSRMemHandler_goodFlagInv σ q p hp a p' hm) prog
  have hg₁ := hinv_fn P (BCSSRState.empty, false)
    (fun _ => bcsCoupledInv_empty r d Stmt Sym Chal decSym defaultSym) _ _ hP
  have hg₂ := hinv_fn _ s₁ hg₁ _ _ hch
  have hinv₃ : BCSCoupledInv r d decSym defaultSym s₃.1 := (hinv_fn _ s₂ hg₂ _ _ hopen) hflag₃
  -- Project the verifier stages onto `bcsMemoize` to apply Merkle trace-extraction soundness.
  have hproj {γ : Type} (prog : OracleComp (BCSROMSpec Stmt Chal) γ) {res : γ}
      {p p' : BCSSRState Stmt Sym Chal d × Bool}
      (h : (res, p') ∈
        ((OracleComp.interpret (bcsSRMemHandler r d decSym defaultSym σ) prog).run p).support) :
      (res, p'.1.trace) ∈ ((OracleComp.interpret (bcsMemoize σ) prog).run p.1.trace).support :=
    run_interpret_bcsSRMemHandler_map_proj decSym defaultSym σ prog p.1 p.2 ▸
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(res, p'), h, rfl⟩
  have hch_mem := hproj _ hch
  have hV_mem :
      (true, s₃.1.trace) ∈
        ((OracleComp.interpret (bcsMemoize σ)
          (bcsVerifyROM iop encSym x prf)).run s₁.1.trace).support := by
    rw [bcsVerifyROM, OracleComp.run_interpret_bind, Probability.PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff]
    exact ⟨(chals, s₂.1.trace), hch_mem, hproj _ hopen⟩
  obtain ⟨chals', hchain', hiop_acc'⟩ :=
    exists_validFSChain_and_iopVerify_of_mem_support_bcsVerifyROM iop hdec defaultSym σ x prf
      hV_mem hinv₃.collisionFree
  -- Reconcile challenges and Merkle-extracted oracles between `s₁`, `s₂`, and `s₃`.
  rw [bcsMemoize, RandomOracle.run_interpret_memoizeSum_liftRight,
    PMF.mem_support_map_iff] at hch_mem
  obtain ⟨⟨c, tr_FS'⟩, hc, heq'⟩ := hch_mem
  obtain ⟨rfl, hst⟩ := Prod.mk.inj heq'.symm
  obtain ⟨hmt₁₂, hfs'⟩ := Prod.mk.inj hst
  have hchain₂ : ValidFSChain s₂.1.fs x (List.ofFn prf.roots) (List.ofFn chals) :=
    validFSChain_of_mem_support_bcsChallengesProg x prf.roots (hfs'.symm ▸ hc)
  obtain ⟨_, hfs₂₃, hextract₂₃⟩ :=
    extractTable_eq_of_mem_support_bcsSRMem_liftLeft decSym defaultSym σ
      (bcsVerifyOpeningsProg iop encSym x prf chals) hopen hflag₃
  have hchain₃ : ValidFSChain s₃.1.fs x (List.ofFn prf.roots) (List.ofFn chals) := by
    simpa only [hfs₂₃] using hchain₂
  have hch_eq : chals' = chals := eq_of_validFSChain_ofFn hinv₃.fsNodup hchain' hchain₃
  have horacles_eq :
      bcsExtractOracles decSym defaultSym s₁.1.mt d prf.roots =
        bcsExtractOracles decSym defaultSym s₃.1.mt d prf.roots := funext fun j =>
    (hmt₁₂ ▸ hextract₂₃ (prf.roots j) (mem_flatMap_take_of_validFSChain hchain₂ j)).symm
  -- Deduce `SRTranscriptUnlocked` from `hinv₃.unlocked_of_validFSChain`.
  refine ⟨?_, ?_⟩
  · rcases hinv₃.unlocked_of_validFSChain x (List.ofFn prf.roots) (List.ofFn chals) (by simp)
        hchain₃ with hnil | hmem_unl
    · left
      have hr0 : r = 0 := by simpa using congrArg List.length hnil
      subst hr0
      simp [BCSJointOutcome.extractedTranscript, SRIOPTranscript.toList]
    · right
      simpa only [BCSJointOutcome.extractedTranscript, SRIOPTranscript.toList, horacles_eq,
        bcsExtractTranscript_ofFn] using hmem_unl
  · simpa only [BCSJointOutcome.extractedTranscript, horacles_eq, hch_eq] using hiop_acc'

/-- Projecting the coupled joint execution `bcsJointExec ... (bcsSRCoupledHandler ...)` onto the
extracted state-restoration transcript and final unlocked-prefix list equals executing
`bcsToSRProver` against `sriopHandler`. -/
theorem map_bcsJointExec_coupled
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) :
    (bcsJointExec iop encSym P (bcsSRCoupledHandler r d decSym defaultSym σ)).map
        (fun z => ((z.stmt, z.extractedTranscript decSym defaultSym), z.finalState.1.unlocked)) =
      ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
        (bcsToSRProver iop encSym decSym defaultSym σ P) [] := by
  rw [runWith_sriopHandler_bcsToSRProver, bcsJointExec]
  simp only [pmf_norm]
  rfl

/-- **Direct concrete state-restoration reduction inequality for `bcsToSRProver`**: for any
winning predicate `P_win` on statements and extracted state-restoration transcripts, the
probability that `bcsJointExec ... (bcsSRMemHandler ...)` accepts while satisfying `P_win` is at
most the probability that `bcsToSRProver` produces an unlocked accepting transcript satisfying
`P_win` under `sriopHandler`, plus the two-channel ROM bad-event loss. -/
theorem bcsJointExec_pred_le_bcsToSRProver [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost (bcsExecROM iop encSym P) Q_MT)
    (P_win : Stmt → SRIOPTranscript r d Sym Chal → Prop) :
    (bcsJointExec iop encSym P (bcsSRMemHandler r d decSym defaultSym σ)).toOuterMeasure
        {z | z.accepted = true ∧ P_win z.stmt (z.extractedTranscript decSym defaultSym)} ≤
      (ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
          (bcsToSRProver iop encSym decSym defaultSym σ P) []).toOuterMeasure
        {((x, tr), unlocked) |
          SRTranscriptUnlocked unlocked x tr ∧
          iopVerify iop x tr.chals tr.oracles = true ∧
          P_win x tr} +
        ((t_FS + r : ℕ) : ℝ≥0∞) * (((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  classical
  set jf := bcsJointExec iop encSym P (bcsSRMemHandler r d decSym defaultSym σ)
  set jc := bcsJointExec iop encSym P (bcsSRCoupledHandler r d decSym defaultSym σ)
  set goodWin : Set (BCSJointOutcome r d Stmt Sym Chal) :=
    {z | z.accepted = true ∧ P_win z.stmt (z.extractedTranscript decSym defaultSym) ∧
      ¬ FlagBad z.finalState}
  set srWin : Set (BCSJointOutcome r d Stmt Sym Chal) :=
    {z | SRTranscriptUnlocked z.finalState.1.unlocked z.stmt
        (z.extractedTranscript decSym defaultSym) ∧
      iopVerify iop z.stmt z.chals (z.extractedTranscript decSym defaultSym).oracles = true ∧
      P_win z.stmt (z.extractedTranscript decSym defaultSym)}
  -- Split the event into `¬ FlagBad z.finalState` and `FlagBad z.finalState`.
  have hsplit :
      jf.toOuterMeasure
          {z | z.accepted = true ∧ P_win z.stmt (z.extractedTranscript decSym defaultSym)} ≤
        jf.toOuterMeasure goodWin + jf.toOuterMeasure {z | FlagBad z.finalState} := by
    refine (jf.toOuterMeasure.mono ?_).trans
      (MeasureTheory.measure_union_le (μ := jf.toOuterMeasure) _ _)
    rintro z ⟨hacc, hwin⟩
    exact (em (FlagBad z.finalState)).elim Or.inr fun hgood => Or.inl ⟨hacc, hwin, hgood⟩
  -- Transfer the good-run branch to `jc` via identical-until-bad and transcript extraction.
  have hgood : jf.toOuterMeasure goodWin ≤ jc.toOuterMeasure srWin := by
    simp only [PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : z ∈ goodWin
    · by_cases hsupp : z ∈ jf.support
      · rw [Set.indicator_of_mem hz]
        obtain ⟨hacc_z, hwin, hgood_z⟩ := hz
        obtain ⟨hunl, hiop⟩ :=
          bcsJointExec_mem_good_properties iop encSym hdec defaultSym σ P hsupp hacc_z hgood_z
        have hmem_sr : z ∈ srWin := ⟨hunl, hiop, hwin⟩
        rw [Set.indicator_of_mem hmem_sr]
        exact le_of_eq
          (bcsJointExec_apply_eq_of_not_flagBad iop encSym decSym defaultSym σ P z hgood_z)
      · have h0 : jf z = 0 := (PMF.apply_eq_zero_iff jf z).mpr hsupp
        simp [Set.indicator_apply, h0]
    · rw [Set.indicator_of_notMem hz]
      exact bot_le
  -- Project the coupled good-run branch directly onto `bcsToSRProver`.
  have hproj_sr :
      jc.toOuterMeasure srWin =
        (ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
            (bcsToSRProver iop encSym decSym defaultSym σ P) []).toOuterMeasure
          {((x, tr), unlocked) | SRTranscriptUnlocked unlocked x tr ∧
            iopVerify iop x tr.chals tr.oracles = true ∧ P_win x tr} := by
    have h := congrArg (PMF.toOuterMeasure ·
      {((x, tr), unlocked) | SRTranscriptUnlocked unlocked x tr ∧
        iopVerify iop x tr.chals tr.oracles = true ∧ P_win x tr})
      (map_bcsJointExec_coupled iop encSym decSym defaultSym σ P)
    rw [PMF.toOuterMeasure_map_apply] at h
    exact h
  -- Project `FlagBad` onto `bcsExecROM` and apply the two-channel additive bound.
  have hbad :
      jf.toOuterMeasure {z | FlagBad z.finalState} ≤
        ((t_FS + r : ℕ) : ℝ≥0∞) * (((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
          (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
    have hproj_bad := congrArg (PMF.toOuterMeasure · {out | FlagBad out.2})
      (bcsJointExec_map_execROM iop encSym P (bcsSRMemHandler r d decSym defaultSym σ))
    rw [PMF.toOuterMeasure_map_apply] at hproj_bad
    exact hproj_bad.trans_le (toOuterMeasure_run_bcsSRMemHandler_bad_le decSym defaultSym σ hMT
      (isCostBounded_bcsFSCost_bcsExecROM iop encSym hFS))
  exact (hsplit.trans (add_le_add (hgood.trans_eq hproj_sr) hbad)).trans_eq (by ring)

/-- **Generic state-restoration reduction for `bcsJointExec`**: if every deterministic
`(t_FS + r)`-query state-restoration prover wins `SRTranscriptUnlocked ∧ iopVerify ∧ P_win` with
probability at most `ε`, then any adaptive prover `P` making at most `t_FS` Fiat–Shamir queries
with combined prover-and-verifier Merkle budget `Q_MT` wins `z.accepted = true ∧ P_win z.stmt
(z.extractedTranscript decSym defaultSym)` under `bcsSRMemHandler` with probability at most
`ε + (t_FS + r) * ((t_FS + r) * (1 / Fintype.card Chal)) + Q_MT * ((3 * Q_MT + r * (t_FS + r)) *
(1 / 2 ^ σ))`. Proved from `bcsJointExec_pred_le_bcsToSRProver` by coin fixing on `bcsToSRProver`
(`isQueryBounded_bcsToSRProver`). -/
theorem bcsJointExec_pred_le [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost (bcsExecROM iop encSym P) Q_MT)
    (P_win : Stmt → SRIOPTranscript r d Sym Chal → Prop)
    {ε : ℝ≥0∞}
    (hsr : ∀ (Q : OracleComp (SRIOPSpec r d Stmt Sym Chal) (Stmt × SRIOPTranscript r d Sym Chal)),
      Q.IsQueryBounded (t_FS + r) →
      ((OracleComp.interpret (sriopHandler r d Stmt Sym Chal) Q).run []).toOuterMeasure
        {((x, tr), unlocked) |
          SRTranscriptUnlocked unlocked x tr ∧
          iopVerify iop x tr.chals tr.oracles = true ∧
          P_win x tr} ≤ ε) :
    (bcsJointExec iop encSym P (bcsSRMemHandler r d decSym defaultSym σ)).toOuterMeasure
        {z | z.accepted = true ∧ P_win z.stmt (z.extractedTranscript decSym defaultSym)} ≤
      ε + ((t_FS + r : ℕ) : ℝ≥0∞) * (((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  have : ∀ q, Fintype (SRIOPSpec r d Stmt Sym Chal q) := fun _ => inferInstance
  refine (bcsJointExec_pred_le_bcsToSRProver iop hdec defaultSym σ hFS hMT P_win).trans
    (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [← ProbOracleComp.coinLaw_bind_runWith_fixCoins]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ω => ?_
  rw [OracleComp.runWith_eq_run_interpret]
  exact hsr _ (ProbOracleComp.isQueryBounded_fixCoins
    (isQueryBounded_bcsToSRProver iop encSym decSym defaultSym σ hFS) ω)

end JointExecution

section BCSROMTheorems

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- **Adaptive BCS ROM soundness from state-restoration soundness** ([BenSassonChiesaSpooner2016];
[ChiesaYogev2024], Theorem 25.2.1, Lemma 25.2.2, and Construction 25.2.3, printed pp. 278–280 /
PDF pp. 294–296): in the unsalted (`s_MT = s_FS = 0`) two-channel transcript-chained ROM (Remark
25.1.3) for fixed-depth `2 ^ d` Merkle trees with symbol codec `Function.LeftInverse decSym encSym`,
if `iop` has state-restoration soundness error `ε_sr` for `lang`, then any adaptive query-bounded
prover `P` making at most `t_FS` Fiat–Shamir queries such that `bcsSoundnessProg iop encSym lang P`
makes at most `Q_MT` Merkle hash queries convinces `bcsVerifyROM` on an adaptively chosen false
statement `x ∉ lang` with probability at most
`ε_sr (t_FS + r) + (t_FS + r) * ((t_FS + r) * (1 / Fintype.card Chal)) +`
`Q_MT * ((3 * Q_MT + r * (t_FS + r)) * (1 / 2 ^ σ))` (explicit additive ROM loss;
information-theoretic query-bounded model without salts or runtime certificates). -/
theorem bcsROMSoundness_of_stateRestoration
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {lang : Set Stmt}
    {ε_sr : ℕ → ℝ≥0∞} (hsr : IOPStateRestorationSoundness iop lang ε_sr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost (bcsSoundnessProg iop encSym lang P) Q_MT) :
    bcsSoundnessGame iop encSym lang P σ true ≤
      ε_sr (t_FS + r) +
        ((t_FS + r : ℕ) : ℝ≥0∞) * (((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  classical
  have hmap_prog : bcsSoundnessProg iop encSym lang P =
      (fun ((x, _), ok) => decide (x ∉ lang) && ok) <$> bcsExecROM iop encSym P := by
    unfold bcsSoundnessProg bcsExecROM
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  have hMT_exec : IsCostBounded bcsMTCost (bcsExecROM iop encSym P) Q_MT :=
    (isCostBounded_map_iff (fun ((x, _), ok) => decide (x ∉ lang) && ok)
      (bcsExecROM iop encSym P) Q_MT).mp (hmap_prog ▸ hMT)
  have hgame : bcsSoundnessGame iop encSym lang P σ true =
      (bcsJointExec iop encSym P (bcsSRMemHandler r d decSym defaultSym σ)).toOuterMeasure
        {z | z.accepted = true ∧ z.stmt ∉ lang} := by
    have hproj :
        ((OracleComp.interpret (bcsSRMemHandler r d decSym defaultSym σ)
          (bcsExecROM iop encSym P)).run (BCSSRState.empty, false)).map
            (fun (res, p) => (res, p.1.trace)) =
          (OracleComp.interpret (bcsMemoize σ) (bcsExecROM iop encSym P)).run ([], []) :=
      run_interpret_bcsSRMemHandler_map_proj decSym defaultSym σ (bcsExecROM iop encSym P)
        BCSSRState.empty false
    rw [bcsSoundnessGame_eq_run_bcsMemoize, ← PMF.toOuterMeasure_apply_singleton, hmap_prog,
      OracleComp.run_interpret_map, PMF.monad_map_eq_map, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_map_apply, ← hproj, ← bcsJointExec_map_execROM iop encSym P _,
      PMF.map_comp, PMF.toOuterMeasure_map_apply]
    congr 1
    ext z
    simp [and_comm]
  rw [hgame]
  refine bcsJointExec_pred_le iop hdec defaultSym σ hFS hMT_exec (fun x _ => x ∉ lang)
    fun Q hQ => ?_
  have hsr' := hsr (t_FS + r) Q hQ
  rw [sriopSoundnessGame, Probability.PMF.map_decide_apply_true] at hsr'
  refine hsr'.trans_eq' (congrArg _ (Set.ext fun ⟨⟨_, _⟩, _⟩ => ?_))
  simp only [Set.mem_ofPred_eq]
  tauto

/-- **Adaptive BCS ROM soundness from state-restoration soundness (separate prover/verifier
Merkle budgets on `P.support`)** ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024], Theorem 25.2.1,
Lemma 25.2.2, and Construction 25.2.3, printed pp. 278–280 / PDF pp. 294–296): unsalted
(`s_MT = s_FS = 0`) two-channel ROM corollary of `bcsROMSoundness_of_stateRestoration` when `P`
makes at most `t_MT` Merkle hash queries and `t_FS` Fiat–Shamir queries, and
`bcsVerifyROM iop encSym x prf` makes at most `q_V` Merkle hash queries for outputs `(x, prf) ∈
P.support`, bounding acceptance on an adaptively chosen false statement by
`ε_sr (t_FS + r) + (t_FS + r) * ((t_FS + r) * (1 / Fintype.card Chal)) +`
`(t_MT + q_V) * ((3 * (t_MT + q_V) + r * (t_FS + r)) * (1 / 2 ^ σ))`. -/
theorem bcsROMSoundness_of_stateRestoration_of_prover_verifier
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {lang : Set Stmt}
    {ε_sr : ℕ → ℝ≥0∞} (hsr : IOPStateRestorationSoundness iop lang ε_sr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) q_V) :
    bcsSoundnessGame iop encSym lang P σ true ≤
      ε_sr (t_FS + r) +
        ((t_FS + r : ℕ) : ℝ≥0∞) * (((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMSoundness_of_stateRestoration hsr hdec defaultSym σ hFS
    (isCostBounded_bcsMTCost_bcsSoundnessProg iop encSym lang hMT hV)

/-- **Adaptive straight-line BCS ROM knowledge soundness from state-restoration knowledge
soundness** ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024], Theorem 26.1.1, Lemma 26.1.2, and
Construction 26.1.3, printed pp. 288–290 / PDF pp. 304–306): in the unsalted (`s_MT = s_FS = 0`)
two-channel transcript-chained ROM (Remark 25.1.3) for fixed-depth `2 ^ d` Merkle trees with
`Function.LeftInverse decSym encSym`, if `iop` has straight-line state-restoration knowledge
soundness error `κ_sr` for `rel` with deterministic transcript-only extractor `iopExtract`, then
for any adaptive query-bounded prover `P` making at most `t_FS` Fiat–Shamir queries such that
`bcsExecROM iop encSym P` makes at most `Q_MT` Merkle hash queries, `bcsKnowledgeSoundnessGame`
(which extracts a candidate witness from `P`'s own pre-verifier Merkle trace `tr_P` with zero
rewinding) accepts on an adaptively chosen `(x, prf)` while failing `rel` with probability at most
`κ_sr (t_FS + r) + (t_FS + r) * ((t_FS + r) * (1 / Fintype.card Chal)) +`
`Q_MT * ((3 * Q_MT + r * (t_FS + r)) * (1 / 2 ^ σ))` (straight-line branch only, without rewinding
state-restoration KS, privacy salts, or runtime certificates). -/
theorem bcsROMKnowledgeSoundness_of_stateRestoration
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {rel : Stmt → Wit → Prop}
    {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {κ_sr : ℕ → ℝ≥0∞} (hks : IOPStateRestorationKnowledgeSoundness iop rel iopExtract κ_sr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost (bcsExecROM iop encSym P) Q_MT) :
    bcsKnowledgeSoundnessGame iop rel iopExtract encSym decSym defaultSym P σ true ≤
      κ_sr (t_FS + r) +
        ((t_FS + r : ℕ) : ℝ≥0∞) * (((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  classical
  have hgame_pmf :
      bcsKnowledgeSoundnessGame iop rel iopExtract encSym decSym defaultSym P σ =
        (bcsJointExec iop encSym P (bcsSRMemHandler r d decSym defaultSym σ)).map fun z =>
          z.accepted && decide (¬ rel z.stmt
            (bcsExtractWitness iopExtract decSym defaultSym z.proverState.1.mt z.stmt
              z.proof.roots)) := by
    have hks_bind :
        bcsKnowledgeSoundnessGame iop rel iopExtract encSym decSym defaultSym P σ =
          ((OracleComp.interpret (bcsMemoize σ) P).run ([], [])).bind
            fun ((x, prf), (tr_P, tr_FS)) =>
              ((OracleComp.interpret (bcsMemoize σ) (bcsVerifyROM iop encSym x prf)).run
                (tr_P, tr_FS)).map fun (ok, _) =>
                  ok && decide (¬ rel x (bcsExtractWitness iopExtract decSym defaultSym tr_P x
                    prf.roots)) := by
      unfold bcsKnowledgeSoundnessGame
      simp [StateT.run'_eq, pmf_norm, PMF.map]
    have hproj :
        ((OracleComp.interpret (bcsSRMemHandler r d decSym defaultSym σ) P).run
            (BCSSRState.empty, false)).map (fun (res, p) => (res, p.1.trace)) =
          (OracleComp.interpret (bcsMemoize σ) P).run ([], []) :=
      run_interpret_bcsSRMemHandler_map_proj decSym defaultSym σ P BCSSRState.empty false
    rw [hks_bind, ← hproj, PMF.bind_map, bcsJointExec]
    simp only [pmf_norm, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun ((x, prf), s₁) => ?_)
    rw [← run_interpret_bcsSRMemHandler_map_proj (r := r) (d := d) decSym defaultSym σ
      (bcsVerifyROM iop encSym x prf) s₁.1 s₁.2, bcsVerifyROM, OracleComp.run_interpret_bind]
    simp only [pmf_norm]
    rfl
  have hgame : bcsKnowledgeSoundnessGame iop rel iopExtract encSym decSym defaultSym P σ true =
      (bcsJointExec iop encSym P (bcsSRMemHandler r d decSym defaultSym σ)).toOuterMeasure
        {z | z.accepted = true ∧
          ¬ rel z.stmt (iopExtract z.stmt (z.extractedTranscript decSym defaultSym).oracles)} := by
    rw [hgame_pmf, Probability.PMF.map_apply_eq_toOuterMeasure]
    congr 1
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, bcsExtractWitness,
      BCSJointOutcome.extractedTranscript, Bool.and_eq_true]
    exact and_congr_right fun _ => decide_eq_true_eq.to_iff
  rw [hgame]
  refine bcsJointExec_pred_le iop hdec defaultSym σ hFS hMT
    (fun x tr => ¬ rel x (iopExtract x tr.oracles)) fun Q hQ => ?_
  have hks' := hks (t_FS + r) Q hQ
  rw [sriopKnowledgeGame, Probability.PMF.map_decide_apply_true] at hks'
  exact hks'.trans_eq' (congrArg _ (Set.ext fun ⟨⟨_, _⟩, _⟩ => by simp))

/-- **Adaptive straight-line BCS ROM knowledge soundness from state-restoration knowledge soundness
(separate prover/verifier Merkle budgets on `P.support`)** ([BenSassonChiesaSpooner2016];
[ChiesaYogev2024], Theorem 26.1.1, Lemma 26.1.2, and Construction 26.1.3, printed pp. 288–290 / PDF
pp. 304–306): unsalted (`s_MT = s_FS = 0`) two-channel straight-line corollary of
`bcsROMKnowledgeSoundness_of_stateRestoration` when `P` makes at most `t_MT` Merkle hash queries and
`t_FS` Fiat–Shamir queries, and `bcsVerifyROM iop encSym x prf` makes at most `q_V` Merkle hash
queries for outputs `(x, prf) ∈ P.support`, bounding extraction failure on an accepted proof by
`κ_sr (t_FS + r) + (t_FS + r) * ((t_FS + r) * (1 / Fintype.card Chal)) +`
`(t_MT + q_V) * ((3 * (t_MT + q_V) + r * (t_FS + r)) * (1 / 2 ^ σ))`. -/
theorem bcsROMKnowledgeSoundness_of_stateRestoration_of_prover_verifier
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {rel : Stmt → Wit → Prop}
    {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {κ_sr : ℕ → ℝ≥0∞} (hks : IOPStateRestorationKnowledgeSoundness iop rel iopExtract κ_sr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) q_V) :
    bcsKnowledgeSoundnessGame iop rel iopExtract encSym decSym defaultSym P σ true ≤
      κ_sr (t_FS + r) +
        ((t_FS + r : ℕ) : ℝ≥0∞) * (((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMKnowledgeSoundness_of_stateRestoration hks hdec defaultSym σ hFS
    (isCostBounded_bcsMTCost_bcsExecROM iop encSym hMT hV)

end BCSROMTheorems

end Cslib.Crypto.Protocols.BCS
