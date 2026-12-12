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
public import CslibFrontier.Crypto.Protocols.BCS.ROM.StateRestoration.Reduction

/-!
# State-restoration IOPs and BCS random-oracle soundness reductions

Umbrella re-export for the state-restoration IOP and BCS random-oracle development, organized into
three submodules under `ROM.StateRestoration`:

* `ROM.StateRestoration.Basic`: state-restoration IOP challenge oracle (`SRIOPQuery`, `SRIOPSpec`,
  `SRIOPTranscript`, `sriopHandler`), soundness and straight-line knowledge-soundness games and
  predicates (`IOPStateRestorationSoundness`, `IOPStateRestorationKnowledgeSoundness`), and the
  round-by-round to state-restoration reductions (`stateRestorationSoundness_of_roundByRound`,
  `stateRestorationKnowledgeSoundness_of_deterministicRoundByRound`).
* `ROM.StateRestoration.Coupling`: well-formed Fiat–Shamir chain predicate (`WellFormedFSQuery`),
  stateful oracle handler (`bcsToSRHandler`), explicit BCS-to-state-restoration prover
  `bcsToSRProver` (`isQueryBounded_bcsToSRProver`, `runWith_sriopHandler_bcsToSRProver`), coupled
  state and invariant (`BCSSRState`, `BCSCoupledInv`), identical-until-bad handlers
  (`bcsSRStepWith`, `bcsSRMemHandler`, `bcsSRCoupledHandler`), and two-budget bad-event
  probability bounds.
* `ROM.StateRestoration.Reduction`: joint execution analysis (`BCSJointOutcome`, `bcsJointExec`,
  `bcsJointExec_map_execROM`, `map_bcsJointExec_coupled`, `bcsJointExec_pred_le_bcsToSRProver`,
  `bcsJointExec_pred_le`) and adaptive BCS random-oracle soundness and straight-line
  knowledge-soundness theorems from state-restoration IOPs (`bcsROMSoundness_of_stateRestoration`,
  `bcsROMKnowledgeSoundness_of_stateRestoration`, and their `_of_prover_verifier` corollaries).

## Source-to-Lean scope and deviations

1. **Two-channel unsalted ROM (`s_MT = s_FS = 0`):** `BCSROMSpec Stmt Chal := MerkleHashSpec ⊕ₒ
   BCSFSSpec Stmt Chal` uses one shared `σ`-bit Merkle hash channel and one transcript-chained
   Fiat–Shamir channel ([ChiesaYogev2024], Remark 25.1.3, printed p. 276 / PDF p. 292) without
   salts, yielding the explicit additive error bound
   `err (t_FS + r) + (t_FS + r)^2 / |Chal| + Q_MT * (3 * Q_MT + r * (t_FS + r)) / 2^σ` rather than
   the book's salted single-oracle multi-instance Merkle extraction formula.
2. **Fixed-depth Merkle trees and symbol codec:** IOP oracle tables have fixed size `2 ^ d` with a
   symbol decoder `decSym` satisfying `Function.LeftInverse decSym encSym`.
3. **Straight-line SR knowledge soundness branch only:** formalizes Definitions 23.2.1–23.2.3 via
   a deterministic transcript-only IOP extractor
   `iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit` and straight-line BCS extractor
   `bcsExtractWitness`. Rewinding state-restoration knowledge soundness ([ChiesaYogev2024],
   Definition 23.2.5), zero-knowledge salts, and BCS zero knowledge remain open in #6042.
4. **Deterministic-extraction RBR special case (not Theorem 31.3.1):**
   `IOPDeterministicRoundByRoundKnowledgeSoundness` requires deterministic `extract_of_doomed` on
   complete `doomed` transcripts, which is strictly stronger than [ChiesaYogev2024], Definition
   31.1.6's two-phase per-round experiment. Accordingly,
   `stateRestorationKnowledgeSoundness_of_deterministicRoundByRound` is an intermediate
   deterministic-extraction special case rather than a formalization of Theorem 31.3.1 (the
   Definition 31.1.6 / Theorem 31.3.1 objective remains open in #6042 and #5293).
5. **Information-theoretic query-bounded provers:** `P_SR` and `P` are bounded solely by oracle
   query counts (`b`, `t_FS`, `t_MT`, `q_V` / `Q_MT`), with no runtime bound on `bcsToSRProver` or
   `iopExtract` (`CslibFrontier.Crypto.Protocols.BCS.ROM.PolyTime` certifies `bcsExtractWitness`
   separately).
6. **Adaptive statement choice:** the prover outputs both statement and transcript/proof `(x, tr)`
   or `(x, prf)` adaptively after querying the oracle.

## Implementation notes

Each submodule carries its own `## Implementation notes` section detailing the state-restoration
oracle conventions, identical-until-bad handler decomposition, and joint execution reduction.
Downstream callers importing `CslibFrontier.Crypto.Protocols.BCS.ROM.StateRestoration` see the
complete public API unchanged.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Version 1.2 (2026-03-25), Chapter 23 (Definitions 23.2.1–23.2.3, printed pp. 261–262 / PDF pp.
  277–278), Chapter 25 (Remark 25.1.3, Theorem 25.2.1, Lemma 25.2.2, and Construction 25.2.3,
  printed pp. 276, 278–280 / PDF pp. 292, 294–296), Chapter 26 (Theorem 26.1.1, Lemma 26.1.2, and
  Construction 26.1.3, printed pp. 288–290 / PDF pp. 304–306), and Chapter 31 (Definitions
  31.1.1–31.1.2 and Theorem 31.2.1, printed pp. 382–383 and 388 / PDF pp. 398–399 and 404).
-/
