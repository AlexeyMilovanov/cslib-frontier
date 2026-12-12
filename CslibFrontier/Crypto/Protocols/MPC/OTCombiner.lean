/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Basic
public import CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Counterexamples
public import CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Receiver
public import CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Robust
public import CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Sender

/-!
# Information-Theoretic 1-out-of-2 Oblivious Transfer Combiners

Barrel module for the semi-honest information-theoretic oblivious transfer (OT) combiner suite in
the `Cslib.Crypto.Protocols.MPC` hybrid-oracle framework over `batchOTFunctionality k R`:

* **`CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Basic`**: leaky candidate OT oracle interface
  (`OTLeakage`, `OTLeakage.senderPrivate`, `OTLeakage.receiverPrivate`, `leakyBatchOTSpec`,
  `candidateOTAnswer`, `otBehaviorWorld`), single-call identity wrapper (`singleLeakyOTProtocol`,
  `singleLeakyOTSim`, `evalWith_singleLeakyOTProtocol`, `perfectSemiHonestPrivate_singleLeakyOT`),
  and leakage-stripping unwrapper (`unleakOTProtocol`, `unleakOTSim`, `evalWith_unleakOTProtocol`,
  `perfectSemiHonestPrivate_unleakOT`).
* **`CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Sender`**: `(1, 2)`-sender-privacy combiner
  via additive message splitting `m = r + (m - r)` (`scLeakage`, `senderOTCombiner`,
  `senderBatchOTCombiner`, `senderOTCombinerSim`, `perfectSemiHonestPrivate_senderOTCombiner`,
  `perfectSemiHonestPrivate_senderBatchOTCombiner`).
* **`CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Receiver`**: `(1, 2)`-receiver-privacy
  combiner over any finite additive commutative group `R` via choice-bit splitting
  `c = xor b₀ b₁` and a 4-entry masked table (`rcLeakage`, `ReceiverOTSenderCoins`,
  `receiverOTCombiner`, `receiverBatchOTCombiner`, `receiverOTCombinerSim`,
  `perfectSemiHonestPrivate_receiverOTCombiner`,
  `perfectSemiHonestPrivate_receiverBatchOTCombiner`).
* **`CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Robust`**: `(2, 3)`-robust OT combiner
  tolerating up to one arbitrary candidate fault (`AtMostOneFaulty`, `robust23OTBatchProtocol`,
  `perfectSemiHonestPrivate_robust23OTBatchProtocol`).
* **`CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Counterexamples`**: direct `2×2` compositions
  (`rcOfSCProtocol`, `scOfRCProtocol`), exposed computable view extractors (`rcOfSCExtractChoice`,
  `senderBatchExtractUnchosen`, `receiverUnchosenAt`, `scOfRCExtractUnchosen`), and leakage
  refutations (`rcOfSC_leaks_to_corrupt_sender`, `senderBatchOTCombiner_leaks_to_corrupt_receiver`,
  `scOfRC_leaks_to_corrupt_receiver`).

## Scope

`OTLeakage` models functionally-correct passive/semi-honest candidate OT oracles under
`PerfectSemiHonestPrivate`: malicious/active output corruption, adaptive corruption, and
computational/PPT OT combiners are out of scope. No section or theorem numbers from the OT
combiner papers are claimed.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.2 (Eq. 7.20, p. 640) and Section 7.5.2.1 (Theorem 7.5.7, pp. 702–703).
* D. Harnik, J. Kilian, M. Naor, O. Reingold, and A. Rosen, "On Robust Combiners for Oblivious
  Transfer", EUROCRYPT 2005.
* R. Meier, B. Przydatek, and J. Wullschleger, "Robust Combiners for Oblivious Transfer", TCC 2007.
-/
