/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehFranklinIBE
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Computational.Pairing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level Boneh–Franklin `BasicIdent` target-group variant over pairing group families

This module instantiates the target-group message variant of the algebraic `BasicIdent` core
(`Cslib.Crypto.BonehFranklinIBE`) over an arbitrary `Cslib.Crypto.PairingGroupFamily` `P` on
binary words, with messages in the target group `P.GT`:

* `setup P setupGen n`: draws group parameters `d ← setupGen n`, samples master secret
  `s ← P.G₀.sampleExp n d`, and outputs `(⟨d, s • g₀⟩, ⟨d, s⟩)`.
* `extractFromPoint P d s qid`: computes the identity secret key `s • qid` on encoded `G₁` points.
* `encryptToPoint P n d pk qid m`: draws `r ← P.G₀.sampleExp n d` and outputs
  `⟨r • g₀, m + r • e(pk, qid)⟩`.
* `decryptWord P d sk ct`: recovers `ct.v - e(ct.u, sk)` using
  `Cslib.Crypto.PrimeOrderGroupFamily.wordSub`.

All four algorithms are certified uniform strict PPT / polynomial time (`isPPTOn_setup`,
`computableInPolyTime_extractFromPoint`, `isPPTOn_encryptToPoint`,
`computableInPolyTime_decryptWord`), and `decryptWord_encryptToPoint` proves perfect decryption
correctness by reducing directly to `BonehFranklinIBE.Params.decrypt_encrypt`.

Challenge-message canonical target-group admissibility (`CanonicalElemMembership P.GT.toFamily`)
lives in `CslibFrontier.Crypto.Computational.DiscreteLog.CanonicalMembership` and is used in
`BonehFranklinIBE.Security`.

## Main definitions

* `Cslib.Crypto.BonehFranklinIBE.setup`, `Cslib.Crypto.BonehFranklinIBE.extractFromPoint`,
  `Cslib.Crypto.BonehFranklinIBE.encryptToPoint`, `Cslib.Crypto.BonehFranklinIBE.decryptWord`:
  word-level `BasicIdent` operations over `P`.

## Main results

* `Cslib.Crypto.BonehFranklinIBE.isPPTOn_setup`,
  `Cslib.Crypto.BonehFranklinIBE.computableInPolyTime_extractFromPoint`,
  `Cslib.Crypto.BonehFranklinIBE.isPPTOn_encryptToPoint`,
  `Cslib.Crypto.BonehFranklinIBE.computableInPolyTime_decryptWord`: strict-PPT and polynomial-time
  certificates for the word-level scheme.
* `Cslib.Crypto.BonehFranklinIBE.decryptWord_encryptToPoint`: perfect decryption correctness.

## Scope and deviations

* Messages live directly in the target group `P.GT` (encoded as `P.GT.encode d m`) rather than
  passing through `[BonehShoup2023]` `E_BF` (§15.6.3.1, KDF + symmetric encryption, proved under
  Decision BDH + KDF + symmetric-encryption security in §15.6.3.3 Theorem 15.6) or through
  Boneh–Franklin's second random oracle `H₂ : GT → {0, 1}^n` (`[BonehFranklin2003]`, §4.1,
  Theorem 4.1, under Computational BDH). Accordingly, selective-ID ROM security in
  `BonehFranklinIBE.Security` is an original reduction resting on `DecisionBDH`
  (`[BonehShoup2023]` §15.6.3.2, Attack Game 15.8 / Definition 15.12).
* Both master key generation (`setup`) and encryption (`encryptToPoint`) draw exponents from the
  dyadic sampler `P.G₀.sampleExp n d` (within `1 / 2 ^ n` statistical distance of uniform over
  `ZMod (P.G₀.order d)`, including `0 mod q`), matching `BonehFranklinIBE.lean`. No
  `register_result` entry is claimed for `[BonehShoup2023]` Theorem 15.6 or `[BonehFranklin2003]`
  Theorem 4.1.

## References

* [D. Boneh, M. Franklin, *Identity-Based Encryption from the Weil Pairing*,
  SIAM J. Comput., 2003, 32(3), pp. 586–615][BonehFranklin2003], Section 4.1 (Theorem 4.1).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.6.3.
-/

public section

namespace Cslib.Crypto.BonehFranklinIBE

open Probability Turing.MultiTapeTM

/-! ### Pairing-group bridge -/

/-- Package the generators and bilinear map of a `PairingGroupFamily` at parameters `d` as
`BonehFranklinIBE.Params`. -/
private def toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  g₁ := P.G₀.generator d
  pair := P.pair d

/-! ### Word-level `BasicIdent` algorithms -/

/-- **Boneh–Franklin `BasicIdent` master setup** over `P`: draw group parameters `d ← setupGen n`,
sample master secret `s ← P.G₀.sampleExp n d`, and return `(mpk, msk) = (⟨d, s • g₀⟩, ⟨d, s⟩)`. -/
@[expose] noncomputable def setup (P : PairingGroupFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc) (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let d ← setupGen n
  let s ← P.G₀.sampleExp n d
  let pk := P.G₀.smul (d, s, P.G₀.encode d (P.G₀.generator d))
  return (encProd P.G₀.encDesc encBits (d, pk), encProd P.G₀.encDesc encNat (d, s))

/-- **Identity secret key extraction** on an encoded identity point `qid ∈ G₁`: compute
`s • qid`. -/
@[expose] def extractFromPoint (P : PairingGroupFamily) (d : P.G₀.Desc) (s : ℕ)
    (qid : List Bool) : List Bool :=
  P.G₁.smul (d, s, qid)

/-- On an encoded `G₁` point `Q`, `extractFromPoint` computes `extractKey s Q`. -/
theorem extractFromPoint_encode (P : PairingGroupFamily) (d : P.G₀.Desc) (s : ℕ)
    (Q : P.G₁.Carrier d) :
    extractFromPoint P d s (P.G₁.encode d Q) =
      P.G₁.encode d (extractKey (s : ZMod (P.G₀.order d)) Q) :=
  P.G₁.smul_encode d s Q

/-- **`BasicIdent` encryption** of an encoded target-group message `m` to encoded master public key
`pk` and encoded identity point `qid`: sample `r ← P.G₀.sampleExp n d` and output
`⟨r • g₀, m + r • e(pk, qid)⟩`. -/
@[expose] noncomputable def encryptToPoint (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pk qid m : List Bool) : ProbComp (List Bool) := do
  let r ← P.G₀.sampleExp n d
  let u := P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))
  let shared := P.GT.smul (d, r, P.pairEncoded (d, pk, qid))
  let v := P.GT.add (d, m, shared)
  return encProd encBits encBits (u, v)

/-- **`BasicIdent` decryption** of ciphertext `ct = ⟨u, v⟩` under encoded identity secret key
`sk`: output `v - e(u, sk)`. -/
@[expose] def decryptWord (P : PairingGroupFamily) (d : P.G₀.Desc) (sk ct : List Bool) :
    List Bool :=
  P.GT.toFamily.wordSub d (dropDelimited ct) (P.pairEncoded (d, undelimit ct, sk))

/-! ### Efficiency certificates -/

/-- `setup P setupGen` is uniform strict PPT whenever `setupGen` is. -/
theorem isPPTOn_setup (P : PairingGroupFamily) {setupGen : ℕ → ProbComp P.G₀.Desc}
    (hgen : IsPPTOn encUnary P.G₀.encDesc setupGen) :
    IsPPTOn encUnary (encProd encBits encBits) (setup P setupGen) := by
  unfold setup
  realize_ppt

/-- `extractFromPoint` is computable in polynomial time. -/
theorem computableInPolyTime_extractFromPoint (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × List Bool => extractFromPoint P p.1 p.2.1 p.2.2)
      (encProd P.G₀.encDesc (encProd encNat encBits)) encBits :=
  P.G₁.computableInPolyTime_smul

/-- `encryptToPoint` is uniform strict PPT. -/
theorem isPPTOn_encryptToPoint (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
      encBits (fun ⟨n, d, pk, qid, m⟩ => encryptToPoint P n d pk qid m) := by
  unfold encryptToPoint
  realize_ppt

/-- `decryptWord` is computable in polynomial time. -/
theorem computableInPolyTime_decryptWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool => decryptWord P p.1 p.2.1 p.2.2)
      (encProd P.G₀.encDesc (encProd encBits encBits)) encBits := by
  unfold decryptWord
  polytime

/-! ### Correctness -/

/-- **Perfect decryption correctness** of word-level `BasicIdent`: for every group parameter `d`,
master secret `s`, identity point `Q : P.G₁.Carrier d`, and target-group message
`M : P.GT.Carrier d`, every ciphertext in the support of `encryptToPoint` decrypts back to
`P.GT.encode d M`. -/
theorem decryptWord_encryptToPoint (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (s : ℕ)
    (Q : P.G₁.Carrier d) (M : P.GT.Carrier d) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encryptToPoint P n d
      (P.G₀.encode d ((s : ZMod (P.G₀.order d)) • P.G₀.generator d))
      (P.G₁.encode d Q) (P.GT.encode d M))).support) :
    decryptWord P d (extractFromPoint P d s (P.G₁.encode d Q)) ct = P.GT.encode d M := by
  simp only [encryptToPoint, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hct
  obtain ⟨r, _, rfl⟩ := hct
  dsimp only [decryptWord]
  rw [undelimit_encProd, dropDelimited_encProd, encBits_apply, encBits_apply,
    P.G₀.smul_encode, P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode,
    extractFromPoint_encode, P.pairEncoded_encode, P.GT.toFamily.wordSub_encode]
  exact congrArg (P.GT.encode d)
    ((toParams P d).decrypt_encrypt id (s : ZMod (P.G₀.order d)) Q (r : ZMod (P.G₀.order d)) M)

end Cslib.Crypto.BonehFranklinIBE
