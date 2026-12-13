/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Init
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Module

/-!
# BBS multi-message bilinear signatures (algebraic and exact-`PMF` core)

Algebraic and exact-`PMF` core of the BBS multi-message signature scheme (after Tessaro and Zhu,
EUROCRYPT 2023, and IETF CFRG `draft-irtf-cfrg-bbs-signatures`) over additive `ZMod q`-modules
`G₁`, `G₂`, `GT` equipped with a `ZMod q`-bilinear pairing `pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT`.

Unlike BBS+ (`Cslib.Crypto.BBSPlusSig`), which carries an extra blinding generator `h₀` and scalar
`s` in each signature `(A, e, s)`, a BBS signature on `m : Fin r → ZMod q` is a pair `(A, e)` with
no `s` component:

`msgCommit params m = params.g₁ + ∑ i : Fin r, m i • params.h i`,
`A = (x + e)⁻¹ • msgCommit params m`.

This module provides:

1. Core signing, verification, and boundary characterizations: `Params`, `Sig`, `msgCommit`,
   `publicKey`, `Verify`, `signVal`, `sign`, completeness (`verify_signVal`,
   `verify_of_sign_eq_some`), left-nondegenerate characterizations (`verify_iff_smul_eq_msgCommit`,
   `verify_iff_eq_signVal`), nonzero-`A` consequence (`sig_A_ne_zero_of_verify`), forbidden-nonce
   impossibility (`not_verify_of_add_eq_zero`), and the degenerate zero-`A` verification boundary
   (`verify_zero_iff`).
2. Same-nonce collision and strong-freshness algebra: `smul_sub_eq_of_verify_e_eq` and
   `msg_ne_of_verify_e_eq_of_ne`.
3. Exact `PMF` signing, statistical distance, and `Signature.Scheme` packaging: `signProb`
   (sampling a uniform nonzero denominator `t ←$ (ZMod q)ˣ` and setting `e = t - x`), exact
   `(q - 1)⁻¹` mass (`eval_signProb_apply_signVal`), support characterization
   (`mem_support_signProb_iff`), subset nonce-hitting bound (`toOuterMeasure_signProb_e_mem_le`),
   `q⁻¹` statistical closeness to uniform `e : ZMod q` (`closeTo_signProb_uniform`), and
   unconditional `Signature.Scheme.Correct` (`scheme`, `scheme_correct`).
4. Randomized presentations and message-independent unlinkability: `RandomizedSig`, `randomizeSig`,
   `RandomizedVerify`, `disclosedCommit`, `PresentationRelation`, completeness
   (`randomizedVerify_randomizeSig`, `presentationRelation_randomizeSig`), exact signature recovery
   from a randomized presentation witness (`verify_recoverSig_of_randomized`), and exact `PMF`
   message-independent unlinkability under uniform nonzero blinding (`map_randomizeSig_eq`,
   `map_randomizeSig_eq_map_randomizeSig`).

## Scope

* This module formalizes the fixed-group algebraic and exact-`PMF` core of BBS signatures; it does
  not formalize computational `sEUF-CMA` security reductions (e.g. from `q`-SDH) or interactive
  selective-disclosure zero-knowledge proof-of-knowledge protocols.
* `Verify` checks the pairing equation
  `pair sig.A (pk + sig.e • g₂) = pair (msgCommit params m) g₂` without an extra `sig.A ≠ 0`
  conjunct so `scheme_correct` holds unconditionally for all `m : Fin r → ZMod q`.
  `sig_A_ne_zero_of_verify` shows `sig.A ≠ 0` is implied whenever
  `pair (msgCommit params m) g₂ ≠ 0`, while `verify_zero_iff` characterizes the complementary
  degenerate `pair (msgCommit params m) g₂ = 0` boundary (including `msgCommit params m = 0`,
  excluded in IETF BBS by checking `A ≠ 1_{G₁}`).
* Tessaro–Zhu (EUROCRYPT 2023) and the IETF CFRG BBS draft are cited in plain prose; no local copy
  was inspected, so no internal section, algorithm, or theorem locators are claimed.

## Main definitions

* `Cslib.Crypto.BBSSig.Params`, `Cslib.Crypto.BBSSig.Sig`: public parameters `(g₁, h, g₂, pair)`
  and BBS signatures `⟨A, e⟩`.
* `Cslib.Crypto.BBSSig.msgCommit`, `Cslib.Crypto.BBSSig.publicKey`, `Cslib.Crypto.BBSSig.Verify`,
  `Cslib.Crypto.BBSSig.signVal`, `Cslib.Crypto.BBSSig.sign`: message commitment without `s`,
  public key, pairing verification, and deterministic/partial signing.
* `Cslib.Crypto.BBSSig.signProb`, `Cslib.Crypto.BBSSig.keyGenProb`, `Cslib.Crypto.BBSSig.scheme`:
  probabilistic signing, key generation, and `Signature.Scheme` packaging.
* `Cslib.Crypto.BBSSig.RandomizedSig`, `Cslib.Crypto.BBSSig.randomizeSig`,
  `Cslib.Crypto.BBSSig.RandomizedVerify`, `Cslib.Crypto.BBSSig.disclosedCommit`,
  `Cslib.Crypto.BBSSig.PresentationRelation`: randomized presentation `(Abar, Bbar)` and the
  selective-disclosure linear relation.

## Main results

* `Cslib.Crypto.BBSSig.verify_signVal`, `Cslib.Crypto.BBSSig.verify_of_sign_eq_some`:
  deterministic signing completeness.
* `Cslib.Crypto.BBSSig.verify_iff_smul_eq_msgCommit`,
  `Cslib.Crypto.BBSSig.verify_iff_eq_signVal`, `Cslib.Crypto.BBSSig.sig_A_ne_zero_of_verify`:
  left-nondegenerate verification characterizations, `A`-uniqueness, and nonzero `A`.
* `Cslib.Crypto.BBSSig.not_verify_of_add_eq_zero`,
  `Cslib.Crypto.BBSSig.verify_zero_iff`: forbidden-nonce and degenerate zero-`A` boundaries.
* `Cslib.Crypto.BBSSig.smul_sub_eq_of_verify_e_eq`,
  `Cslib.Crypto.BBSSig.msg_ne_of_verify_e_eq_of_ne`: same-nonce collision and strong-freshness
  lemmas.
* `Cslib.Crypto.BBSSig.mem_support_signProb_iff`,
  `Cslib.Crypto.BBSSig.eval_signProb_apply_signVal`,
  `Cslib.Crypto.BBSSig.verify_of_mem_support_signProb`,
  `Cslib.Crypto.BBSSig.toOuterMeasure_signProb_e_mem_le`,
  `Cslib.Crypto.BBSSig.closeTo_signProb_uniform`,
  `Cslib.Crypto.BBSSig.scheme_correct`: exact uniformity, nonce-hitting bound, statistical
  closeness to uniform `ZMod q`, and `Signature.Scheme` correctness.
* `Cslib.Crypto.BBSSig.pair_randomizeSig`, `Cslib.Crypto.BBSSig.randomizedVerify_randomizeSig`,
  `Cslib.Crypto.BBSSig.presentationRelation_randomizeSig`,
  `Cslib.Crypto.BBSSig.verify_recoverSig_of_randomized`,
  `Cslib.Crypto.BBSSig.map_randomizeSig_eq`,
  `Cslib.Crypto.BBSSig.map_randomizeSig_eq_map_randomizeSig`: randomized presentation completeness,
  signature recovery soundness, and message-independent unlinkability.

## References

* Stefano Tessaro and Chenzhi Zhu, *Revisiting BBS Signatures*, Advances in Cryptology —
  EUROCRYPT 2023.
* IETF CFRG, *The BBS Signature Scheme* (`draft-irtf-cfrg-bbs-signatures`).
-/

public section

namespace Cslib.Crypto.BBSSig

open Cslib.Probability
open scoped ENNReal

/-- Public parameters for BBS signatures on `r`-message vectors over `ZMod q`-modules
`G₁`, `G₂`, `GT`, with no blinding generator `h₀`. -/
structure Params (G₁ G₂ GT : Type*) (q r : ℕ)
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Base generator `g₁` in `G₁`. -/
  g₁ : G₁
  /-- Message-slot generators `h 0, …, h (r - 1)` in `G₁`. -/
  h : Fin r → G₁
  /-- Base generator `g₂` in `G₂`. -/
  g₂ : G₂
  /-- Bilinear pairing `G₁ × G₂ → GT`. -/
  pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT

/-- A BBS signature pair `(A, e)` (no blinding scalar `s`). -/
@[ext] structure Sig (G₁ : Type*) (q : ℕ) where
  /-- Group element `A = (x + e)⁻¹ • msgCommit params m`. -/
  A : G₁
  /-- Nonce `e` avoiding `-x`. -/
  e : ZMod q

/-- Handwritten decidable equality on `Sig` so `decide` reduces cleanly across `module`
boundaries. -/
instance instDecidableEqSig {G₁ : Type*} {q : ℕ}
    [DecidableEq G₁] [DecidableEq (ZMod q)] : DecidableEq (Sig G₁ q) :=
  fun sig₁ sig₂ =>
    if hA : sig₁.A = sig₂.A then
      if he : sig₁.e = sig₂.e then
        isTrue (Sig.ext hA he)
      else
        isFalse fun hEq => he (congrArg Sig.e hEq)
    else
      isFalse fun hEq => hA (congrArg Sig.A hEq)

/-- Randomized BBS presentation pair `(Abar, Bbar) = (r₁ • A, r₁ • B(m) - (r₁ * e) • A)`. -/
@[ext] structure RandomizedSig (G₁ : Type*) where
  /-- Re-randomized signature element `Abar = r₁ • A`. -/
  Abar : G₁
  /-- Companion verification element `Bbar = r₁ • msgCommit params m - (r₁ * e) • A`. -/
  Bbar : G₁

/-- Handwritten decidable equality on `RandomizedSig` for cross-`module` `decide` checks. -/
instance instDecidableEqRandomizedSig {G₁ : Type*} [DecidableEq G₁] :
    DecidableEq (RandomizedSig G₁) :=
  fun r₁ r₂ =>
    if hA : r₁.Abar = r₂.Abar then
      if hB : r₁.Bbar = r₂.Bbar then
        isTrue (RandomizedSig.ext hA hB)
      else
        isFalse fun hEq => hB (congrArg RandomizedSig.Bbar hEq)
    else
      isFalse fun hEq => hA (congrArg RandomizedSig.Abar hEq)

section Core

variable {G₁ G₂ GT : Type*} {q r : ℕ}
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Message commitment for `m : Fin r → ZMod q` without a blinding scalar:
`params.g₁ + ∑ i : Fin r, m i • params.h i`. -/
@[expose] def msgCommit (params : Params G₁ G₂ GT q r) (m : Fin r → ZMod q) : G₁ :=
  params.g₁ + ∑ i : Fin r, m i • params.h i

/-- Public key `x • params.g₂` corresponding to secret scalar `x : ZMod q`. -/
@[expose] def publicKey (params : Params G₁ G₂ GT q r) (x : ZMod q) : G₂ :=
  x • params.g₂

/-- Pairing verification equation for BBS signatures:
`pair sig.A (pk + sig.e • g₂) = pair (msgCommit params m) g₂`. -/
@[expose] def Verify (params : Params G₁ G₂ GT q r) (pk : G₂) (m : Fin r → ZMod q)
    (sig : Sig G₁ q) : Prop :=
  params.pair sig.A (pk + sig.e • params.g₂) = params.pair (msgCommit params m) params.g₂

/-- Decidable `Verify` instance exposed for `decide` tests. -/
instance instDecidableVerify [DecidableEq GT] (params : Params G₁ G₂ GT q r)
    (pk : G₂) (m : Fin r → ZMod q) (sig : Sig G₁ q) :
    Decidable (Verify params pk m sig) :=
  inferInstanceAs (Decidable
    (params.pair sig.A (pk + sig.e • params.g₂) = params.pair (msgCommit params m) params.g₂))

/-- Deterministic BBS signature value `⟨(x + e)⁻¹ • msgCommit params m, e⟩`. -/
@[expose] def signVal (params : Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q)
    (e : ZMod q) : Sig G₁ q :=
  ⟨(x + e)⁻¹ • msgCommit params m, e⟩

/-- Partial BBS signing returning `none` when `x + e = 0`. -/
@[expose] def sign (params : Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q)
    (e : ZMod q) : Option (Sig G₁ q) :=
  if x + e = 0 then none else some (signVal params x m e)

/-- Under `publicKey params x`, verification is equivalent to `(x + sig.e) • sig.A - msgCommit`
lying in the left kernel of `params.pair (·) params.g₂`. -/
private theorem verify_publicKey_iff (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (sig : Sig G₁ q) :
    Verify params (publicKey params x) m sig ↔
      params.pair ((x + sig.e) • sig.A - msgCommit params m) params.g₂ = 0 := by
  rw [Verify, publicKey, ← add_smul, map_sub, LinearMap.sub_apply, sub_eq_zero,
    map_smul, map_smul, LinearMap.smul_apply]

/-- Under left non-degeneracy of `pair (·) g₂`, verification under `publicKey params x` is
equivalent to the group equation `(x + sig.e) • sig.A = msgCommit params m`. -/
theorem verify_iff_smul_eq_msgCommit (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (x : ZMod q) (m : Fin r → ZMod q) (sig : Sig G₁ q) :
    Verify params (publicKey params x) m sig ↔
      (x + sig.e) • sig.A = msgCommit params m := by
  rw [verify_publicKey_iff]
  constructor
  · intro h
    exact sub_eq_zero.mp (hnd _ h)
  · intro h
    rw [h, sub_self, map_zero, LinearMap.zero_apply]

/-- Nonzero-`A` consequence: whenever `pair (msgCommit params m) g₂ ≠ 0`, every verifying
signature has `sig.A ≠ 0` regardless of `pk`. -/
theorem sig_A_ne_zero_of_verify (params : Params G₁ G₂ GT q r) (pk : G₂)
    (m : Fin r → ZMod q) (sig : Sig G₁ q)
    (hne : params.pair (msgCommit params m) params.g₂ ≠ 0)
    (hver : Verify params pk m sig) :
    sig.A ≠ 0 := by
  intro hA
  apply hne
  rw [← hver, hA, map_zero, LinearMap.zero_apply]

/-- Forbidden-nonce boundary: whenever `x + sig.e = 0` and `pair (msgCommit params m) g₂ ≠ 0`,
no `sig.A : G₁` satisfies `Verify`. -/
theorem not_verify_of_add_eq_zero (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (sig : Sig G₁ q) (hxe : x + sig.e = 0)
    (hne : params.pair (msgCommit params m) params.g₂ ≠ 0) :
    ¬ Verify params (publicKey params x) m sig := by
  intro hver
  apply hne
  have hzero : publicKey params x + sig.e • params.g₂ = 0 := by
    rw [publicKey, ← add_smul, hxe, zero_smul]
  rw [Verify, hzero, map_zero] at hver
  exact hver.symm

/-- Degenerate zero-`A` verification boundary: `⟨0, e⟩` satisfies `Verify` if and only if
`params.pair (msgCommit params m) params.g₂ = 0` (for example, when `msgCommit params m = 0` or
the pairing degenerates), for every public key `pk` and nonce `e`. -/
theorem verify_zero_iff (params : Params G₁ G₂ GT q r) (pk : G₂)
    (m : Fin r → ZMod q) (e : ZMod q) :
    Verify params pk m ⟨0, e⟩ ↔ params.pair (msgCommit params m) params.g₂ = 0 := by
  rw [Verify, map_zero, LinearMap.zero_apply, eq_comm]

/-- Same-nonce collision equation: under left non-degeneracy, two valid signatures with equal
nonce `e` satisfy `(x + e) • (sig₁.A - sig₂.A) = ∑ i, (m₁ i - m₂ i) • h i`. -/
theorem smul_sub_eq_of_verify_e_eq (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (x : ZMod q) {m₁ m₂ : Fin r → ZMod q} {sig₁ sig₂ : Sig G₁ q}
    (h₁ : Verify params (publicKey params x) m₁ sig₁)
    (h₂ : Verify params (publicKey params x) m₂ sig₂)
    (he : sig₁.e = sig₂.e) :
    (x + sig₁.e) • (sig₁.A - sig₂.A) = ∑ i : Fin r, (m₁ i - m₂ i) • params.h i := by
  have heq₁ := (verify_iff_smul_eq_msgCommit params hnd x m₁ sig₁).mp h₁
  have heq₂ := (verify_iff_smul_eq_msgCommit params hnd x m₂ sig₂).mp h₂
  rw [← he] at heq₂
  rw [smul_sub, heq₁, heq₂, msgCommit, msgCommit, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_smul]

/-! ### Randomized presentations -/

/-- Randomize a BBS signature `(A, e)` on `m` by scalar `r₁` into
`⟨r₁ • A, r₁ • msgCommit params m - (r₁ * e) • A⟩`. -/
@[expose] def randomizeSig (params : Params G₁ G₂ GT q r) (m : Fin r → ZMod q)
    (sig : Sig G₁ q) (r₁ : ZMod q) : RandomizedSig G₁ :=
  ⟨r₁ • sig.A, r₁ • msgCommit params m - (r₁ * sig.e) • sig.A⟩

/-- Verification predicate for a randomized presentation: `rsig.Abar ≠ 0` and
`pair rsig.Abar pk = pair rsig.Bbar g₂`. -/
@[expose] def RandomizedVerify (params : Params G₁ G₂ GT q r) (pk : G₂)
    (rsig : RandomizedSig G₁) : Prop :=
  rsig.Abar ≠ 0 ∧ params.pair rsig.Abar pk = params.pair rsig.Bbar params.g₂

/-- Decidable `RandomizedVerify` instance exposed for `decide` tests. -/
instance instDecidableRandomizedVerify [DecidableEq G₁] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (pk : G₂) (rsig : RandomizedSig G₁) :
    Decidable (RandomizedVerify params pk rsig) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Public commitment to the disclosed subset `D : Finset (Fin r)` of messages:
`params.g₁ + ∑ i ∈ D, m i • params.h i`. -/
@[expose] def disclosedCommit (params : Params G₁ G₂ GT q r) (D : Finset (Fin r))
    (m : Fin r → ZMod q) : G₁ :=
  params.g₁ + ∑ i ∈ D, m i • params.h i

/-- Selective-disclosure linear relation for a randomized presentation `rsig` and disclosed subset
`D`: `disclosedCommit params D m = r₃ • rsig.Bbar + eHat • rsig.Abar - ∑ i ∈ Dᶜ, mHid i • h i`.
Linearity in the secret witness `(r₃, eHat, mHid)` plugs directly into `SigmaProtocol.linear`. -/
@[expose] def PresentationRelation (params : Params G₁ G₂ GT q r) (D : Finset (Fin r))
    (m : Fin r → ZMod q) (rsig : RandomizedSig G₁)
    (r₃ eHat : ZMod q) (mHid : Fin r → ZMod q) : Prop :=
  disclosedCommit params D m =
    r₃ • rsig.Bbar + eHat • rsig.Abar - ∑ i ∈ Dᶜ, mHid i • params.h i

/-- Decidable `PresentationRelation` instance exposed for `decide` tests. -/
instance instDecidablePresentationRelation [DecidableEq G₁] (params : Params G₁ G₂ GT q r)
    (D : Finset (Fin r)) (m : Fin r → ZMod q) (rsig : RandomizedSig G₁)
    (r₃ eHat : ZMod q) (mHid : Fin r → ZMod q) :
    Decidable (PresentationRelation params D m rsig r₃ eHat mHid) :=
  inferInstanceAs (Decidable (_ = _))

/-- Pairing identity for any randomized presentation of a valid signature `sig`:
`pair Abar pk = pair Bbar g₂`. -/
theorem pair_randomizeSig (params : Params G₁ G₂ GT q r) (pk : G₂) (m : Fin r → ZMod q)
    (sig : Sig G₁ q) (hver : Verify params pk m sig) (r₁ : ZMod q) :
    params.pair (randomizeSig params m sig r₁).Abar pk =
      params.pair (randomizeSig params m sig r₁).Bbar params.g₂ := by
  have hscaled : params.pair (r₁ • sig.A) (pk + sig.e • params.g₂) =
      r₁ • params.pair (msgCommit params m) params.g₂ := by
    rw [map_smul, LinearMap.smul_apply, hver]
  simp only [map_add, map_smul, LinearMap.smul_apply] at hscaled
  rw [smul_comm sig.e r₁] at hscaled
  simp only [randomizeSig, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, mul_smul]
  rw [← hscaled, add_sub_cancel_right]

/-- Under left non-degeneracy, randomizing a valid signature under `publicKey params x` produces
`⟨r₁ • sig.A, x • (r₁ • sig.A)⟩`, independent of `m` and `sig.e`. -/
private theorem randomizeSig_eq_smul_publicKey (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (x : ZMod q) (m : Fin r → ZMod q) (sig : Sig G₁ q)
    (hver : Verify params (publicKey params x) m sig) (r₁ : ZMod q) :
    randomizeSig params m sig r₁ = ⟨r₁ • sig.A, x • (r₁ • sig.A)⟩ := by
  have heq := (verify_iff_smul_eq_msgCommit params hnd x m sig).mp hver
  refine RandomizedSig.ext rfl ?_
  dsimp only [randomizeSig]
  rw [← heq]
  module

end Core

section Prime

variable {G₁ G₂ GT : Type*} {q r : ℕ} [Fact q.Prime]
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Completeness of `signVal`: whenever `x + e ≠ 0`, `signVal params x m e` verifies under
`publicKey params x`. -/
theorem verify_signVal (params : Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q)
    (e : ZMod q) (hxe : x + e ≠ 0) :
    Verify params (publicKey params x) m (signVal params x m e) := by
  rw [Verify, publicKey, signVal]
  dsimp only
  simp only [← add_smul, map_smul, LinearMap.smul_apply, ← mul_smul, mul_inv_cancel₀ hxe,
    one_smul]

/-- Completeness of partial `sign`: every `some sig` output satisfies `Verify`. -/
theorem verify_of_sign_eq_some (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (e : ZMod q) (sig : Sig G₁ q) (hsig : sign params x m e = some sig) :
    Verify params (publicKey params x) m sig := by
  by_cases hxe : x + e = 0
  · simp [sign, hxe] at hsig
  · simp only [sign, hxe, ↓reduceIte, Option.some.injEq] at hsig
    rw [← hsig]
    exact verify_signVal params x m e hxe

/-- Exact characterization of valid signatures with `x + sig.e ≠ 0` under left non-degeneracy. -/
theorem verify_iff_eq_signVal (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (x : ZMod q) (m : Fin r → ZMod q) (sig : Sig G₁ q) (hxe : x + sig.e ≠ 0) :
    Verify params (publicKey params x) m sig ↔ sig = signVal params x m sig.e := by
  constructor
  · intro hver
    refine Sig.ext ?_ rfl
    have heq := (verify_iff_smul_eq_msgCommit params hnd x m sig).mp hver
    have hinv := congrArg ((x + sig.e)⁻¹ • ·) heq
    simpa only [signVal, ← mul_smul, inv_mul_cancel₀ hxe, one_smul] using hinv
  · intro h
    rw [h]
    exact verify_signVal params x m sig.e hxe

/-- Strong-freshness message separation: under left non-degeneracy, two distinct valid
message-signature pairs sharing a nonce `e` with `x + e ≠ 0` must sign distinct messages
(`m₁ ≠ m₂`). -/
theorem msg_ne_of_verify_e_eq_of_ne (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (x : ZMod q) {m₁ m₂ : Fin r → ZMod q} {sig₁ sig₂ : Sig G₁ q}
    (h₁ : Verify params (publicKey params x) m₁ sig₁)
    (h₂ : Verify params (publicKey params x) m₂ sig₂)
    (he : sig₁.e = sig₂.e) (hxe : x + sig₁.e ≠ 0) (hne : (m₁, sig₁) ≠ (m₂, sig₂)) :
    m₁ ≠ m₂ := by
  intro hm
  apply hne
  subst hm
  have hs₁ := (verify_iff_eq_signVal params hnd x m₁ sig₁ hxe).mp h₁
  have hs₂ := (verify_iff_eq_signVal params hnd x m₁ sig₂ (he ▸ hxe)).mp h₂
  rw [hs₁, hs₂, he]

/-- Completeness of `RandomizedVerify` for a nonzero valid signature blinded by `r₁ ≠ 0`. -/
theorem randomizedVerify_randomizeSig (params : Params G₁ G₂ GT q r) (pk : G₂)
    (m : Fin r → ZMod q) (sig : Sig G₁ q) (hver : Verify params pk m sig)
    (hA : sig.A ≠ 0) {r₁ : ZMod q} (hr₁ : r₁ ≠ 0) :
    RandomizedVerify params pk (randomizeSig params m sig r₁) :=
  ⟨smul_ne_zero hr₁ hA, pair_randomizeSig params pk m sig hver r₁⟩

/-- Completeness of `PresentationRelation`: for any `r₁ ≠ 0` and disclosed subset `D`, the
randomized presentation of `sig` satisfies the linear relation with witness
`(r₁⁻¹, r₁⁻¹ * sig.e, m)`. -/
theorem presentationRelation_randomizeSig (params : Params G₁ G₂ GT q r)
    (D : Finset (Fin r)) (m : Fin r → ZMod q) (sig : Sig G₁ q)
    {r₁ : ZMod q} (hr₁ : r₁ ≠ 0) :
    PresentationRelation params D m (randomizeSig params m sig r₁)
      r₁⁻¹ (r₁⁻¹ * sig.e) m := by
  rw [PresentationRelation, disclosedCommit, randomizeSig]
  dsimp only
  rw [smul_sub, ← mul_smul, inv_mul_cancel₀ hr₁, one_smul, ← mul_smul, ← mul_smul,
    inv_mul_cancel_left₀ hr₁, mul_right_comm, inv_mul_cancel₀ hr₁, one_mul, sub_add_cancel,
    msgCommit, ← Finset.sum_add_sum_compl D (fun i => m i • params.h i), ← add_assoc,
    add_sub_cancel_right]

/-- Soundness / signature recovery for randomized presentations: any passing `RandomizedVerify` pair
`rsig` together with a witness `(r₃, eHat, mHid)` (`r₃ ≠ 0`) satisfying `PresentationRelation`
deterministically recovers a nonzero valid BBS signature `⟨r₃ • rsig.Abar, r₃⁻¹ * eHat⟩` on a
message vector agreeing with `m` on all disclosed indices `D`. -/
theorem verify_recoverSig_of_randomized (params : Params G₁ G₂ GT q r) (pk : G₂)
    (D : Finset (Fin r)) (m : Fin r → ZMod q) (rsig : RandomizedSig G₁)
    {r₃ eHat : ZMod q} {mHid : Fin r → ZMod q}
    (hver : RandomizedVerify params pk rsig) (hr₃ : r₃ ≠ 0)
    (hrel : PresentationRelation params D m rsig r₃ eHat mHid) :
    let mFull : Fin r → ZMod q := fun i => if i ∈ D then m i else mHid i
    let sigRec : Sig G₁ q := ⟨r₃ • rsig.Abar, r₃⁻¹ * eHat⟩
    sigRec.A ≠ 0 ∧ Verify params pk mFull sigRec ∧ ∀ i ∈ D, mFull i = m i := by
  intro mFull sigRec
  have hA : sigRec.A ≠ 0 := smul_ne_zero hr₃ hver.1
  have hcommit : msgCommit params mFull = r₃ • rsig.Bbar + eHat • rsig.Abar := by
    rw [msgCommit, ← Finset.sum_add_sum_compl D (fun i => mFull i • params.h i)]
    have hD : ∑ i ∈ D, mFull i • params.h i = ∑ i ∈ D, m i • params.h i :=
      Finset.sum_congr rfl fun i hi => by simp [mFull, hi]
    have hDc : ∑ i ∈ Dᶜ, mFull i • params.h i = ∑ i ∈ Dᶜ, mHid i • params.h i :=
      Finset.sum_congr rfl fun i hi => by
        have hni : i ∉ D := Finset.mem_compl.mp hi
        simp [mFull, hni]
    rw [hD, hDc, ← add_assoc, ← disclosedCommit, hrel, sub_add_cancel]
  have hV : Verify params pk mFull sigRec := by
    rw [Verify, hcommit]
    dsimp only [sigRec]
    rw [map_add, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hver.2,
      map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, ← mul_smul, mul_right_comm, inv_mul_cancel₀ hr₃, one_mul]
  exact ⟨hA, hV, fun i hi => by simp [mFull, hi]⟩

/-- Exact `PMF` law of a uniformly blinded presentation: when `G₁` is generated by `params.g₁`,
the pairing is left-nondegenerate, and `sig` is a valid nonzero signature under
`publicKey params x`, randomizing `sig` by uniform `r₁ ←$ (ZMod q)ˣ` produces the canonical law
`u ↦ ⟨u • g₁, x • (u • g₁)⟩`, independent of both `m` and `sig`. -/
theorem map_randomizeSig_eq (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (hgen : ∀ a : G₁, ∃ u : ZMod q, a = u • params.g₁)
    (x : ZMod q) (m : Fin r → ZMod q) {sig : Sig G₁ q}
    (hver : Verify params (publicKey params x) m sig) (hA : sig.A ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)ˣ).map
        (fun r₁ : (ZMod q)ˣ => randomizeSig params m sig (r₁ : ZMod q)) =
      (PMF.uniformOfFintype (ZMod q)ˣ).map
        (fun u : (ZMod q)ˣ =>
          RandomizedSig.mk ((u : ZMod q) • params.g₁) (x • ((u : ZMod q) • params.g₁))) := by
  obtain ⟨u₀, hu₀⟩ := hgen sig.A
  have hu₀ne : u₀ ≠ 0 := fun h0 => hA (by rw [hu₀, h0, zero_smul])
  relabel_uniform (fun r₁ => r₁ * Units.mk0 u₀ hu₀ne) with r₁
  rw [randomizeSig_eq_smul_publicKey params hnd x m sig hver, Units.val_mul, Units.val_mk0,
    ← smul_smul, ← hu₀]

/-- Message-independent presentation unlinkability: any two valid nonzero signatures `sig₁`, `sig₂`
under `publicKey params x` — even on different message vectors `m₁`, `m₂` — induce identical
distributions after uniform nonzero blinding. -/
theorem map_randomizeSig_eq_map_randomizeSig (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (hgen : ∀ a : G₁, ∃ u : ZMod q, a = u • params.g₁)
    (x : ZMod q) {m₁ m₂ : Fin r → ZMod q} {sig₁ sig₂ : Sig G₁ q}
    (h₁ : Verify params (publicKey params x) m₁ sig₁) (hA₁ : sig₁.A ≠ 0)
    (h₂ : Verify params (publicKey params x) m₂ sig₂) (hA₂ : sig₂.A ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)ˣ).map
        (fun r₁ : (ZMod q)ˣ => randomizeSig params m₁ sig₁ (r₁ : ZMod q)) =
      (PMF.uniformOfFintype (ZMod q)ˣ).map
        (fun r₁ : (ZMod q)ˣ => randomizeSig params m₂ sig₂ (r₁ : ZMod q)) := by
  rw [map_randomizeSig_eq params hnd hgen x m₁ h₁ hA₁,
    map_randomizeSig_eq params hnd hgen x m₂ h₂ hA₂]

end Prime

section Scheme

variable {G₁ G₂ GT : Type} {q r : ℕ} [Fact q.Prime]
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Probabilistic BBS signing sampling a uniform nonzero denominator `t ←$ (ZMod q)ˣ` and setting
`e = t - x` (equivalently uniform `e : ZMod q` with `x + e ≠ 0`). -/
@[expose] noncomputable def signProb (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) : ProbComp (Sig G₁ q) := do
  let t ← ProbComp.uniform (ZMod q)ˣ
  return signVal params x m ((t : ZMod q) - x)

/-- Support characterization for `signProb`: `sig` lies in the support iff `x + sig.e ≠ 0` and
`sig = signVal params x m sig.e`. -/
theorem mem_support_signProb_iff (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (sig : Sig G₁ q) :
    sig ∈ (ProbComp.eval (signProb params x m)).support ↔
      x + sig.e ≠ 0 ∧ sig = signVal params x m sig.e := by
  simp only [signProb, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, true_and,
    PMF.mem_support_pure_iff]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, rfl⟩
    simpa only [signVal, add_sub_cancel] using t.ne_zero
  · rintro ⟨hxe, hsig⟩
    refine ⟨Units.mk0 (x + sig.e) hxe, ?_⟩
    simpa only [Units.val_mk0, add_sub_cancel_left] using hsig

/-- Every valid signature `signVal params x m e` with `x + e ≠ 0` has exact probability
`(q - 1 : ℝ≥0∞)⁻¹` under `signProb`. -/
theorem eval_signProb_apply_signVal (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (e : ZMod q) (hxe : x + e ≠ 0) :
    ProbComp.eval (signProb params x m) (signVal params x m e) =
      ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  simp only [signProb, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [Probability.PMF.bind_apply_eq_of_unique _ (a₀ := Units.mk0 (x + e) hxe) fun t _ ht =>
    PMF.pure_apply_of_ne _ _ fun hEq => by
      apply ht
      have he : (t : ZMod q) - x = e := congrArg Sig.e hEq.symm
      exact Units.ext (by rw [Units.val_mk0, ← he, add_sub_cancel])]
  simp only [Units.val_mk0, add_sub_cancel_left, PMF.pure_apply_self, mul_one,
    PMF.uniformOfFintype_apply, Fintype.card_units, ZMod.card]

/-- Every signature in the support of `signProb` passes `Verify`. -/
theorem verify_of_mem_support_signProb (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) {sig : Sig G₁ q}
    (hsig : sig ∈ (ProbComp.eval (signProb params x m)).support) :
    Verify params (publicKey params x) m sig := by
  obtain ⟨hxe, hEq⟩ := (mem_support_signProb_iff params x m sig).mp hsig
  rw [hEq]
  exact verify_signVal params x m sig.e hxe

private theorem eval_signProb_eq_map (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) :
    ProbComp.eval (signProb params x m) =
      ((PMF.uniformOfFintype (ZMod q)ˣ).map fun t : (ZMod q)ˣ => (t : ZMod q) - x).map
        (signVal params x m) := by
  simp only [signProb, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_comp, Function.comp_def]
  exact PMF.bind_pure_comp _ _

/-- Valid-nonce hitting bound: the probability that `signProb` draws a nonce in
`B : Finset (ZMod q)` is at most `|B| / (q - 1)`. -/
theorem toOuterMeasure_signProb_e_mem_le (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (B : Finset (ZMod q)) :
    (ProbComp.eval (signProb params x m)).toOuterMeasure {sig | sig.e ∈ B} ≤
      (B.card : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hpre :
      (ProbComp.eval (signProb params x m)).toOuterMeasure {sig | sig.e ∈ B} =
        (PMF.uniformOfFintype (ZMod q)ˣ).toOuterMeasure
          {t : (ZMod q)ˣ | (t : ZMod q) - x ∈ B} := by
    rw [eval_signProb_eq_map, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hpre, PMF.toOuterMeasure_uniformOfFintype, Fintype.card_units, ZMod.card]
  gcongr
  exact Finset.card_le_card_of_injOn (fun t : (ZMod q)ˣ => (t : ZMod q) - x)
    (fun _ ht => (Finset.mem_filter.mp ht).2)
    (fun _ _ _ _ h => Units.ext (sub_left_inj.mp h))

/-- `signProb` is within statistical distance `q⁻¹` of signing with a uniform nonce `e : ZMod q`. -/
theorem closeTo_signProb_uniform (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) :
    Probability.CloseTo (ProbComp.eval (signProb params x m))
      ((PMF.uniformOfFintype (ZMod q)).map (signVal params x m))
      ((q : ℝ≥0∞)⁻¹) := by
  have hclose :
      Probability.CloseTo (PMF.uniformOfFintype (ZMod q))
        ((PMF.uniformOfFintype (ZMod q)ˣ).map fun t : (ZMod q)ˣ => (t : ZMod q) - x)
        ((q : ℝ≥0∞)⁻¹) := by
    have hbad : (PMF.uniformOfFintype (ZMod q)).toOuterMeasure ({-x} : Set (ZMod q)) =
        (q : ℝ≥0∞)⁻¹ := by
      rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card]
    rw [← hbad]
    refine Probability.CloseTo.of_le_off_event ({-x} : Set (ZMod q)) fun e he => ?_
    have hxe : x + e ≠ 0 := fun h0 =>
      he (Set.mem_singleton_iff.mpr (add_eq_zero_iff_eq_neg'.mp h0))
    rw [PMF.map_apply, tsum_eq_single (Units.mk0 (x + e) hxe)]
    · simp only [Units.val_mk0, add_sub_cancel_left, ↓reduceIte, PMF.uniformOfFintype_apply,
        Fintype.card_units, ZMod.card]
      exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.sub_le q 1))
    · intro t ht
      refine ite_eq_right fun hEq => ht (Units.ext ?_)
      rw [Units.val_mk0, hEq, add_sub_cancel]
  rw [eval_signProb_eq_map]
  exact hclose.symm.map (signVal params x m)

/-- Fixed-group BBS key generation drawing a uniform secret scalar `x ←$ ZMod q` and returning
`(publicKey params x, x)`. -/
@[expose] noncomputable def keyGenProb (params : Params G₁ G₂ GT q r) :
    ProbComp (G₂ × ZMod q) := do
  let x ← ProbComp.uniform (ZMod q)
  return (publicKey params x, x)

/-- Fixed-group BBS signature scheme packaged as a `Signature.Scheme`. -/
@[expose] noncomputable def scheme [DecidableEq GT] (params : Params G₁ G₂ GT q r) :
    Signature.Scheme G₂ (ZMod q) (Fin r → ZMod q) (Sig G₁ q) where
  keyGen := keyGenProb params
  sign := signProb params
  verify := fun pk m sig => decide (Verify params pk m sig)

/-- Unconditional correctness of the fixed-group BBS `Signature.Scheme`. -/
theorem scheme_correct [DecidableEq GT] (params : Params G₁ G₂ GT q r) :
    (scheme params).Correct := by
  intro keys hkeys m sig hsig
  simp only [scheme, keyGenProb] at hkeys ⊢
  supp_cases hkeys
  exact decide_eq_true (verify_of_mem_support_signProb params _ m hsig)

end Scheme

end Cslib.Crypto.BBSSig
