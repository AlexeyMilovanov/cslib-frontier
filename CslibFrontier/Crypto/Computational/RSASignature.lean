/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Crypto.Computational.Signature.Scheme

/-!
# RSA signatures on a digest

[BonehShoup2023], Section 13.3.1, signs a message `m` with the RSA key `(n, d)` as
`σ := H(m) ^ d ∈ ℤ_n` and accepts `σ` on `m` when `σ ^ e = H(m)`. `rsaSignature desc H` is this
`Signature.Scheme` for the key `desc` and any digest function `H : M → ℕ`, and
`unhashedRSASignature desc` is the unhashed RSA system of p. 537, which signs a residue
`m : Fin N` directly.

The scheme is the scheme of one key: key generation returns `desc`, where the book's key
generator runs `RSAGen(ℓ, e)`. Every statement about it holds for every key, so it holds for a
key drawn from any law first, as `rsaInversionGame` draws its key. Signatures are natural numbers,
and `verify` accepts `σ` on `m` when `σ < N` and `σ ^ e % N = H m % N`; the book takes `σ ∈ ℤ_n`
and compares `σ ^ e` with `H(m)`, whose range it describes as "embedded in `ℤ_n`".

## Main definitions

* `Cslib.Crypto.rsaSignature`: RSA signatures on the digest `H m`, for a fixed key.
* `Cslib.Crypto.unhashedRSASignature`: RSA signatures on residues modulo `N`, without a hash.

## Main results

* `Cslib.Crypto.rsaSignature_correct`: every signature verifies.
* `Cslib.Crypto.rsaSignature_verify_unique`: valid signatures on a given message are unique under
  `desc.publicKey`.
* `Cslib.Crypto.sufCmaExperiment_rsaSignature_eq_eufCmaExperiment`: strong and existential forgery
  coincide for `rsaSignature desc H`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section
  13.3.1, pp. 536–537.
-/

public section

namespace Cslib.Crypto

open Probability

variable {M : Type}

/-- RSA signatures on a digest, for the key `desc` and the digest function `H`
([BonehShoup2023], Section 13.3.1): the signature on `m` is `H m ^ d % N`, and `σ` is accepted
on `m` when `σ < N` and `σ ^ e % N = H m % N`. Key generation returns the fixed key. -/
@[expose]
def rsaSignature (desc : RSADesc) (H : M → ℕ) : Signature.Scheme RSAPublicKey RSADesc M ℕ where
  keyGen := pure (desc.publicKey, desc)
  sign sk m := pure (rsaInvert sk.modulus sk.d (H m))
  verify pk m σ := decide (σ < pk.N ∧ rsaEval pk.N pk.e σ = H m % pk.N)

/-- The unhashed RSA system ([BonehShoup2023], p. 537): the messages are the residues modulo `N`
and the signature on `m` is `m ^ d % N`. -/
abbrev unhashedRSASignature (desc : RSADesc) :
    Signature.Scheme RSAPublicKey RSADesc (Fin desc.modulus) ℕ :=
  rsaSignature desc Fin.val

/-- The verification test of `rsaSignature`: `σ < N` and `σ ^ e % N = H m % N`. -/
@[simp] theorem rsaSignature_verify_iff (desc : RSADesc) (H : M → ℕ) (pk : RSAPublicKey) (m : M)
    (σ : ℕ) :
    (rsaSignature desc H).verify pk m σ = true ↔
      σ < pk.N ∧ rsaEval pk.N pk.e σ = H m % pk.N := by
  simp [rsaSignature]

/-- Every signature of `rsaSignature` verifies. -/
theorem rsaSignature_correct (desc : RSADesc) (H : M → ℕ) : (rsaSignature desc H).Correct := by
  intro keys hkeys m σ hσ
  simp only [rsaSignature, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hσ
  subst hkeys hσ
  rw [rsaSignature_verify_iff]
  exact ⟨Nat.mod_lt _ desc.modulus_pos, rsaEval_rsaInvert_mod desc (H m)⟩

/-- Valid signatures for `rsaSignature desc H` on a given message `m` under `desc.publicKey` are
unique, because `desc.publicKey.eval` is a bijection on `Fin desc.modulus`. -/
theorem rsaSignature_verify_unique (desc : RSADesc) (H : M → ℕ) (m : M) {σ σ' : ℕ}
    (hσ : (rsaSignature desc H).verify desc.publicKey m σ = true)
    (hσ' : (rsaSignature desc H).verify desc.publicKey m σ' = true) :
    σ = σ' := by
  rw [rsaSignature_verify_iff] at hσ hσ'
  have hinj := (rsaEval_bijective_fin desc).injective
  have heval : desc.publicKey.eval ⟨σ, hσ.1⟩ = desc.publicKey.eval ⟨σ', hσ'.1⟩ := by
    apply Fin.ext
    simpa [RSAPublicKey.val_eval] using hσ.2.trans hσ'.2.symm
  exact congrArg Fin.val (hinj heval)

/-- On every RSA key `desc`, the SUF-CMA and EUF-CMA experiments of `rsaSignature desc H` have
the exact same distribution. -/
theorem sufCmaExperiment_rsaSignature_eq_eufCmaExperiment [DecidableEq M]
    (desc : RSADesc) (H : M → ℕ) (A : Signature.Forger RSAPublicKey M ℕ) :
    ProbComp.eval ((rsaSignature desc H).sufCmaExperiment A) =
      ProbComp.eval ((rsaSignature desc H).eufCmaExperiment A) := by
  refine Signature.Scheme.sufCmaExperiment_eq_eufCmaExperiment
    (rsaSignature_correct desc H) ?_ A
  intro keys hkeys m σ σ' hσ hσ'
  simp only [rsaSignature, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys
  subst hkeys
  exact rsaSignature_verify_unique desc H m hσ hσ'

end Cslib.Crypto
