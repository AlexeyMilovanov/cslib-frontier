/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Init
public import CslibFrontier.Crypto.Computational.Paillier.Algebra
public import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.FieldTheory.Finite.Basic
import CslibFrontier.Tactic.UniformRelabel

/-!
# Okamoto–Uchiyama Additively Homomorphic Encryption

This module formalizes the fixed-modulus algebraic and idealized subgroup-randomness core of the
Okamoto–Uchiyama additively homomorphic public-key encryption scheme over modulus `n = p ^ 2 * q`
(for distinct odd primes `p` and `q` in the full scheme, while the algebraic decryption laws hold
for any prime `p` and `0 < q`), reusing `Paillier.logOneAdd` and the square-modulus power lemmas
from `CslibFrontier.Crypto.Computational.Paillier.Algebra`.

## Main definitions

* `Cslib.Crypto.OkamotoUchiyama.modulus`, `Cslib.Crypto.OkamotoUchiyama.reducePSq`,
  `Cslib.Crypto.OkamotoUchiyama.publicH`: the modulus `p ^ 2 * q`, canonical projection
  `ZMod (p ^ 2 * q) →+* ZMod (p ^ 2)`, and public element `h = g ^ (p ^ 2 * q)`.
* `Cslib.Crypto.OkamotoUchiyama.ValidKey`, `Cslib.Crypto.OkamotoUchiyama.enc`,
  `Cslib.Crypto.OkamotoUchiyama.dec`: valid base condition (`¬ p ∣ g.val` and `L(g ^ (p - 1)) ≠ 0`),
  encryption `g ^ m * h ^ r`, and decryption `L(c ^ (p - 1)) * L(g ^ (p - 1))⁻¹`.
* `Cslib.Crypto.OkamotoUchiyama.publicHUnit`, `Cslib.Crypto.OkamotoUchiyama.rerandSubgroup`,
  `Cslib.Crypto.OkamotoUchiyama.encSubgroup`: unit-level public element `publicHUnit p q g` and
  the idealized subgroup-uniform probabilistic rerandomization / encryption model drawing directly
  from `Subgroup.zpowers hUnit`.
* `Cslib.Crypto.OkamotoUchiyama.ccaFactor`: 1-query chosen-ciphertext factoring recovery
  `Nat.gcd (m - (dec p q g (g ^ m)).val) (modulus p q)`.

## Main results

* `Cslib.Crypto.OkamotoUchiyama.logOneAdd_mul_of_val_mod_eq_one`,
  `Cslib.Crypto.OkamotoUchiyama.logOneAdd_pow_of_val_mod_eq_one`: `Paillier.logOneAdd`
  homomorphism properties `L(a * b) = L(a) + L(b)` and `L(a ^ k) = k * L(a)` on
  `{u : ZMod (p ^ 2) | u.val % p = 1}`.
* `Cslib.Crypto.OkamotoUchiyama.reducePSq_pow_sub_one_val_mod`,
  `Cslib.Crypto.OkamotoUchiyama.reducePSq_publicH_pow_sub_one`,
  `Cslib.Crypto.OkamotoUchiyama.reducePSq_enc_pow_sub_one`: subgroup membership of
  `reducePSq p q g ^ (p - 1)` and Euler/Fermat cancellation eliminating `h ^ r` modulo `p ^ 2`.
* `Cslib.Crypto.OkamotoUchiyama.dec_enc`,
  `Cslib.Crypto.OkamotoUchiyama.enc_mul_enc`, `Cslib.Crypto.OkamotoUchiyama.enc_pow`,
  `Cslib.Crypto.OkamotoUchiyama.dec_mul`, `Cslib.Crypto.OkamotoUchiyama.dec_mul_enc`,
  `Cslib.Crypto.OkamotoUchiyama.dec_pow`, `Cslib.Crypto.OkamotoUchiyama.dec_pow_enc`: exact
  decryption completeness and additive / scalar homomorphisms.
* `Cslib.Crypto.OkamotoUchiyama.orderOf_publicHUnit_dvd`,
  `Cslib.Crypto.OkamotoUchiyama.eval_rerandSubgroup_of_mem`,
  `Cslib.Crypto.OkamotoUchiyama.eval_rerandSubgroup_encSubgroup`,
  `Cslib.Crypto.OkamotoUchiyama.dec_of_mem_support_encSubgroup`: unit-order bound
  `orderOf (publicHUnit p q g) ∣ (p - 1) * (q - 1)`, exact subgroup-uniform rerandomization
  invariance, and support-decryption correctness for `encSubgroup`.
* `Cslib.Crypto.OkamotoUchiyama.ccaFactor_eq_left`: 1-query CCA decryption of `g ^ m` recovers the
  secret factor `p`.

## Scope

* This module formalizes only the fixed-modulus algebraic arithmetic, subgroup homomorphism,
  homomorphic decryption laws, idealized subgroup-uniform rerandomization, and algebraic 1-query
  chosen-ciphertext factoring attack (`ccaFactor`).
* `rerandSubgroup` and `encSubgroup` model idealized exact-subgroup randomness sampled uniformly
  from `Subgroup.zpowers hUnit` rather than the public-key encryptor's `r ← ZMod n` draw (whose
  induced distribution `h ^ r` is only statistically close to uniform on `⟨h⟩`).
* The computational `p`-subgroup assumption (IND-CPA security) and word-level polynomial-time key
  generation are out of scope.

## References

* Tatsuaki Okamoto and Shigenori Uchiyama, *A new public-key cryptosystem as secure as
  factoring*, EUROCRYPT 1998 (textbook presentation; section and page numbers not consulted).
-/

public section

namespace Cslib.Crypto.OkamotoUchiyama

open Cslib.Probability

/-! ### Subgroup `1 mod p` in `ZMod (p ^ 2)` and `Paillier.logOneAdd` homomorphism -/

private theorem val_mod_eq_one_iff_cast_eq_one {p : ℕ} (hp : 1 < p) (u : ZMod (p ^ 2)) :
    u.val % p = 1 ↔ ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) u = 1 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← Nat.cast_one (R := ZMod p),
    ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hp]

private theorem eq_one_add_div_mul_of_val_mod_eq_one {p : ℕ} (hp : 1 < p) {u : ZMod (p ^ 2)}
    (hu : u.val % p = 1) :
    u = 1 + (((u.val - 1) / p : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  have hq := Nat.div_add_mod u.val p
  rw [hu] at hq
  have hsub : u.val - 1 = p * (u.val / p) := by omega
  have hdiv' : (u.val - 1) / p = u.val / p := by
    rw [hsub, Nat.mul_div_right _ (by omega)]
  have hnat : u.val = 1 + (u.val - 1) / p * p := by
    rw [hdiv', Nat.mul_comm]
    omega
  calc
    u = (u.val : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val u).symm
    _ = ((1 + (u.val - 1) / p * p : ℕ) : ZMod (p ^ 2)) := congrArg Nat.cast hnat
    _ = 1 + (((u.val - 1) / p : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by push_cast; ring

private theorem eq_one_add_pow_logOneAdd_of_val_mod_eq_one {p : ℕ} (hp : 1 < p) {u : ZMod (p ^ 2)}
    (hu : u.val % p = 1) :
    u = (1 + (p : ZMod (p ^ 2))) ^ (Paillier.logOneAdd p u).val := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  have hlt2 : u.val < p * p := by
    have hlt := ZMod.val_lt u
    exact pow_two p ▸ hlt
  have hdivlt : (u.val - 1) / p < p := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega
  have : NeZero p := ⟨by omega⟩
  have hval : (Paillier.logOneAdd p u).val = (u.val - 1) / p := by
    rw [Paillier.logOneAdd, ZMod.val_natCast_of_lt hdivlt]
  rw [hval, ZMod.one_add_natCast_pow]
  exact eq_one_add_div_mul_of_val_mod_eq_one hp hu

private theorem logOneAdd_one_add_pow {p : ℕ} (hp : 1 < p) (k : ℕ) :
    Paillier.logOneAdd p ((1 + (p : ZMod (p ^ 2))) ^ k) = k := by
  rw [ZMod.one_add_natCast_pow, Paillier.logOneAdd_one_add_natCast_mul hp]

/-- `Paillier.logOneAdd p` is a homomorphism on `{u : ZMod (p ^ 2) | u.val % p = 1}`:
`L(a * b) = L(a) + L(b)`. -/
theorem logOneAdd_mul_of_val_mod_eq_one {p : ℕ} (hp : 1 < p) {a b : ZMod (p ^ 2)}
    (ha : a.val % p = 1) (hb : b.val % p = 1) :
    Paillier.logOneAdd p (a * b) = Paillier.logOneAdd p a + Paillier.logOneAdd p b := by
  have ha1 := eq_one_add_pow_logOneAdd_of_val_mod_eq_one hp ha
  have hb1 := eq_one_add_pow_logOneAdd_of_val_mod_eq_one hp hb
  have hab : a * b = (1 + (p : ZMod (p ^ 2))) ^
      ((Paillier.logOneAdd p a).val + (Paillier.logOneAdd p b).val) := by
    calc
      a * b = (1 + (p : ZMod (p ^ 2))) ^ (Paillier.logOneAdd p a).val *
          (1 + (p : ZMod (p ^ 2))) ^ (Paillier.logOneAdd p b).val := by rw [← ha1, ← hb1]
      _ = (1 + (p : ZMod (p ^ 2))) ^
          ((Paillier.logOneAdd p a).val + (Paillier.logOneAdd p b).val) := (pow_add _ _ _).symm
  have : NeZero p := ⟨by omega⟩
  rw [hab, logOneAdd_one_add_pow hp]
  push_cast
  simp only [ZMod.natCast_zmod_val]

/-- Powers in `{u : ZMod (p ^ 2) | u.val % p = 1}` multiply `Paillier.logOneAdd p` by the
exponent: `L(a ^ k) = k * L(a)`. -/
theorem logOneAdd_pow_of_val_mod_eq_one {p : ℕ} (hp : 1 < p) {a : ZMod (p ^ 2)}
    (ha : a.val % p = 1) (k : ℕ) :
    Paillier.logOneAdd p (a ^ k) = (k : ZMod p) * Paillier.logOneAdd p a := by
  have : NeZero p := ⟨by omega⟩
  calc
    Paillier.logOneAdd p (a ^ k)
        = Paillier.logOneAdd p
            ((1 + (p : ZMod (p ^ 2))) ^ ((Paillier.logOneAdd p a).val * k)) := by
          rw [pow_mul, ← eq_one_add_pow_logOneAdd_of_val_mod_eq_one hp ha]
    _ = (((Paillier.logOneAdd p a).val * k : ℕ) : ZMod p) := logOneAdd_one_add_pow hp _
    _ = (k : ZMod p) * Paillier.logOneAdd p a := by
        push_cast
        rw [ZMod.natCast_zmod_val, mul_comm]

/-! ### Okamoto–Uchiyama scheme and Euler/Fermat cancellation -/

/-- Okamoto–Uchiyama modulus `n = p ^ 2 * q`. -/
abbrev modulus (p q : ℕ) : ℕ := p ^ 2 * q

/-- Whenever `p` and `q` are positive, `modulus p q = p ^ 2 * q` is positive. -/
theorem modulus_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q) : 0 < modulus p q :=
  mul_pos (pow_pos hp 2) hq

/-- Whenever `p` and `q` are nonzero, `modulus p q = p ^ 2 * q` is nonzero. -/
instance instNeZeroModulus (p q : ℕ) [NeZero p] [NeZero q] : NeZero (modulus p q) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero 2 (NeZero.ne p)) (NeZero.ne q)⟩

/-- Canonical ring homomorphism reducing `ZMod (p ^ 2 * q)` modulo `p ^ 2`. -/
@[expose] def reducePSq (p q : ℕ) : ZMod (modulus p q) →+* ZMod (p ^ 2) :=
  ZMod.castHom (dvd_mul_right (p ^ 2) q) (ZMod (p ^ 2))

/-- Public key element `h = g ^ (p ^ 2 * q)` in `ZMod (p ^ 2 * q)`. -/
@[expose] def publicH (p q : ℕ) (g : ZMod (modulus p q)) : ZMod (modulus p q) :=
  g ^ modulus p q

/-- Okamoto–Uchiyama encryption of `m : ℕ` with randomness `r : ℕ`: `g ^ m * h ^ r` modulo
`p ^ 2 * q`. -/
@[expose] def enc (p q : ℕ) (g h : ZMod (modulus p q)) (m r : ℕ) : ZMod (modulus p q) :=
  g ^ m * h ^ r

/-- Okamoto–Uchiyama decryption of `c : ZMod (p ^ 2 * q)` using secret key `(p, q)` and base `g`:
`L(c ^ (p - 1) mod p ^ 2) * L(g ^ (p - 1) mod p ^ 2)⁻¹` modulo `p`. -/
@[expose] def dec (p q : ℕ) (g c : ZMod (modulus p q)) : ZMod p :=
  Paillier.logOneAdd p (reducePSq p q c ^ (p - 1)) *
    (Paillier.logOneAdd p (reducePSq p q g ^ (p - 1)))⁻¹

/-- Key validity condition for `(p, q, g)`: `p` does not divide `g.val` and
`L(g ^ (p - 1) mod p ^ 2) ≠ 0` (equivalently `g ^ (p - 1) ≢ 1 (mod p ^ 2)`). -/
@[expose] def ValidKey (p q : ℕ) (g : ZMod (modulus p q)) : Prop :=
  ¬ p ∣ g.val ∧ Paillier.logOneAdd p (reducePSq p q g ^ (p - 1)) ≠ 0

/-- Decidability of `ValidKey p q g` for executable key checks. -/
instance instDecidableValidKey (p q : ℕ) (g : ZMod (modulus p q)) :
    Decidable (ValidKey p q g) :=
  inferInstanceAs (Decidable (¬ p ∣ g.val ∧ Paillier.logOneAdd p (reducePSq p q g ^ (p - 1)) ≠ 0))

/-- Reducing `g` modulo `p ^ 2` preserves non-divisibility by `p`. -/
private theorem not_dvd_val_reducePSq {p q : ℕ} (hq0 : 0 < q) (hp0 : 0 < p)
    {g : ZMod (modulus p q)} (hg : ¬ p ∣ g.val) :
    ¬ p ∣ (reducePSq p q g).val := by
  have : NeZero (modulus p q) := ⟨mul_ne_zero (pow_ne_zero 2 hp0.ne') hq0.ne'⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp0.ne'⟩
  rw [reducePSq, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  intro hdvd
  exact hg ((Nat.dvd_mod_iff (dvd_pow_self p two_ne_zero)).mp hdvd)

/-- If `p` is prime and `¬ p ∣ g.val`, then `(reducePSq p q g ^ (p - 1)).val % p = 1`. -/
theorem reducePSq_pow_sub_one_val_mod {p q : ℕ} [Fact p.Prime] (hq0 : 0 < q)
    {g : ZMod (modulus p q)} (hg : ¬ p ∣ g.val) :
    (reducePSq p q g ^ (p - 1)).val % p = 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero (modulus p q) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq0.ne'⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [val_mod_eq_one_iff_cast_eq_one hp.one_lt, map_pow, reducePSq, ZMod.castHom_apply,
    ZMod.castHom_apply, ZMod.cast_eq_val g, ZMod.cast_natCast (dvd_pow_self p two_ne_zero)]
  have hne : (g.val : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hg
  simpa only [ZMod.card] using ZMod.pow_card_sub_one_eq_one hne

/-- **Euler/Fermat cancellation**: for prime `p`, `0 < q`, and `¬ p ∣ g.val`, raising
`h = g ^ (p ^ 2 * q)` to `p - 1` yields `1` modulo `p ^ 2`. -/
theorem reducePSq_publicH_pow_sub_one {p q : ℕ} [Fact p.Prime] (hq0 : 0 < q)
    {g : ZMod (modulus p q)} (hg : ¬ p ∣ g.val) :
    reducePSq p q (publicH p q g) ^ (p - 1) = 1 := by
  have hp : p.Prime := Fact.out
  have hcop : (reducePSq p q g).val.Coprime p :=
    (hp.coprime_iff_not_dvd).mpr (not_dvd_val_reducePSq hq0 hp.pos hg) |>.symm
  have hpow : ((reducePSq p q g).val : ZMod (p ^ 2)) ^ (p * p.totient) = 1 :=
    ZMod.natCast_pow_mul_totient hcop
  rw [ZMod.natCast_zmod_val, Nat.totient_prime hp] at hpow
  rw [publicH, map_pow, ← pow_mul]
  dsimp only [modulus]
  have hexp : p ^ 2 * q * (p - 1) = p * (p - 1) * (p * q) := by ring
  rw [hexp, pow_mul, hpow, one_pow]

/-- Raising an encryption `g ^ m * h ^ r` to `p - 1` modulo `p ^ 2` eliminates `h ^ r` and leaves
`(reducePSq p q g ^ (p - 1)) ^ m`. -/
theorem reducePSq_enc_pow_sub_one {p q : ℕ} [Fact p.Prime] (hq0 : 0 < q)
    {g : ZMod (modulus p q)} (hg : ¬ p ∣ g.val) (m r : ℕ) :
    reducePSq p q (enc p q g (publicH p q g) m r) ^ (p - 1) =
      (reducePSq p q g ^ (p - 1)) ^ m := by
  rw [enc, map_mul, map_pow, map_pow, mul_pow, pow_right_comm _ r (p - 1),
    reducePSq_publicH_pow_sub_one hq0 hg, one_pow, mul_one, pow_right_comm]

/-- **Exact decryption correctness**: for prime `p`, `0 < q`, and a valid key `g`,
`dec p q g (enc p q g (publicH p q g) m r) = (m : ZMod p)`. -/
theorem dec_enc {p q : ℕ} [Fact p.Prime] (hq0 : 0 < q) {g : ZMod (modulus p q)}
    (hvalid : ValidKey p q g) (m r : ℕ) :
    dec p q g (enc p q g (publicH p q g) m r) = (m : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hsub := reducePSq_pow_sub_one_val_mod hq0 hvalid.left
  rw [dec, reducePSq_enc_pow_sub_one hq0 hvalid.left m r,
    logOneAdd_pow_of_val_mod_eq_one hp.one_lt hsub m, mul_assoc, mul_inv_cancel₀ hvalid.right,
    mul_one]

/-! ### Additive and scalar homomorphisms -/

/-- Multiplying two encryptions multiplies their bases and adds their exponents `(m₁ + m₂,
r₁ + r₂)`. -/
theorem enc_mul_enc (p q : ℕ) (g h : ZMod (modulus p q)) (m₁ m₂ r₁ r₂ : ℕ) :
    enc p q g h m₁ r₁ * enc p q g h m₂ r₂ = enc p q g h (m₁ + m₂) (r₁ + r₂) := by
  simp only [enc, pow_add]
  ring

/-- Raising an encryption to power `k` scales both exponents by `k`. -/
theorem enc_pow (p q : ℕ) (g h : ZMod (modulus p q)) (m r k : ℕ) :
    enc p q g h m r ^ k = enc p q g h (k * m) (k * r) := by
  simp only [enc, mul_pow, ← pow_mul]
  rw [Nat.mul_comm m k, Nat.mul_comm r k]

/-- **Additive homomorphism of decryption**: whenever `c₁` and `c₂` lie in the valid ciphertext
domain (their `(p - 1)`-th powers modulo `p ^ 2` are `1 mod p`), `dec` preserves products as sums
modulo `p`. -/
theorem dec_mul {p q : ℕ} [Fact p.Prime] {g c₁ c₂ : ZMod (modulus p q)}
    (hc₁ : (reducePSq p q c₁ ^ (p - 1)).val % p = 1)
    (hc₂ : (reducePSq p q c₂ ^ (p - 1)).val % p = 1) :
    dec p q g (c₁ * c₂) = dec p q g c₁ + dec p q g c₂ := by
  have hp : p.Prime := Fact.out
  simp only [dec, map_mul, mul_pow]
  rw [logOneAdd_mul_of_val_mod_eq_one hp.one_lt hc₁ hc₂, add_mul]

/-- Decryption of the product of two encryptions equals the sum of the decrypted plaintexts. -/
theorem dec_mul_enc {p q : ℕ} [Fact p.Prime] (hq0 : 0 < q) {g : ZMod (modulus p q)}
    (hvalid : ValidKey p q g) (m₁ m₂ r₁ r₂ : ℕ) :
    dec p q g (enc p q g (publicH p q g) m₁ r₁ * enc p q g (publicH p q g) m₂ r₂) =
      (m₁ : ZMod p) + (m₂ : ZMod p) := by
  rw [enc_mul_enc, dec_enc hq0 hvalid (m₁ + m₂) (r₁ + r₂), Nat.cast_add]

/-- **Scalar homomorphism of decryption**: for any `c` satisfying the `1 mod p` invariant,
`dec p q g (c ^ k) = (k : ZMod p) * dec p q g c`. -/
theorem dec_pow {p q : ℕ} [Fact p.Prime] {g c : ZMod (modulus p q)}
    (hc : (reducePSq p q c ^ (p - 1)).val % p = 1) (k : ℕ) :
    dec p q g (c ^ k) = (k : ZMod p) * dec p q g c := by
  have hp : p.Prime := Fact.out
  simp only [dec, map_pow, ← pow_mul]
  rw [Nat.mul_comm k (p - 1), pow_mul, logOneAdd_pow_of_val_mod_eq_one hp.one_lt hc k, mul_assoc]

/-- Decryption of `c ^ k` for an encryption `c` of `m` yields `k * m` modulo `p`. -/
theorem dec_pow_enc {p q : ℕ} [Fact p.Prime] (hq0 : 0 < q) {g : ZMod (modulus p q)}
    (hvalid : ValidKey p q g) (m r k : ℕ) :
    dec p q g (enc p q g (publicH p q g) m r ^ k) = (k : ZMod p) * (m : ZMod p) := by
  rw [enc_pow, dec_enc hq0 hvalid (k * m) (k * r), Nat.cast_mul]

/-! ### Idealized exact-subgroup rerandomization invariance -/

/-- When `g` is coprime to `p` and `q`, `g` lifts to a unit of `ZMod (p ^ 2 * q)`, and `publicH`
is a unit `publicHUnit`. -/
@[expose] def publicHUnit (p q : ℕ) (g : (ZMod (modulus p q))ˣ) : (ZMod (modulus p q))ˣ :=
  g ^ modulus p q

/-- The order of `publicHUnit p q g` divides `(p - 1) * (q - 1)` for distinct primes `p, q`. -/
theorem orderOf_publicHUnit_dvd {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (g : (ZMod (modulus p q))ˣ) :
    orderOf (publicHUnit p q g) ∣ (p - 1) * (q - 1) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have : NeZero (modulus p q) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero⟩
  have htot : (modulus p q).totient = p * (p - 1) * (q - 1) := by
    rw [modulus, Nat.totient_mul (((Nat.coprime_primes hp hq).mpr hpq).pow_left 2),
      Nat.totient_prime_pow_succ hp 1, pow_one, Nat.totient_prime hq]
  have hpow : g ^ (modulus p q).totient = 1 := by
    simpa only [ZMod.card_units_eq_totient] using pow_card_eq_one (x := g)
  refine orderOf_dvd_of_pow_eq_one ?_
  rw [publicHUnit, ← pow_mul, show modulus p q * ((p - 1) * (q - 1)) =
      (modulus p q).totient * (p * q) by rw [htot, modulus]; ring, pow_mul, hpow, one_pow]

/-- Idealized subgroup rerandomization: multiply `c : ZMod (p ^ 2 * q)` by a uniform element of
`Subgroup.zpowers hUnit` (an idealized exact-subgroup randomness model, distinct from the public-key
encryptor's `r ← ZMod n` draw). -/
@[expose] noncomputable def rerandSubgroup {p q : ℕ} [NeZero (modulus p q)]
    (hUnit : (ZMod (modulus p q))ˣ) (c : ZMod (modulus p q)) : ProbComp (ZMod (modulus p q)) :=
  open Classical in do
  let u ← ProbComp.uniform (Subgroup.zpowers hUnit)
  return c * (u.val : ZMod (modulus p q))

/-- Idealized subgroup-uniform probabilistic encryption drawing directly from `Subgroup.zpowers
hUnit` rather than `r ← ZMod (modulus p q)`. -/
@[expose] noncomputable def encSubgroup {p q : ℕ} [NeZero (modulus p q)]
    (g : ZMod (modulus p q)) (hUnit : (ZMod (modulus p q))ˣ) (m : ZMod p) :
    ProbComp (ZMod (modulus p q)) :=
  rerandSubgroup hUnit (g ^ m.val)

/-- Multiplying any element of `encSubgroup` by any `u₀ ∈ Subgroup.zpowers hUnit` yields the exact
distribution `encSubgroup`. -/
theorem eval_rerandSubgroup_of_mem {p q : ℕ} [NeZero (modulus p q)] (g : ZMod (modulus p q))
    (hUnit : (ZMod (modulus p q))ˣ) (m : ZMod p) (u₀ : Subgroup.zpowers hUnit) :
    ProbComp.eval (rerandSubgroup hUnit (g ^ m.val * (u₀.val : ZMod (modulus p q)))) =
      ProbComp.eval (encSubgroup g hUnit m) := by
  classical
  simp only [encSubgroup, rerandSubgroup, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  relabel_uniform (fun u => u₀ * u) with u
  simp only [Subgroup.coe_mul, Units.val_mul, mul_assoc]

/-- **Exact coset rerandomization invariance** over `Subgroup.zpowers hUnit`: rerandomizing a
fresh ciphertext from `encSubgroup` leaves the idealized subgroup-uniform distribution invariant. -/
theorem eval_rerandSubgroup_encSubgroup {p q : ℕ} [NeZero (modulus p q)] (g : ZMod (modulus p q))
    (hUnit : (ZMod (modulus p q))ˣ) (m : ZMod p) :
    ProbComp.eval (do
        let c ← encSubgroup g hUnit m
        rerandSubgroup hUnit c) =
      ProbComp.eval (encSubgroup g hUnit m) := by
  classical
  rw [ProbComp.eval_bind]
  have hcongr : ∀ c ∈ (ProbComp.eval (encSubgroup g hUnit m)).support,
      ProbComp.eval (rerandSubgroup hUnit c) = ProbComp.eval (encSubgroup g hUnit m) := by
    intro c hc
    supp_cases hc [encSubgroup, rerandSubgroup] with ⟨u₀, rfl⟩
    exact eval_rerandSubgroup_of_mem g hUnit m u₀
  rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ hcongr, PMF.bind_const]

/-- **Perfect correctness of idealized subgroup encryption**: every ciphertext in the support of
`encSubgroup` for a valid unit base `gUnit` decrypts to `m`. -/
theorem dec_of_mem_support_encSubgroup {p q : ℕ} [Fact p.Prime] [NeZero (modulus p q)]
    {gUnit : (ZMod (modulus p q))ˣ} (hvalid : ValidKey p q (gUnit : ZMod (modulus p q)))
    {m : ZMod p} {c : ZMod (modulus p q)}
    (hc : c ∈ (ProbComp.eval
      (encSubgroup (gUnit : ZMod (modulus p q)) (publicHUnit p q gUnit) m)).support) :
    dec p q (gUnit : ZMod (modulus p q)) c = m := by
  classical
  have hq0 : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (modulus p q)))
  supp_cases hc [encSubgroup, rerandSubgroup] with ⟨u, rfl⟩
  obtain ⟨k, hk⟩ := (isOfFinOrder_of_finite (publicHUnit p q gUnit)).mem_powers_iff_mem_zpowers.mpr
    u.prop
  have hcoe : (u.val : ZMod (modulus p q)) = (publicH p q (gUnit : ZMod (modulus p q))) ^ k := by
    rw [← hk, Units.val_pow_eq_pow_val, publicHUnit, Units.val_pow_eq_pow_val, publicH]
  rw [hcoe]
  exact (dec_enc hq0 hvalid m.val k).trans (ZMod.natCast_zmod_val m)

/-! ### Algebraic 1-query CCA factoring attack witness -/

/-- One-query CCA factoring recovery: given `m` and the decryption oracle answer
`m' = dec p q g (g ^ m)`, compute `gcd (m - m'.val) n`. -/
@[expose] def ccaFactor (p q : ℕ) (g : ZMod (modulus p q)) (m : ℕ) : ℕ :=
  Nat.gcd (m - (dec p q g (g ^ m)).val) (modulus p q)

/-- **1-query CCA factoring witness**: decrypting the malformed ciphertext `c = g ^ m` whenever
`¬ p ∣ m / p` and `¬ q ∣ m / p` (for instance `m = p` or any `p ≤ m < p ^ 2` with `q ∤ m / p`)
recovers the secret factor `p`. -/
theorem ccaFactor_eq_left {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {g : ZMod (modulus p q)} (hvalid : ValidKey p q g)
    {m : ℕ} (hpdiv : ¬ p ∣ m / p) (hqdiv : ¬ q ∣ m / p) :
    ccaFactor p q g m = p := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hgm : g ^ m = enc p q g (publicH p q g) m 0 := by
    simp only [enc, pow_zero, mul_one]
  rw [ccaFactor, hgm, dec_enc hq.pos hvalid m 0, ZMod.val_natCast]
  have hdiff : m - m % p = p * (m / p) := by
    have hdiv := Nat.div_add_mod m p
    omega
  rw [hdiff, modulus]
  have hmod_mul : p ^ 2 * q = p * (p * q) := by ring
  rw [hmod_mul, Nat.gcd_mul_left]
  have hcop1 : Nat.Coprime (m / p) p := ((hp.coprime_iff_not_dvd).mpr hpdiv).symm
  have hcop2 : Nat.Coprime (m / p) q := ((hq.coprime_iff_not_dvd).mpr hqdiv).symm
  rw [(hcop1.mul_right hcop2).gcd_eq_one, mul_one]

end Cslib.Crypto.OkamotoUchiyama
