/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Tactic.NatDegree

/-!
# Feldman Verifiable Secret Sharing

This module formalizes Feldman's verifiable secret sharing (VSS) over a field `F` acting on an
additive commutative group `G` equipped with an `F`-module structure (`g : G` playing the role of
the group generator, written additively), building on
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation`. The cryptographic instance is
`F = ZMod q` for a prime `q` and `G` a group of order `q`.

1. **Polynomial Commitments and Share Verification (`evalCommit`, `commitPoly`, `commit`,
   `verifyShare`):** given a sharing polynomial `f(X) = a₀ + ∑_{k=1}^t r_k X^k` of degree `≤ t`,
   the dealer publishes commitments `C_k = a_k • g` (`k = 0, ..., t`). Party `i` checks its share
   `s : F` via `s • g = ∑_{k=0}^t (point i)^k • C_k`.
2. **Completeness (`verifyShare_commit`):** every share produced by `Shamir.share` verifies against
   `Feldman.commit`.
3. **Lagrange Interpolation in `G` and Polynomial Soundness (`evalCommit_eq_sum_eval_basis_smul`,
   `reconstruct_smul_eq_commit_zero_of_verified`, `existsUnique_poly_of_verified`,
   `reconstruct_eq_of_verified`):** for any commitment vector `C : Fin (t + 1) → G` (even from a
   corrupt dealer) and any authorized set `J` (`t + 1 ≤ J.card`) of verified shares, whenever
   `g ≠ 0` (so `· • g` is injective over `F`), there is a unique polynomial `f` of degree `≤ t`
   such that `C = commitPoly t g f` and every verified share `s` of any party `i` equals
   `f.eval (point i)`. Consequently, any two authorized coalitions of verified shares reconstruct
   the same secret `a₀` satisfying `a₀ • g = C 0`.

## Protocol model

Feldman's 1987 scheme is Shamir sharing together with commitments to the sharing polynomial's
coefficients "in the exponent"; its consistency argument is interpolation in the exponent
([BonehShoup2023], Lemma 22.1 and Corollary 22.2, pp. 928–929, and Section 22.5.2,
pp. 977–978). The group is written additively as `[AddCommGroup G] [Module F G]`, matching
`Shamir.Interpolation`. This module proves algebraic completeness and unconditional
polynomial-consistency soundness given `g ≠ 0`. The commitment vector publishes `C 0 = a₀ • g`
itself, so Feldman VSS hides at most the scalar `a₀`; recovering a uniformly random `a₀` from
`C 0` is a discrete-logarithm problem. Computational secrecy reductions and distributed key
generation are out of scope here (tracked in #5684).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman.evalCommit`: evaluate a degree-`≤ t`
  group-commitment vector `C : Fin (t + 1) → G` at `x : F`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman.commitPoly`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman.commit`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman.interpCoeffCommit`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman.interpCoeffCommitOfShares`: coefficient-wise
  commitments and Lagrange-interpolated commitments from `pk₀` and node commitments or `t` shares.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman.verifyShare`: Feldman share verification
  predicate `s • g = evalCommit C (params.point i)`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman.verifyShare_commit`: honest completeness.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman.evalCommit_eq_sum_eval_basis_smul`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman.interpCoeffCommit_eq_coeff_smul`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman.interpCoeffCommitOfShares_eq_commit`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman.interpCoeffCommitOfShares_interpCoeffs`:
  Lagrange interpolation of `evalCommit C x` and commitment vectors in `G`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman.reconstruct_smul_eq_commit_zero_of_verified`:
  any authorized verified coalition reconstructs `a` with `a • g = C 0`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman.existsUnique_poly_of_verified`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman.reconstruct_eq_of_verified`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman.exists_coins_of_verified`: unique
  degree-`≤ t` polynomial and Shamir-coin extraction and cross-coalition reconstruction
  consistency for `g ≠ 0`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Lemma 22.1, Corollary 22.2 (pp. 928–929) and Section 22.5.2
  (pp. 977–978).
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman

open Finset
open Cslib.Crypto.Protocols.SecretSharing.Shamir

variable {F Party G : Type*} [Field F] [Fintype Party]

section AddCommMonoid

variable [AddCommMonoid G] [Module F G]

/-! ### Commitments and share verification -/

/-- Evaluate a commitment vector `C : Fin (t + 1) → G` at point `x : F`:
`∑ k : Fin (t + 1), (x ^ k.val) • C k`. -/
@[expose] def evalCommit {t : ℕ} (C : Fin (t + 1) → G) (x : F) : G :=
  ∑ k : Fin (t + 1), (x ^ k.val) • C k

@[simp] theorem evalCommit_zero {t : ℕ} (C : Fin (t + 1) → G) :
    evalCommit C (0 : F) = C 0 := by
  simp only [evalCommit, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
    zero_pow (Nat.succ_ne_zero _), zero_smul, sum_const_zero, add_zero]

theorem evalCommit_add {t : ℕ} (C₁ C₂ : Fin (t + 1) → G) (x : F) :
    evalCommit (C₁ + C₂) x = evalCommit C₁ x + evalCommit C₂ x := by
  simp only [evalCommit, Pi.add_apply, smul_add, sum_add_distrib]

/-- Coefficient-wise commitment vector `k ↦ (f.coeff k.val) • g` of a polynomial `f` up to degree
`t`. -/
@[expose] def commitPoly (t : ℕ) (g : G) (f : _root_.Polynomial F) : Fin (t + 1) → G :=
  fun k => (f.coeff k.val) • g

/-- Feldman commitment vector `C_0 = a₀ • g`, `C_{k+1} = r_k • g` for Shamir sharing randomness
`r : Randomness params` and secret `a₀ : F`. -/
@[expose] def commit (params : Params F Party) (g : G) (r : Randomness params) (a₀ : F) :
    Fin (params.threshold + 1) → G :=
  Fin.cons (a₀ • g) (fun k => r k • g)

@[simp] theorem commit_zero (params : Params F Party) (g : G) (r : Randomness params) (a₀ : F) :
    commit params g r a₀ 0 = a₀ • g :=
  rfl

@[simp] theorem commit_succ (params : Params F Party) (g : G) (r : Randomness params) (a₀ : F)
    (k : Fin params.threshold) :
    commit params g r a₀ k.succ = r k • g :=
  rfl

/-- `commit params g r a₀` equals `commitPoly params.threshold g` applied to the Shamir sharing
polynomial `Polynomial.sharingPolynomial a₀ (Polynomial.tailPolynomial params.threshold r)`. -/
theorem commit_eq_commitPoly (params : Params F Party) (g : G) (r : Randomness params) (a₀ : F) :
    commit params g r a₀ =
      commitPoly params.threshold g
        (Polynomial.sharingPolynomial a₀ (Polynomial.tailPolynomial params.threshold r)) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [commitPoly, Polynomial.coeff_zero_sharingPolynomial]
  · intro j
    simp [commitPoly, Polynomial.sharingPolynomial, Polynomial.tailPolynomial_coeff]

/-- Evaluating `commitPoly t g f` at `x` equals `(f.eval x) • g` whenever `f.degree < t + 1`. -/
theorem evalCommit_commitPoly {t : ℕ} (g : G) {f : _root_.Polynomial F}
    (hf : f.degree < (t + 1 : WithBot ℕ)) (x : F) :
    evalCommit (commitPoly t g f) x = (f.eval x) • g := by
  have hnat : f.natDegree < t + 1 := by
    rw [← Nat.cast_one (R := WithBot ℕ), ← Nat.cast_add] at hf
    nat_degree
  have hev : f.eval x = ∑ k : Fin (t + 1), (x ^ k.val) * f.coeff k.val := by
    rw [_root_.Polynomial.eval_eq_sum_range' hnat, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => by ring
  simp only [evalCommit, commitPoly, hev, sum_smul, mul_smul]

/-- Evaluating `commit params g r a₀` at `params.point i` equals `(share params r a₀ i) • g`. -/
theorem evalCommit_commit (params : Params F Party) (g : G) (r : Randomness params) (a₀ : F)
    (i : Party) :
    evalCommit (commit params g r a₀) (params.point i) = (share params r a₀ i) • g := by
  rw [commit_eq_commitPoly, evalCommit_commitPoly g
    (Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ a₀ params.threshold r)]
  rfl

/-- Feldman share verification predicate: checks `s • g = evalCommit C (params.point i)`. -/
@[expose] def verifyShare (params : Params F Party) (g : G) (C : Fin (params.threshold + 1) → G)
    (i : Party) (s : F) : Prop :=
  s • g = evalCommit C (params.point i)

instance [DecidableEq G] (params : Params F Party) (g : G) (C : Fin (params.threshold + 1) → G)
    (i : Party) (s : F) :
    Decidable (verifyShare params g C i s) :=
  inferInstanceAs (Decidable (_ = _))

/-- **Completeness of Feldman VSS**: every honest Shamir share `share params r a₀ i` verifies
against `commit params g r a₀`. -/
theorem verifyShare_commit (params : Params F Party) (g : G) (r : Randomness params) (a₀ : F)
    (i : Party) :
    verifyShare params g (commit params g r a₀) i (share params r a₀ i) :=
  (evalCommit_commit params g r a₀ i).symm

/-! ### Lagrange interpolation in `G` -/

/-- **Lagrange interpolation of commitment evaluations in `G`**: for any commitment vector
`C : Fin (params.threshold + 1) → G`, any authorized set `J` (`params.threshold + 1 ≤ J.card`), and
any `x : F`, `evalCommit C x` is the Lagrange combination of `evalCommit C (params.point j)`
over `j ∈ J`. -/
theorem evalCommit_eq_sum_eval_basis_smul [DecidableEq Party]
    (params : Params F Party) (C : Fin (params.threshold + 1) → G)
    {J : Finset Party} (hJ : authorized params J) (x : F) :
    evalCommit C x =
      ∑ j ∈ J, (Lagrange.basis J params.point j).eval x • evalCommit C (params.point j) := by
  have hinj : Set.InjOn params.point (J : Set Party) := params.point_injective.injOn
  have hterm : ∀ k : Fin (params.threshold + 1),
      (x ^ k.val) • C k =
        ∑ j ∈ J, ((Lagrange.basis J params.point j).eval x * (params.point j) ^ k.val) • C k := by
    intro k
    have hdeg : ((_root_.Polynomial.X : _root_.Polynomial F) ^ k.val).degree < J.card := by
      rw [_root_.Polynomial.degree_X_pow]; exact_mod_cast k.isLt.trans_le hJ
    have hxpow := Lagrange.eval_eq_sum_eval_basis_mul_eval hinj hdeg x
    simp only [_root_.Polynomial.eval_pow, _root_.Polynomial.eval_X] at hxpow
    rw [hxpow, sum_smul]
  calc evalCommit C x
      = ∑ k : Fin (params.threshold + 1),
          ∑ j ∈ J, ((Lagrange.basis J params.point j).eval x * (params.point j) ^ k.val) • C k :=
        sum_congr rfl fun k _ => hterm k
    _ = ∑ j ∈ J, ∑ k : Fin (params.threshold + 1),
          (Lagrange.basis J params.point j).eval x • ((params.point j) ^ k.val • C k) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_smul]
    _ = ∑ j ∈ J, (Lagrange.basis J params.point j).eval x • evalCommit C (params.point j) := by
        refine sum_congr rfl fun j _ => by simp only [evalCommit, smul_sum]

/-- At `x = 0`, `C 0 = evalCommit C 0` is the `lagrangeWeightAtZero`-weighted sum of
`evalCommit C (params.point j)` over any authorized set `J` (shared with `Pedersen`). -/
theorem commit_zero_eq_sum_lagrangeWeightAtZero_smul_evalCommit
    (params : Params F Party) (C : Fin (params.threshold + 1) → G)
    {J : Finset Party} (hJ : authorized params J) :
    C 0 =
      ∑ j : J, Polynomial.lagrangeWeightAtZero (fun j : J => params.point j) j •
        evalCommit C (params.point j.val) := by
  classical
  have hev := evalCommit_eq_sum_eval_basis_smul params C hJ 0
  rw [evalCommit_zero] at hev
  rw [hev, ← sum_coe_sort J]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.lagrangeWeightAtZero_eq_eval_basis]
  congr 1
  have hbasis :
      Lagrange.basis (Finset.univ : Finset J) (fun x : J => params.point x.val) j =
        Lagrange.basis J params.point j.val := by
    unfold Lagrange.basis
    refine Finset.prod_bij (fun x _ => x.val)
      (fun x hx => Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).2⟩,
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hy).1 (congrArg Subtype.val h),
          Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hbasis]

/-- **Secret-commitment consistency**: for any authorized coalition `J` holding verified Feldman
shares `σ : J → F` against `C`, `(reconstruct params J σ) • g = C 0`. -/
theorem reconstruct_smul_eq_commit_zero_of_verified
    (params : Params F Party) (g : G) (C : Fin (params.threshold + 1) → G)
    {J : Finset Party} (hJ : authorized params J) (σ : J → F)
    (hver : ∀ j : J, verifyShare params g C j.val (σ j)) :
    (reconstruct params J σ) • g = C 0 := by
  rw [reconstruct, Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero, sum_smul,
    commit_zero_eq_sum_lagrangeWeightAtZero_smul_evalCommit params C hJ]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_smul, smul_comm, ← hver j]

/-- Each entry `C m` of any commitment vector `C : Fin (t + 1) → G` is uniquely determined by
`evalCommit C (params.point j)` over any subset `J₀` of size `t + 1`. -/
theorem commit_entry_eq_sum_coeff_basis_smul [DecidableEq Party]
    (params : Params F Party) (C : Fin (params.threshold + 1) → G)
    {J₀ : Finset Party} (hJ₀ : J₀.card = params.threshold + 1)
    (m : Fin (params.threshold + 1)) :
    C m =
      ∑ j ∈ J₀,
        (Lagrange.basis J₀ params.point j).coeff m.val • evalCommit C (params.point j) := by
  have hinj : Set.InjOn params.point (J₀ : Set Party) := params.point_injective.injOn
  have hcoeff : ∀ k : Fin (params.threshold + 1),
      ∑ j ∈ J₀, (params.point j) ^ k.val * (Lagrange.basis J₀ params.point j).coeff m.val =
        if k = m then 1 else 0 := by
    intro k
    have hdeg : ((_root_.Polynomial.X : _root_.Polynomial F) ^ k.val).degree < J₀.card := by
      rw [_root_.Polynomial.degree_X_pow, hJ₀]; exact_mod_cast k.isLt
    have hpoly :
        ((_root_.Polynomial.X : _root_.Polynomial F) ^ k.val) =
          Lagrange.interpolate J₀ params.point (fun j => (params.point j) ^ k.val) := by
      simpa only [_root_.Polynomial.eval_pow, _root_.Polynomial.eval_X] using
        Lagrange.eq_interpolate hinj hdeg
    have hc := congrArg (fun p : _root_.Polynomial F => p.coeff m.val) hpoly
    rw [Lagrange.interpolate_apply, _root_.Polynomial.finsetSum_coeff] at hc
    simp only [_root_.Polynomial.coeff_X_pow, _root_.Polynomial.coeff_C_mul] at hc
    rw [← hc]
    simp only [Fin.ext_iff, eq_comm]
  calc C m
      = ∑ k : Fin (params.threshold + 1), (if k = m then (1 : F) else 0) • C k := by
          simp
    _ = ∑ k : Fin (params.threshold + 1),
          (∑ j ∈ J₀, (params.point j) ^ k.val * (Lagrange.basis J₀ params.point j).coeff m.val) •
            C k :=
        sum_congr rfl fun k _ => by rw [hcoeff k]
    _ = ∑ j ∈ J₀, ∑ k : Fin (params.threshold + 1),
          (Lagrange.basis J₀ params.point j).coeff m.val • ((params.point j) ^ k.val • C k) := by
        simp_rw [sum_smul]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
          rw [mul_comm, mul_smul]
    _ = ∑ j ∈ J₀,
          (Lagrange.basis J₀ params.point j).coeff m.val • evalCommit C (params.point j) := by
        refine sum_congr rfl fun j _ => by simp only [evalCommit, smul_sum]

/-- **Lagrange-in-the-exponent monomial commitment interpolator**: given `pk0 = f(0) • g` and
`vkL l = f(point l) • g` on a node set `L` with `params.threshold ≤ L.card`, computes the `k`-th
monomial coefficient commitment `f.coeff k • g` using only public group operations and no discrete
logarithms. -/
@[expose] noncomputable def interpCoeffCommit [DecidableEq Party] (params : Params F Party)
    (L : Finset Party) (pk0 : G) (vkL : Party → G) (k : Fin (params.threshold + 1)) : G :=
  (Lagrange.basis (insertNone L) params.pointOrZero none).coeff k.val • pk0 +
    ∑ l ∈ L, (Lagrange.basis (insertNone L) params.pointOrZero (some l)).coeff k.val • vkL l

private theorem interpCoeffCommit_eval_eq_commitPoly [DecidableEq Party] (params : Params F Party)
    {L : Finset Party} (g : G) {p : _root_.Polynomial F}
    (hdeg : p.degree < #(insertNone L)) (k : Fin (params.threshold + 1)) :
    interpCoeffCommit params L (p.eval 0 • g) (fun i => p.eval (params.point i) • g) k =
      commitPoly params.threshold g p k := by
  have hpoly : p = Lagrange.interpolate (insertNone L) params.pointOrZero
      (fun o => p.eval (params.pointOrZero o)) :=
    Lagrange.eq_interpolate (params.pointOrZero_injective.injOn (s := ↑(insertNone L))) hdeg
  have hcoeff : p.coeff k.val =
      (Lagrange.basis (insertNone L) params.pointOrZero none).coeff k.val * p.eval 0 +
        ∑ l ∈ L, (Lagrange.basis (insertNone L) params.pointOrZero (some l)).coeff k.val *
          p.eval (params.point l) := by
    conv_lhs => rw [hpoly, Lagrange.interpolate_apply, _root_.Polynomial.finsetSum_coeff]
    rw [sum_insertNone]
    simp only [_root_.Polynomial.coeff_C_mul, Params.pointOrZero_none, Params.pointOrZero_some,
      mul_comm]
  rw [commitPoly, hcoeff, add_smul, sum_smul, interpCoeffCommit]
  congr 1
  · rw [mul_smul]
  · exact sum_congr rfl fun l _ => by rw [mul_smul]

/-- Exactness of `interpCoeffCommit`: whenever `params.threshold ≤ L.card`, interpolating from
`secret • g` and `fun i => share params r secret i • g` reproduces
`commit params g r secret k`. -/
theorem interpCoeffCommit_eq_coeff_smul [DecidableEq Party] (params : Params F Party)
    {L : Finset Party} (hL : params.threshold ≤ L.card) (g : G) (secret : F)
    (r : Randomness params) (k : Fin (params.threshold + 1)) :
    interpCoeffCommit params L (secret • g) (fun i => share params r secret i • g) k =
      commit params g r secret k := by
  let p := Polynomial.sharingPolynomial secret (Polynomial.tailPolynomial params.threshold r)
  have hdeg : p.degree < #(insertNone L) := by
    refine (Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ secret
      params.threshold r).trans_le ?_
    rw [card_insertNone]
    exact_mod_cast Nat.succ_le_succ hL
  have hzero : p.eval 0 = secret := by simp [p, Polynomial.sharingPolynomial_eval]
  rw [commit_eq_commitPoly]
  change interpCoeffCommit params L (secret • g) (fun i => p.eval (params.point i) • g) k =
    commitPoly params.threshold g p k
  rw [← hzero]
  exact interpCoeffCommit_eval_eq_commitPoly params g hdeg k

/-- Share-form wrapper around `interpCoeffCommit`: interpolates the Feldman commitment vector from
constant-term commitment `pk0` and shares `shares : L → F` on `L`. -/
@[expose] noncomputable def interpCoeffCommitOfShares [DecidableEq Party]
    (params : Params F Party) (g : G) (L : Finset Party) (pk0 : G) (shares : L → F)
    (k : Fin (params.threshold + 1)) : G :=
  interpCoeffCommit params L pk0 (fun i => if hi : i ∈ L then shares ⟨i, hi⟩ • g else 0) k

/-- Exactness of `interpCoeffCommitOfShares` on honest Shamir shares `share params r secret`. -/
theorem interpCoeffCommitOfShares_eq_commit [DecidableEq Party] (params : Params F Party)
    (g : G) {L : Finset Party} (hL : params.threshold ≤ L.card) (secret : F)
    (r : Randomness params) :
    interpCoeffCommitOfShares params g L (secret • g) (fun i => share params r secret i.val) =
      commit params g r secret := by
  funext k
  have hcongr :
      interpCoeffCommitOfShares params g L (secret • g)
          (fun i => share params r secret i.val) k =
        interpCoeffCommit params L (secret • g) (fun i => share params r secret i • g) k := by
    unfold interpCoeffCommitOfShares interpCoeffCommit
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun l hl => by simp [hl])
  exact hcongr.trans (interpCoeffCommit_eq_coeff_smul params hL g secret r k)

/-- Exactness of `interpCoeffCommitOfShares` against `interpCoeffs params L hL secret σL`. -/
theorem interpCoeffCommitOfShares_interpCoeffs [DecidableEq Party]
    (params : Params F Party) (g : G) {L : Finset Party} (hL : L.card ≤ params.threshold)
    (secret : F) (σL : L → F) :
    interpCoeffCommitOfShares params g L (secret • g) σL =
      commit params g (interpCoeffs params L hL secret σL) secret := by
  let r := interpCoeffs params L hL secret σL
  let p := Polynomial.sharingPolynomial secret (Polynomial.tailPolynomial params.threshold r)
  have htail_deg : (Polynomial.tailPolynomial params.threshold r).degree < L.card := by
    rw [tailPolynomial_interpCoeffs]
    exact interpTailPolynomial_degree_lt_card params L secret σL
  have hdeg : p.degree < #(insertNone L) := by
    simpa [card_insertNone] using Polynomial.degree_sharingPolynomial_lt_succ secret _ htail_deg
  have hzero : p.eval 0 = secret := by simp [p, Polynomial.sharingPolynomial_eval]
  funext k
  have hcongr : interpCoeffCommitOfShares params g L (secret • g) σL k =
      interpCoeffCommit params L (p.eval 0 • g) (fun i => p.eval (params.point i) • g) k := by
    unfold interpCoeffCommitOfShares interpCoeffCommit
    rw [hzero]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun l hl => ?_)
    have hev : p.eval (params.point l) = σL ⟨l, hl⟩ :=
      share_interpCoeffs params L hL secret σL ⟨l, hl⟩
    simp [hl, hev]
  exact hcongr.trans ((interpCoeffCommit_eval_eq_commitPoly params g hdeg k).trans
    (congrFun (commit_eq_commitPoly params g r secret) k).symm)

end AddCommMonoid

/-! ### Polynomial-consistency soundness -/

section AddCommGroup

variable [AddCommGroup G] [Module F G]

/-- **Soundness / unique degree-`≤ t` polynomial reconstruction**: given `g ≠ 0` in `G`, any
commitment vector `C : Fin (params.threshold + 1) → G`, and any authorized coalition `J` holding
verified shares `σ : J → F`, there exists a unique polynomial `f` of degree
`< params.threshold + 1` such that `C = commitPoly params.threshold g f` and every verified share
`s` of any party `i` equals `f.eval (params.point i)`. -/
theorem existsUnique_poly_of_verified
    (params : Params F Party) {g : G} (hg : g ≠ 0)
    (C : Fin (params.threshold + 1) → G)
    {J : Finset Party} (hJ : authorized params J) (σ : J → F)
    (hver : ∀ j : J, verifyShare params g C j.val (σ j)) :
    ∃! f : _root_.Polynomial F,
      f.degree < (params.threshold + 1 : WithBot ℕ) ∧
      C = commitPoly params.threshold g f ∧
      (∀ i : Party, ∀ s : F, verifyShare params g C i s ↔ s = f.eval (params.point i)) := by
  classical
  obtain ⟨J₀, hJ₀sub, hJ₀card⟩ := Finset.exists_subset_card_eq hJ
  let vals : Party → F := fun j => if hj : j ∈ J then σ ⟨j, hj⟩ else 0
  let f : _root_.Polynomial F := Lagrange.interpolate J₀ params.point vals
  have hdeg : f.degree < (params.threshold + 1 : WithBot ℕ) := by
    have hlt := Lagrange.degree_interpolate_lt vals (params.point_injective.injOn (s := ↑J₀))
    rwa [hJ₀card] at hlt
  have hC : C = commitPoly params.threshold g f := by
    ext m
    rw [commit_entry_eq_sum_coeff_basis_smul params C hJ₀card m, commitPoly]
    have hfcoeff :
        f.coeff m.val =
          ∑ j ∈ J₀, vals j * (Lagrange.basis J₀ params.point j).coeff m.val := by
      simp only [f, Lagrange.interpolate_apply, _root_.Polynomial.finsetSum_coeff,
        _root_.Polynomial.coeff_C_mul]
    rw [hfcoeff, sum_smul]
    refine sum_congr rfl fun j hj₀ => ?_
    have hj : j ∈ J := hJ₀sub hj₀
    have hv : evalCommit C (params.point j) = (vals j) • g := by
      simpa [vals, hj] using (hver ⟨j, hj⟩).symm
    rw [hv, mul_smul, smul_comm]
  have hiff :
      ∀ i : Party, ∀ s : F, verifyShare params g C i s ↔ s = f.eval (params.point i) := by
    intro i s
    rw [verifyShare, hC, evalCommit_commitPoly g hdeg (params.point i), smul_left_inj hg]
  refine ⟨f, ⟨hdeg, hC, hiff⟩, ?_⟩
  rintro f' ⟨hdeg', hC', _⟩
  ext m
  by_cases hm : m < params.threshold + 1
  · exact smul_left_injective F hg (congrFun (hC'.symm.trans hC) ⟨m, hm⟩)
  · have hle : (params.threshold + 1 : WithBot ℕ) ≤ m := by exact_mod_cast not_lt.mp hm
    rw [_root_.Polynomial.coeff_eq_zero_of_degree_lt (hdeg'.trans_le hle),
      _root_.Polynomial.coeff_eq_zero_of_degree_lt (hdeg.trans_le hle)]

/-- **Cross-coalition reconstruction consistency**: whenever `g ≠ 0` and two authorized coalitions
`J₁, J₂` both hold verified Feldman shares against the same commitment vector `C`, they
reconstruct the exact same secret `reconstruct params J₁ σ₁ = reconstruct params J₂ σ₂`. -/
theorem reconstruct_eq_of_verified
    (params : Params F Party) {g : G} (hg : g ≠ 0)
    (C : Fin (params.threshold + 1) → G)
    {J₁ J₂ : Finset Party} (hJ₁ : authorized params J₁) (hJ₂ : authorized params J₂)
    (σ₁ : J₁ → F) (σ₂ : J₂ → F)
    (hver₁ : ∀ j : J₁, verifyShare params g C j.val (σ₁ j))
    (hver₂ : ∀ j : J₂, verifyShare params g C j.val (σ₂ j)) :
    reconstruct params J₁ σ₁ = reconstruct params J₂ σ₂ := by
  rw [← smul_left_inj hg, reconstruct_smul_eq_commit_zero_of_verified params g C hJ₁ σ₁ hver₁,
    reconstruct_smul_eq_commit_zero_of_verified params g C hJ₂ σ₂ hver₂]

/-- Verified Feldman shares on an authorized set `J` come from Shamir coins `(secret, r)` whose
commitment `commit params g r secret` is the commitment vector `C`, provided `g ≠ 0`. -/
theorem exists_coins_of_verified
    (params : Params F Party) {g : G} (hg : g ≠ 0)
    (C : Fin (params.threshold + 1) → G)
    {J : Finset Party} (hJ : authorized params J) (σ : Party → F)
    (hver : ∀ i ∈ J, verifyShare params g C i (σ i)) :
    ∃ c : F × Randomness params, commit params g c.snd c.fst = C ∧
      ∀ i ∈ J, share params c.snd c.fst i = σ i := by
  obtain ⟨f, ⟨hdeg, hC, hiff⟩, -⟩ :=
    existsUnique_poly_of_verified params hg C hJ (fun j : J => σ j) fun j => hver j j.property
  have hf := Polynomial.sharingPolynomial_tailPolynomial_coeff hdeg
  refine ⟨(f.coeff 0, fun k => f.coeff (k.val + 1)), ?_, fun i hi => ?_⟩
  · rw [commit_eq_commitPoly, hf, hC]
  · rw [share, hf]
    exact ((hiff i (σ i)).mp (hver i hi)).symm

end AddCommGroup

end Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman
