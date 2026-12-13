/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import Cslib.Probability.PMF
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith

/-!
# Additive-Only BFV Homomorphic Hamming Distance and Label Release for Fuzzy Labeled PSI

Original algebraic and information-theoretic building blocks for BFV-based fuzzy labeled private
set intersection over Hamming-space templates `x, y : Fin n → Bool`, motivated by Uzun, Chung,
Kolesnikov, Boldyreva, and Lee ([UzunChungKolesnikovBoldyrevaLee2021], USENIX Security 2021) and
stacked on `CslibFrontier.Crypto.Computational.RLWE.BFV.Basic`:

1. **Constant-slot broadcast encoding** (`slotPoly`, `coeffs_slotPoly`, `castPoly_slotPoly`),
   building directly on `Cslib.Crypto.RLWE.BFV.trivialCt`, `PhaseRel`, and generalized
   `decrypt_correct_int` in `CslibFrontier.Crypto.Computational.RLWE.BFV.Basic`.
2. **Additive-only homomorphic Hamming distance** (`bfvHammingEval`, `hammingNoise`,
   `phaseRel_bfvHammingEval`, `abs_coeffs_hammingNoise_le`, `bfvHammingEval_correct`,
   `flpsiVerify`, `flpsiVerify_bfvHammingEval_iff`): given per-bit query ciphertexts encrypting
   `x_i ∈ {0, 1}`, the server evaluates `∑_i (if y_i then Enc(1) - ct_i else ct_i)` using only
   ciphertext additions/subtractions and noiseless trivial encryptions (zero ciphertext-ciphertext
   multiplications). Under the no-wrap guard `n < t` and `2 * (t * (n * B) + (q % t) * n) < q`,
   decryption recovers `hammingDist x y` exactly and `flpsiVerify` accepts iff
   `hammingDist x y ≤ θ`.
3. **Masked label release and decrypted-view server privacy** (`flpsiLabelCt`,
   `decrypt_flpsiLabelCt`, `flpsiServerLaw`, `flpsi_label_correct`,
   `flpsi_decryptedView_server_privacy`): the server emits
   `ct_{lbl,j} = r_j • (ct_D - Enc(j)) + Enc(lbl)` for `j ∈ {0, …, θ}` with independent masks
   `r_j ← PMF.uniformOfFintype (ZMod t)`. When `hammingDist x y = j ≤ θ`, ciphertext `j` decrypts
   to `slotPoly lbl`; when `θ < hammingDist x y`, `n < t`, and `t` is prime, the decrypted
   responses are jointly perfectly uniform over `ZMod t` and independent of `lbl`.
4. **Sharpness counterexamples** (`flpsi_unitMask_leaks`, `flpsi_zeroMask_releases_label`,
   `flpsi_composite_t_leaks`): unit-only masking `u ← (ZMod t)ˣ` never outputs `lbl` (so it is
   not uniform), a zero mask releases `lbl` regardless of `ct_D` and `j`, and every composite
   modulus `t ≥ 2` admits a nonzero offset `0 < a < t` whose masked output misses `lbl + 1` for
   all `r : ZMod t`.

## Scope

All BFV operations in this module are deterministic algebraic identities and worst-case `ℓ_∞`
noise bounds, while `flpsi_decryptedView_server_privacy` states perfect hiding for the client's
**decrypted** view (`BFV.decrypt t s`) rather than ciphertext-level circuit privacy. Because
`flpsiLabelCt` adds a noiseless trivial ciphertext without fresh `Enc(0)` re-randomization or
noise flooding, `flpsiServerLaw` is **not** ciphertext-private: whenever `r j = 0` (probability
`1 / t` per slot), `resp j` has `mask = 0` and exposes `lbl` directly, and for `r j ≠ 0` the
mask `(r j).val • ctD.mask` and scaled noise `(r j).val • hammingNoise y v` leak `y` and `r j`.
Adding re-randomization / noise flooding for ciphertext-level circuit privacy is tracked under
`#14000`. Primary paper PDFs were not locally inspected for internal theorem or section locators.

## Main definitions

* `Cslib.Crypto.Protocols.FuzzyLabeledPSI.slotPoly`: constant-slot broadcast polynomial in
  `Negacyclic R d`.
* `Cslib.Crypto.Protocols.FuzzyLabeledPSI.bfvHammingEval`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.hammingNoise`: additive-only homomorphic Hamming
  distance evaluator and its signed noise sum.
* `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsiVerify`: exact BFV threshold verification on slot
  `j₀`.
* `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsiLabelCt`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsiServerLaw`: server label-release ciphertext and
  randomized response law over `j ∈ {0, …, θ}`.

## Main results

* `Cslib.Crypto.Protocols.FuzzyLabeledPSI.bfvHammingEval_correct`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsiVerify_bfvHammingEval_iff`: exact Hamming distance
  recovery and threshold verification under `n < t`.
* `Cslib.Crypto.Protocols.FuzzyLabeledPSI.decrypt_flpsiLabelCt`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsi_label_correct`: exact label recovery on matches
  `hammingDist x y = j ≤ θ`.
* `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsi_decryptedView_server_privacy`: perfectly uniform
  decrypted server responses on non-matches `θ < hammingDist x y` for prime `t > n` (decrypted
  view only; ciphertext-level circuit privacy requires re-randomization/noise flooding).
* `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsi_unitMask_leaks`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsi_zeroMask_releases_label`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsi_composite_t_leaks`: sharpness of full uniform
  masking, nonzero randomness, and primality of `t`.

## References

Background references (primary paper PDFs were not locally inspected for internal theorem or
section locators):

* [E. Uzun, S. P. Chung, V. Kolesnikov, A. Boldyreva, and W. Lee, *Fuzzy Labeled Private Set
  Intersection with Applications to Private Real-Time Biometric
  Search*][UzunChungKolesnikovBoldyrevaLee2021], USENIX Security 2021.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
-/

public section

namespace Cslib.Crypto.Protocols.FuzzyLabeledPSI

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.BFV Cslib.Probability

/-! ### 1. Constant-Slot Broadcast Polynomials -/

/-- Broadcast `z` to every coefficient slot of `Negacyclic R d`. -/
@[expose] def slotPoly {R : Type*} {d : ℕ} (z : R) : Negacyclic R d :=
  Negacyclic.ofCoeffs fun _ => z

@[simp] theorem coeffs_slotPoly {R : Type*} {d : ℕ} (z : R) (i : Fin d) :
    (slotPoly z : Negacyclic R d).coeffs i = z := rfl

/-- Reducing a broadcast integer polynomial modulo `q` broadcasts `(z : ZMod q)`. -/
@[simp] theorem castPoly_slotPoly {d q : ℕ} (z : ℤ) :
    castPoly (q := q) (slotPoly z : Negacyclic ℤ d) = slotPoly (z : ZMod q) := by
  ext i
  simp [castPoly]

/-! ### 2. Additive-Only Homomorphic Hamming Distance -/

private theorem sum_xor_bit_eq_hammingDist {n : ℕ} (x y : Fin n → Bool) :
    (∑ i, if y i then 1 - ((x i).toNat : ℤ) else ((x i).toNat : ℤ)) = (hammingDist x y : ℤ) := by
  have hbit (a b : Bool) :
      (if b then 1 - (a.toNat : ℤ) else (a.toNat : ℤ)) = if a ≠ b then (1 : ℤ) else 0 := by
    cases a <;> cases b <;> rfl
  simp only [hbit, Finset.sum_boole, hammingDist]

/-- **Additive-only BFV homomorphic Hamming distance** against a plaintext template
`y : Fin n → Bool`: sums `if y i then Enc(1) - ct i else ct i` componentwise, evaluating
`∑_i (x_i + y_i - 2 x_i y_i)` with zero ciphertext-ciphertext multiplications. -/
@[expose] def bfvHammingEval (t : ℕ) {d q n : ℕ} (y : Fin n → Bool)
    (ct : Fin n → Ciphertext d q) : Ciphertext d q :=
  let term (i : Fin n) : Ciphertext d q :=
    if y i then trivialCt t (slotPoly 1) - ct i else ct i
  ⟨∑ i, (term i).mask, ∑ i, (term i).body⟩

/-- Signed noise sum `∑_i ±v_i` accumulated by `bfvHammingEval`. -/
@[expose] def hammingNoise {d n : ℕ} (y : Fin n → Bool) (v : Fin n → Negacyclic ℤ d) :
    Negacyclic ℤ d :=
  ∑ i, if y i then -v i else v i

/-- Phase invariant of `bfvHammingEval`: message `slotPoly (hammingDist x y)` and noise
`hammingNoise y v`. -/
theorem phaseRel_bfvHammingEval {d t q n : ℕ} {s : Negacyclic (ZMod q) d}
    (x y : Fin n → Bool) {ct : Fin n → Ciphertext d q} {v : Fin n → Negacyclic ℤ d}
    (hct : ∀ i, PhaseRel t s (ct i) (slotPoly ((x i).toNat : ℤ)) (v i)) :
    PhaseRel t s (bfvHammingEval t y ct) (slotPoly (hammingDist x y : ℤ)) (hammingNoise y v) := by
  let term (i : Fin n) : Ciphertext d q :=
    if y i then trivialCt t (slotPoly 1) - ct i else ct i
  let msg (i : Fin n) : Negacyclic ℤ d :=
    if y i then slotPoly 1 - slotPoly ((x i).toNat : ℤ) else slotPoly ((x i).toNat : ℤ)
  let err (i : Fin n) : Negacyclic ℤ d := if y i then -v i else v i
  have hterm : ∀ i, PhaseRel t s (term i) (msg i) (err i) := fun i => by
    by_cases hy : y i
    · simpa only [term, msg, err, hy, ↓reduceIte, zero_sub] using
        phaseRel_sub (phaseRel_trivialCt (t := t) (s := s) (slotPoly 1)) (hct i)
    · simpa only [term, msg, err, hy, Bool.false_eq_true, ↓reduceIte] using hct i
  have hmsg : (∑ i, msg i) = slotPoly (hammingDist x y : ℤ) := by
    ext j
    simp only [Negacyclic.coeffs_sum, Finset.sum_apply, coeffs_slotPoly,
      ← sum_xor_bit_eq_hammingDist x y]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [msg]
    split_ifs <;> simp
  unfold PhaseRel hammingNoise
  rw [← hmsg]
  change (∑ i, (term i).body) - (∑ i, (term i).mask) * s = _
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib, map_sum]
  exact Finset.sum_congr rfl fun i _ => hterm i

/-- Worst-case `ℓ_∞` noise bound `‖hammingNoise y v‖_∞ ≤ n * B` when each input ciphertext has
noise `‖v_i‖_∞ ≤ B`. -/
theorem abs_coeffs_hammingNoise_le {d n B : ℕ} (y : Fin n → Bool) {v : Fin n → Negacyclic ℤ d}
    (hv : ∀ i j, |(v i).coeffs j| ≤ B) (j : Fin d) :
    |(hammingNoise y v).coeffs j| ≤ (n * B : ℕ) := by
  simp only [hammingNoise, Negacyclic.coeffs_sum, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(if y i then -v i else v i).coeffs j|
      ≤ ∑ _i : Fin n, (B : ℤ) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp [hv i j]
    _ = (n * B : ℕ) := by simp

/-- **Exact BFV Hamming distance recovery**: with per-bit query ciphertexts of noise
`‖v_i‖_∞ ≤ B`, under the no-wrap guard `n < t` and `2 * (t * (n * B) + (q % t) * n) < q`,
decryption recovers `(hammingDist x y : ZMod t)` in every slot and its canonical lift in `ℕ` is
exactly `hammingDist x y`. -/
theorem bfvHammingEval_correct {d t q n B : ℕ} (s : Negacyclic (ZMod q) d) (x y : Fin n → Bool)
    (ct : Fin n → Ciphertext d q) (v : Fin n → Negacyclic ℤ d)
    (hct : ∀ i, PhaseRel t s (ct i) (slotPoly ((x i).toNat : ℤ)) (v i))
    (hv : ∀ i j, |(v i).coeffs j| ≤ B) (hnt : n < t)
    (hq : 2 * (t * (n * B) + (q % t) * n) < q) :
    decrypt t s (bfvHammingEval t y ct) = slotPoly (hammingDist x y : ZMod t) ∧
      ∀ j, ((decrypt t s (bfvHammingEval t y ct)).coeffs j).val = hammingDist x y := by
  have hHD : hammingDist x y ≤ n := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
  have hdec : decrypt t s (bfvHammingEval t y ct) = slotPoly (hammingDist x y : ZMod t) := by
    rw [decrypt_correct_int s _ _ _ (phaseRel_bfvHammingEval x y hct) fun j => ?_]
    · simp
    have hN := abs_coeffs_hammingNoise_le y hv j
    have hM : |(slotPoly (hammingDist x y : ℤ) : Negacyclic ℤ d).coeffs j| ≤ (n : ℤ) := by
      simp only [coeffs_slotPoly, Nat.abs_cast]
      exact_mod_cast hHD
    have hq' : (2 : ℤ) * ((t : ℤ) * ((n * B : ℕ) : ℤ) + ((q % t : ℕ) : ℤ) * n) < q := by
      exact_mod_cast hq
    have h1 := mul_le_mul_of_nonneg_left hN (Int.natCast_nonneg t)
    have h2 := mul_le_mul_of_nonneg_left hM (Int.natCast_nonneg (q % t))
    linarith
  refine ⟨hdec, fun j => ?_⟩
  rw [hdec, coeffs_slotPoly, ZMod.val_natCast, Nat.mod_eq_of_lt (hHD.trans_lt hnt)]

/-- Exact BFV post-verification: accept iff the decrypted distance in slot `j₀` is `≤ θ`. -/
@[expose] def flpsiVerify {t d : ℕ} (θ : ℕ) (dec : Negacyclic (ZMod t) d) (j₀ : Fin d) : Bool :=
  decide ((dec.coeffs j₀).val ≤ θ)

/-- Post-verification is exact: under the hypotheses of `bfvHammingEval_correct` (in particular
`n < t`), `flpsiVerify` accepts iff `hammingDist x y ≤ θ`. -/
theorem flpsiVerify_bfvHammingEval_iff {d t q n B θ : ℕ} (s : Negacyclic (ZMod q) d)
    (x y : Fin n → Bool) (ct : Fin n → Ciphertext d q) (v : Fin n → Negacyclic ℤ d)
    (hct : ∀ i, PhaseRel t s (ct i) (slotPoly ((x i).toNat : ℤ)) (v i))
    (hv : ∀ i j, |(v i).coeffs j| ≤ B) (hnt : n < t)
    (hq : 2 * (t * (n * B) + (q % t) * n) < q) (j₀ : Fin d) :
    flpsiVerify θ (decrypt t s (bfvHammingEval t y ct)) j₀ = true ↔ hammingDist x y ≤ θ := by
  rw [flpsiVerify, decide_eq_true_iff, (bfvHammingEval_correct s x y ct v hct hv hnt hq).2 j₀]

/-! ### 3. Label Release `ct_{lbl,j} = r_j • (ct_D - j) + lbl` and Server Privacy -/

/-- Server label-release ciphertext `(r.val : ZMod q) • (ctD - Enc(j)) + Enc(lbl)`, using the
canonical unsigned lift `r.val` for plaintext scalar multiplication. -/
@[expose] def flpsiLabelCt (t : ℕ) {d q : ℕ} (ctD : Ciphertext d q) (r : ZMod t) (j : ℕ)
    (lbl : ZMod t) : Ciphertext d q :=
  ((r.val : ℤ) : ZMod q) • (ctD - trivialCt t (slotPoly (j : ℤ))) +
    trivialCt t (slotPoly (lbl.val : ℤ))

private theorem abs_label_msg_le {t D n j θ rv lv : ℕ} (hr : rv < t) (hl : lv < t)
    (hDn : D ≤ n) (hjθ : j ≤ θ) :
    |(rv : ℤ) * ((D : ℤ) - j) + lv| ≤ ((t - 1 : ℕ) : ℤ) * ((max (n + 1) θ : ℕ) : ℤ) := by
  have ht1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  have hr' : (rv : ℤ) ≤ (t : ℤ) - 1 := by omega
  have hl' : (lv : ℤ) ≤ (t : ℤ) - 1 := by omega
  have hD' : (D : ℤ) ≤ n := by exact_mod_cast hDn
  have hj' : (j : ℤ) ≤ θ := by exact_mod_cast hjθ
  have hmn : (n : ℤ) + 1 ≤ ((max (n + 1) θ : ℕ) : ℤ) := by exact_mod_cast le_max_left (n + 1) θ
  have hmθ : (θ : ℤ) ≤ ((max (n + 1) θ : ℕ) : ℤ) := by exact_mod_cast le_max_right (n + 1) θ
  have h0 : (0 : ℤ) ≤ rv := Int.natCast_nonneg _
  have ht0 : (0 : ℤ) ≤ (t : ℤ) - 1 := by omega
  rw [ht1, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hj' h0,
      mul_le_mul_of_nonneg_right hr' (Int.natCast_nonneg θ),
      mul_le_mul_of_nonneg_left hmθ ht0, mul_nonneg h0 (Int.natCast_nonneg D),
      Int.natCast_nonneg lv]
  · nlinarith [mul_le_mul_of_nonneg_left hD' h0,
      mul_le_mul_of_nonneg_right hr' (Int.natCast_nonneg n),
      mul_le_mul_of_nonneg_left hmn ht0, mul_nonneg h0 (Int.natCast_nonneg j)]

/-- Decryption of `flpsiLabelCt` on a distance ciphertext `ctD` with phase message `slotPoly D`
(`D ≤ n`) and noise `‖V‖_∞ ≤ C`, for `j ≤ θ`: recovers `slotPoly (r * (D - j) + lbl)` under
`2 * (t * ((t - 1) * C) + (q % t) * ((t - 1) * max (n + 1) θ)) < q`. -/
theorem decrypt_flpsiLabelCt {d t q D n j θ C : ℕ} [NeZero t] {s : Negacyclic (ZMod q) d}
    {ctD : Ciphertext d q} {V : Negacyclic ℤ d}
    (hD : PhaseRel t s ctD (slotPoly (D : ℤ)) V) (hV : ∀ i, |V.coeffs i| ≤ C)
    (hDn : D ≤ n) (hjθ : j ≤ θ)
    (hq : 2 * (t * ((t - 1) * C) + (q % t) * ((t - 1) * max (n + 1) θ)) < q)
    (r lbl : ZMod t) :
    decrypt t s (flpsiLabelCt t ctD r j lbl) = slotPoly (r * ((D : ZMod t) - j) + lbl) := by
  have hrel := phaseRel_add
    (phaseRel_smul (r.val : ℤ) (phaseRel_sub hD (phaseRel_trivialCt (slotPoly (j : ℤ)))))
    (phaseRel_trivialCt (t := t) (s := s) (slotPoly (lbl.val : ℤ)))
  rw [flpsiLabelCt, decrypt_correct_int s _ _ _ hrel fun i => ?_]
  · ext i
    simp only [coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
      Negacyclic.coeffs_sub, coeffs_slotPoly, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    push_cast
    simp
  have hr := ZMod.val_lt r
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Negacyclic.coeffs_sub,
    coeffs_slotPoly, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_zero, add_zero]
  have hV' : |(r.val : ℤ) * V.coeffs i| ≤ ((t - 1 : ℕ) : ℤ) * C := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by omega) (hV i) (abs_nonneg _) (Int.natCast_nonneg _)
  have hM' := abs_label_msg_le hr (ZMod.val_lt lbl) hDn hjθ
  have hq' : (2 : ℤ) * (t * (((t - 1 : ℕ) : ℤ) * C) +
      ((q % t : ℕ) : ℤ) * (((t - 1 : ℕ) : ℤ) * ((max (n + 1) θ : ℕ) : ℤ))) < q := by
    exact_mod_cast hq
  have h1 := mul_le_mul_of_nonneg_left hV' (Int.natCast_nonneg t)
  have h2 := mul_le_mul_of_nonneg_left hM' (Int.natCast_nonneg (q % t))
  linarith

/-- **FLPSI server response law**: given query ciphertexts `ct`, the server evaluates
`ct_d = bfvHammingEval t y ct` and emits `flpsiLabelCt t ct_d (r j) j lbl` for every
`j ∈ {0, …, θ}` using independent uniform masks `r ← PMF.uniformOfFintype (Fin (θ + 1) → ZMod t)`.
-/
@[expose] noncomputable def flpsiServerLaw (t θ : ℕ) [NeZero t] {d q n : ℕ} (y : Fin n → Bool)
    (ct : Fin n → Ciphertext d q) (lbl : ZMod t) : PMF (Fin (θ + 1) → Ciphertext d q) :=
  (PMF.uniformOfFintype (Fin (θ + 1) → ZMod t)).map fun r j =>
    flpsiLabelCt t (bfvHammingEval t y ct) (r j) j lbl

/-- **Label recovery on matches**: if `hammingDist x y = j ≤ θ`, then in every execution in the
support of `flpsiServerLaw`, the `j`-th label ciphertext decrypts to `slotPoly lbl`. -/
theorem flpsi_label_correct {d t q n θ B : ℕ} [NeZero t] (s : Negacyclic (ZMod q) d)
    (x y : Fin n → Bool) (ct : Fin n → Ciphertext d q) (v : Fin n → Negacyclic ℤ d)
    (hct : ∀ i, PhaseRel t s (ct i) (slotPoly ((x i).toNat : ℤ)) (v i))
    (hv : ∀ i j, |(v i).coeffs j| ≤ B)
    (hq : 2 * (t * ((t - 1) * (n * B)) + (q % t) * ((t - 1) * max (n + 1) θ)) < q)
    (lbl : ZMod t) (j : Fin (θ + 1)) (hj : hammingDist x y = j) :
    ∀ resp ∈ (flpsiServerLaw t θ y ct lbl).support, decrypt t s (resp j) = slotPoly lbl := by
  intro resp hresp
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hresp
  have hHD : hammingDist x y ≤ n := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
  rw [decrypt_flpsiLabelCt (phaseRel_bfvHammingEval x y hct)
    (abs_coeffs_hammingNoise_le y hv) hHD (Nat.lt_succ_iff.mp j.isLt) hq, hj, sub_self, mul_zero,
    zero_add]

private theorem natCast_sub_natCast_ne_zero {t D j : ℕ} (hD : D < t) (hj : j < t) (hne : D ≠ j) :
    ((D : ZMod t) - (j : ZMod t)) ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hD, Nat.mod_eq_of_lt hj] at h
  exact hne h

/-- **Decrypted-view server privacy on non-matches**: if `θ < hammingDist x y`, under the no-wrap
guard `n < t` and prime `t`, the decryptions of all label ciphertexts `(resp j)_{j ≤ θ}` are
jointly perfectly uniform over `Fin (θ + 1) → ZMod t` (embedded via `slotPoly`) and independent of
`lbl`. Note that this holds for the client's **decrypted** view only: `flpsiServerLaw` does not
re-randomize or flood noise in `flpsiLabelCt`, so `r j = 0` yields `mask = 0` exposing `lbl` at
the ciphertext level (and `r j ≠ 0` exposes `(r j).val • ctD.mask` and scaled noise). -/
theorem flpsi_decryptedView_server_privacy {d t q n θ B : ℕ} [Fact t.Prime]
    (s : Negacyclic (ZMod q) d)
    (x y : Fin n → Bool) (ct : Fin n → Ciphertext d q) (v : Fin n → Negacyclic ℤ d)
    (hct : ∀ i, PhaseRel t s (ct i) (slotPoly ((x i).toNat : ℤ)) (v i))
    (hv : ∀ i j, |(v i).coeffs j| ≤ B) (hnt : n < t)
    (hq : 2 * (t * ((t - 1) * (n * B)) + (q % t) * ((t - 1) * max (n + 1) θ)) < q)
    (lbl : ZMod t) (hfar : θ < hammingDist x y) :
    (flpsiServerLaw t θ y ct lbl).map (fun resp j => decrypt t s (resp j)) =
      (PMF.uniformOfFintype (Fin (θ + 1) → ZMod t)).map fun u j => slotPoly (u j) := by
  have hHD : hammingDist x y ≤ n := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
  have ha : ∀ j : Fin (θ + 1), ((hammingDist x y : ZMod t) - ((j : ℕ) : ZMod t)) ≠ 0 :=
    fun j => natCast_sub_natCast_ne_zero (hHD.trans_lt hnt) (by omega) (by omega)
  let e : (Fin (θ + 1) → ZMod t) ≃ (Fin (θ + 1) → ZMod t) :=
    Equiv.piCongrRight fun j => (Equiv.mulRight₀ _ (ha j)).trans (Equiv.addRight lbl)
  rw [flpsiServerLaw, PMF.map_comp]
  change (PMF.uniformOfFintype (Fin (θ + 1) → ZMod t)).map _ = _
  relabel_uniform e with r
  funext j
  exact decrypt_flpsiLabelCt (phaseRel_bfvHammingEval x y hct)
    (abs_coeffs_hammingNoise_le y hv) hHD (Nat.lt_succ_iff.mp j.isLt) hq (r j) lbl

/-! ### 4. Sharpness of Uniform Masking, Randomness, and Primality -/

open scoped ENNReal in
/-- **Unit-only masks leak**: for any nonzero unit `a : ZMod t` (e.g. any `a ≠ 0` when `t` is
prime), masking with `u ← (ZMod t)ˣ` never outputs `lbl` (`Pr[u * a + lbl = lbl] = 0`), whereas
the full uniform mask `r ← ZMod t` outputs `lbl` with probability `1 / t`. -/
theorem flpsi_unitMask_leaks {t : ℕ} [NeZero t] {a : ZMod t} (ha : IsUnit a) (hne : a ≠ 0)
    (lbl : ZMod t) :
    (PMF.uniformOfFintype ((ZMod t)ˣ)).map (fun u : (ZMod t)ˣ => (u : ZMod t) * a + lbl) lbl = 0 ∧
      (PMF.uniformOfFintype (ZMod t)).map (fun r => r * a + lbl) lbl = (t : ℝ≥0∞)⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [PMF.apply_eq_zero_iff, PMF.support_map]
    rintro ⟨u, -, hu⟩
    have h0 : (u : ZMod t) * a = 0 := by simpa using hu
    exact hne (u.isUnit.mul_right_eq_zero.mp h0)
  · obtain ⟨ua, rfl⟩ := ha
    let e : ZMod t ≃ ZMod t :=
      { toFun := fun r => r * (ua : ZMod t) + lbl
        invFun := fun y => (y - lbl) * (ua⁻¹ : ZMod t)
        left_inv := fun r => by simp [mul_assoc]
        right_inv := fun y => by simp [mul_assoc] }
    rw [show (fun r : ZMod t => r * (ua : ZMod t) + lbl) = e from rfl,
      PMF.uniformOfFintype_map_equiv, PMF.uniformOfFintype_apply, ZMod.card]

/-- **A zero mask releases the label unconditionally**: with `r = 0`, `flpsiLabelCt t ctD 0 j lbl`
decrypts to `slotPoly lbl` for any ciphertext `ctD` and any threshold index `j` (independent of
distance or ciphertext noise), requiring only `2 * ((q % t) * (t - 1)) < q`. -/
theorem flpsi_zeroMask_releases_label {d t q : ℕ} [NeZero t] (s : Negacyclic (ZMod q) d)
    (ctD : Ciphertext d q) (j : ℕ) (lbl : ZMod t) (hq : 2 * ((q % t) * (t - 1)) < q) :
    decrypt t s (flpsiLabelCt t ctD 0 j lbl) = slotPoly lbl :=
  decrypt_correct_of_nat_bound (B := 0) s _ (slotPoly lbl) 0
    (by simp [flpsiLabelCt, trivialCt, Ciphertext.phase, plainLift, slotPoly])
    (fun _ => by simp) (by simpa using hq)

/-- **Composite `t` leaks**: for every composite modulus `t ≥ 2`, there is a nonzero distance
offset `0 < a < t` (`(a : ZMod t) ≠ 0`) such that for every label `lbl : ZMod t` and every mask
`r : ZMod t`, the masked residue `r * a + lbl` never equals `lbl + 1` (violating uniform hiding).
-/
theorem flpsi_composite_t_leaks {t : ℕ} (ht : 2 ≤ t) (hcomp : ¬ t.Prime) :
    ∃ a : ℕ, 0 < a ∧ a < t ∧ (a : ZMod t) ≠ 0 ∧
      ∀ lbl r : ZMod t, r * (a : ZMod t) + lbl ≠ lbl + 1 := by
  obtain ⟨a, hadvd, ha2, halt⟩ := Nat.exists_dvd_of_not_prime2 ht hcomp
  refine ⟨a, by omega, halt, ?_, fun lbl r h => ?_⟩
  · intro h0
    have hdvd : t ∣ a := (ZMod.natCast_eq_zero_iff a t).mp h0
    exact (Nat.le_of_dvd (by omega) hdvd).not_gt halt
  · have hmul' : r * (a : ZMod t) = 1 := add_right_cancel (h.trans (add_comm lbl 1))
    have hunit : IsUnit (a : ZMod t) :=
      ⟨⟨(a : ZMod t), r, (mul_comm (a : ZMod t) r).trans hmul', hmul'⟩, rfl⟩
    have hcop : Nat.Coprime a t := (ZMod.isUnit_iff_coprime a t).mp hunit
    have h1 : a ∣ 1 := by
      have hg := hcop.gcd_eq_one
      rw [Nat.gcd_eq_left hadvd] at hg
      exact hg ▸ dvd_rfl
    have ha1 : a ≤ 1 := Nat.le_of_dvd Nat.one_pos h1
    omega

/-! ### 5. Concrete Non-Vacuity Witness -/

/- Concrete witness on `d = 2, n = 8, θ = 1, t = 11, q = 4096, B = 1` with fresh `BFV.encrypt`
query ciphertexts for a non-zero template `x` (`(x i, y₃ i)` hits all four bit pairs), checking
exact Hamming distance recovery, threshold verification, label recovery at `d_H(x, y₁) = 1`,
decrypted-view uniform label hiding at `d_H(x, y₃) = 3`, and composite-`t` leakage at `t = 4`. -/
private example :
    let x : Fin 8 → Bool := fun i => decide (i.val < 2)
    let y₁ : Fin 8 → Bool := fun i => decide (i.val < 1)
    let y₃ : Fin 8 → Bool := fun i => decide (1 ≤ i.val ∧ i.val < 4)
    let s : Negacyclic (ZMod 4096) 2 := slotPoly 1
    let ct : Fin 8 → Ciphertext 2 4096 := fun i =>
      encrypt 11 s (slotPoly (i.val : ZMod 4096)) (slotPoly 1) (slotPoly ((x i).toNat : ZMod 11))
    hammingDist x y₁ = 1 ∧ hammingDist x y₃ = 3 ∧
      flpsiVerify 1 (decrypt 11 s (bfvHammingEval 11 y₁ ct)) 0 = true ∧
      flpsiVerify 1 (decrypt 11 s (bfvHammingEval 11 y₃ ct)) 0 = false ∧
      (∀ lbl : ZMod 11,
        (∀ resp ∈ (flpsiServerLaw 11 1 y₁ ct lbl).support,
          decrypt 11 s (resp 1) = slotPoly lbl) ∧
        (flpsiServerLaw 11 1 y₃ ct lbl).map (fun resp j => decrypt 11 s (resp j)) =
          (PMF.uniformOfFintype (Fin 2 → ZMod 11)).map fun u j => slotPoly (u j)) ∧
      (∃ a : ℕ, 0 < a ∧ a < 4 ∧ (a : ZMod 4) ≠ 0 ∧
        ∀ lbl r : ZMod 4, r * (a : ZMod 4) + lbl ≠ lbl + 1) := by
  intro x y₁ y₃ s ct
  have h1 : hammingDist x y₁ = 1 := by decide
  have h3 : hammingDist x y₃ = 3 := by decide
  have hct : ∀ i, PhaseRel 11 s (ct i) (slotPoly ((x i).toNat : ℤ)) (slotPoly 1) := fun i => by
    have hlift : plainLift (slotPoly ((x i).toNat : ZMod 11) : Negacyclic (ZMod 11) 2) =
        slotPoly ((x i).toNat : ℤ) := by
      ext j
      cases x i <;> rfl
    simpa only [PhaseRel, ct, hlift] using
      phase_encrypt 11 s (slotPoly (i.val : ZMod 4096)) (slotPoly 1)
        (slotPoly ((x i).toNat : ZMod 11))
  have hv : ∀ (i : Fin 8) (j : Fin 2), |(slotPoly (1 : ℤ) : Negacyclic ℤ 2).coeffs j| ≤ (1 : ℕ) :=
    fun _ _ => by simp [slotPoly]
  have hqH : 2 * (11 * (8 * 1) + (4096 % 11) * 8) < 4096 := by decide
  have hqL : 2 * (11 * ((11 - 1) * (8 * 1)) + (4096 % 11) * ((11 - 1) * max (8 + 1) 1)) < 4096 := by
    decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨h1, h3, ?_, ?_, fun lbl => ⟨?_, ?_⟩, flpsi_composite_t_leaks (by decide) (by decide)⟩
  · exact (flpsiVerify_bfvHammingEval_iff s x y₁ ct _ hct hv (by decide) hqH 0).2 (by omega)
  · rw [← Bool.not_eq_true, flpsiVerify_bfvHammingEval_iff s x y₃ ct _ hct hv (by decide) hqH 0]
    omega
  · exact flpsi_label_correct s x y₁ ct _ hct hv hqL lbl 1 h1
  · exact flpsi_decryptedView_server_privacy s x y₃ ct _ hct hv (by decide) hqL lbl (by omega)

end Cslib.Crypto.Protocols.FuzzyLabeledPSI
