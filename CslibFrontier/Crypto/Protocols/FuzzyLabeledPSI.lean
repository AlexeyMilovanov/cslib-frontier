/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Protocols.FuzzyLabeledPSI.Basic
public import CslibFrontier.Probability.LocalitySensitiveHash

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.LocalitySensitiveHash.BitSampling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith

/-!
# FLPSI: LSH Bucketing, Execution Laws, and Single-Coordinate Query Privacy

Original LSH bit-sampling bucketing, unified execution laws, and single-coordinate client query
confidentiality for BFV-based fuzzy labeled private set intersection over Hamming-space templates
`x, y : Fin n → Bool`, motivated by Uzun, Chung, Kolesnikov, Boldyreva, and Lee
([UzunChungKolesnikovBoldyrevaLee2021], USENIX Security 2021) and stacked on
`CslibFrontier.Crypto.Protocols.FuzzyLabeledPSI.Basic`,
`CslibFrontier.Crypto.Computational.RLWE.BFV`, and
`CslibFrontier.Probability.LocalitySensitiveHash`:

1. **LSH bit-sampling projection tables, FNMR, and FMR** (`projSeedLaw`, `projHash`,
   `projCollisionProb_eq`, `flpsiFNMR`, `flpsiFNMR_eq`, `flpsi_fnmr_le`,
   `flpsi_fmr_candidate_le`, `flpsi_postVerify_fmr_zero`): one `k`-bit projection table collides
   with probability `(1 - d_H / n) ^ k`; `L` tables yield
   `FNMR = (1 - (1 - d_H / n) ^ k) ^ L ≤ (1 - (1 - θ / n) ^ k) ^ L ≤ exp (-L * (1 - θ / n) ^ k)`;
   items at distance `≥ r` enter a table with probability `≤ (1 - r / n) ^ k` and any of `L`
   tables with probability `≤ L * (1 - r / n) ^ k`; after exact BFV verification (`flpsiVerify`),
   the post-verification false-match rate for `θ < hammingDist x y` is `0`.
2. **Unified query/execution laws, decrypted-view server privacy, and single-coordinate query
   privacy** (`flpsiBitMsg`, `Query`, `Execution`, `DecryptedView`, `Execution.decryptedView`,
   `flpsiQueryLaw`, `flpsiExecLaw`, `flpsiQueryLaw_support`, `flpsiExecLaw_label_correct`,
   `flpsiExecLaw_decryptedView_server_privacy`, `flpsiQueryLaw_map_coord`,
   `queryCoord_oneTime_advantage_le`, `queryCoord_oneTime_indistinguishable_of_moduleLWEWith`,
   `queryCoord_oneTime_indistinguishable_of_moduleLWE`): couples honest BFV query sampling with
   `flpsiServerLaw` into `flpsiExecLaw`, proving execution-level label recovery on matches, perfect
   decrypted-view server privacy on non-matches, exact equality between the `i`-th query coordinate
   marginal and `BFV.ciphertextLaw`, and single-coordinate fixed-two-template symmetric
   eavesdropping indistinguishability from rank-1 `DecisionModuleLWEWith` / `DecisionModuleLWE`.

## Scope

* Original formalization motivated by [UzunChungKolesnikovBoldyrevaLee2021]; primary paper PDFs
  were not locally inspected for internal theorem or section locators.
* Client confidentiality (`queryCoord_oneTime_*`) proves **single-coordinate,
  fixed-two-template symmetric eavesdropping indistinguishability** against uniform strict-PPT
  word distinguishers (matching `BFV.oneTime_indistinguishable_of_moduleLWEWith`), not joint
  multi-ciphertext IND-CPA under a shared secret key (multi-sample `ModuleLWE` joint query
  privacy and ciphertext-level circuit privacy / noise flooding remain open under `#14000`).

## Main definitions

* `Cslib.Crypto.Protocols.FuzzyLabeledPSI.projSeedLaw`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.projHash`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsiFNMR`: `k`-bit projection LSH tables and false
  non-match rate over `L` independent tables.
* `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsiBitMsg`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.Query`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.Execution`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.DecryptedView`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.Execution.decryptedView`: bit-encoding plaintext and
  structured protocol transcript/view records.
* `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsiQueryLaw`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsiExecLaw`: client BFV query distribution and
  composed client-server protocol execution law.

## Main results

* `Cslib.Crypto.Protocols.FuzzyLabeledPSI.projCollisionProb_eq`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsiFNMR_eq`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsi_fnmr_le`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsi_fmr_candidate_le`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsi_postVerify_fmr_zero`: LSH collision probability,
  FNMR/FMR bounds, and zero post-verification FMR.
* `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsiQueryLaw_support`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsiExecLaw_label_correct`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsiExecLaw_decryptedView_server_privacy`:
  query support noise invariant, execution-level label recovery, and decrypted-view server privacy
  (decrypted view only; ciphertext-level circuit privacy requires re-randomization / noise
  flooding).
* `Cslib.Crypto.Protocols.FuzzyLabeledPSI.flpsiQueryLaw_map_coord`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.queryCoord_oneTime_advantage_le`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.queryCoord_oneTime_indistinguishable_of_moduleLWEWith`,
  `Cslib.Crypto.Protocols.FuzzyLabeledPSI.queryCoord_oneTime_indistinguishable_of_moduleLWE`:
  coordinate-marginal characterization and concrete/asymptotic single-coordinate query privacy from
  rank-1 Module-LWE.

## References

Background references (primary paper PDFs were not locally inspected for internal theorem or
section locators):

* [E. Uzun, S. P. Chung, V. Kolesnikov, A. Boldyreva, and W. Lee, *Fuzzy Labeled Private Set
  Intersection with Applications to Private Real-Time Biometric
  Search*][UzunChungKolesnikovBoldyrevaLee2021], USENIX Security 2021.
* [P. Indyk and R. Motwani, *Approximate Nearest Neighbors: Towards Removing the Curse of
  Dimensionality*][IndykMotwani1998], STOC 1998.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
-/

public section

namespace Cslib.Crypto.Protocols.FuzzyLabeledPSI

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.BFV Cslib.Probability
open Turing.MultiTapeTM

/-! ### 1. LSH Bit-Sampling Projection Tables, FNMR, and FMR -/

/-- Seed law of one `k`-bit projection table: `k` independent uniform coordinates of `Fin n`. -/
noncomputable abbrev projSeedLaw (n k : ℕ) [NeZero n] : PMF (Fin k → Fin n) :=
  PMF.iid (PMF.uniformOfFintype (Fin n)) k

/-- The `k`-bit projection (bucket key) `x ↦ (x_{σ_1}, …, x_{σ_k})` of one table. -/
abbrev projHash (n k : ℕ) : (Fin k → Fin n) → (Fin n → Bool) → Fin k → Bool :=
  andHash (fun i (z : Fin n → Bool) => z i) k

/-- One `k`-bit projection table puts `x` and `y` in the same bucket with probability exactly
`(1 - hammingDist x y / n) ^ k`. -/
theorem projCollisionProb_eq {n : ℕ} [NeZero n] (k : ℕ) (x y : Fin n → Bool) :
    collisionProb (projSeedLaw n k) (projHash n k) x y =
      (1 - (hammingDist x y : ℝ) / n) ^ k := by
  rw [collisionProb_andHash, collisionProb_bitSampling, Fintype.card_fin]

/-- False non-match rate of `L` independent `k`-bit projection tables: the probability that no
table puts `x` and `y` in a common bucket. -/
@[expose] noncomputable def flpsiFNMR (n k L : ℕ) [NeZero n] (x y : Fin n → Bool) : ℝ :=
  1 - orCollisionProb (projSeedLaw n k) (projHash n k) L x y

/-- Exact FNMR: `flpsiFNMR n k L x y = (1 - (1 - hammingDist x y / n) ^ k) ^ L`. -/
theorem flpsiFNMR_eq {n : ℕ} [NeZero n] (k L : ℕ) (x y : Fin n → Bool) :
    flpsiFNMR n k L x y = (1 - (1 - (hammingDist x y : ℝ) / n) ^ k) ^ L := by
  rw [flpsiFNMR, orCollisionProb_eq, projCollisionProb_eq]
  ring

private theorem hammingDist_div_le_one {n : ℕ} [NeZero n] (x y : Fin n → Bool) :
    (hammingDist x y : ℝ) / n ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [div_le_one hn]
  exact_mod_cast (hammingDist_le_card_fintype (x := x) (y := y)).trans (Fintype.card_fin n).le

/-- **FNMR upper bound**: for a genuine match `hammingDist x y ≤ θ ≤ n`,
`flpsiFNMR n k L x y ≤ (1 - (1 - θ / n) ^ k) ^ L ≤ exp (-L * (1 - θ / n) ^ k)`. -/
theorem flpsi_fnmr_le {n θ : ℕ} [NeZero n] (k L : ℕ) (x y : Fin n → Bool) (hθn : θ ≤ n)
    (hgen : hammingDist x y ≤ θ) :
    flpsiFNMR n k L x y ≤ (1 - (1 - (θ : ℝ) / n) ^ k) ^ L ∧
      (1 - (1 - (θ : ℝ) / n) ^ k) ^ L ≤ Real.exp (-(L : ℝ) * (1 - (θ : ℝ) / n) ^ k) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hθ1 : (θ : ℝ) / n ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hθn)
  have hle : (hammingDist x y : ℝ) / n ≤ (θ : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hgen) hn.le
  have hp0 : 0 ≤ 1 - (θ : ℝ) / n := by linarith
  have hpk : (1 - (θ : ℝ) / n) ^ k ≤ (1 - (hammingDist x y : ℝ) / n) ^ k :=
    pow_le_pow_left₀ hp0 (by linarith) k
  have hx1 : (1 - (hammingDist x y : ℝ) / n) ^ k ≤ 1 :=
    pow_le_one₀ (by linarith [hammingDist_div_le_one x y])
      (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (hammingDist x y)) hn.le])
  refine ⟨?_, ?_⟩
  · rw [flpsiFNMR_eq]
    exact pow_le_pow_left₀ (by linarith) (by linarith) L
  · calc (1 - (1 - (θ : ℝ) / n) ^ k) ^ L
        ≤ Real.exp (-(1 - (θ : ℝ) / n) ^ k) ^ L :=
          pow_le_pow_left₀ (sub_nonneg.2 (pow_le_one₀ hp0
            (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) θ) hn.le])))
            (Real.one_sub_le_exp_neg _) L
      _ = Real.exp (-(L : ℝ) * (1 - (θ : ℝ) / n) ^ k) := by
          rw [← Real.exp_natCast_mul]
          ring_nf

/-- **Candidate FMR upper bound**: any far item with `r ≤ hammingDist x y` (e.g. `r = c * θ`)
enters a given table's bucket with probability `≤ (1 - r / n) ^ k`, and some bucket among `L`
tables with probability `≤ L * (1 - r / n) ^ k`. -/
theorem flpsi_fmr_candidate_le {n : ℕ} [NeZero n] (k L : ℕ) (x y : Fin n → Bool) {r : ℝ}
    (hfar : r ≤ hammingDist x y) :
    collisionProb (projSeedLaw n k) (projHash n k) x y ≤ (1 - r / n) ^ k ∧
      orCollisionProb (projSeedLaw n k) (projHash n k) L x y ≤ L * (1 - r / n) ^ k := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hp0 : 0 ≤ 1 - (hammingDist x y : ℝ) / n := by linarith [hammingDist_div_le_one x y]
  have hp1 : 1 - (hammingDist x y : ℝ) / n ≤ 1 := by
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (hammingDist x y)) hn.le]
  have hle : 1 - (hammingDist x y : ℝ) / n ≤ 1 - r / n := by
    linarith [div_le_div_of_nonneg_right hfar hn.le]
  have hpow : (1 - (hammingDist x y : ℝ) / n) ^ k ≤ (1 - r / n) ^ k :=
    pow_le_pow_left₀ hp0 hle k
  refine ⟨by rwa [projCollisionProb_eq], ?_⟩
  rw [orCollisionProb_andHash, collisionProb_bitSampling, Fintype.card_fin]
  exact (sCurve_le hp0 le_rfl hp1).trans
    (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg L))

/-- **Zero post-verification FMR**: after exact BFV threshold verification (`flpsiVerify`), any
far item (`θ < hammingDist x y`) is accepted with probability `0` over the `L` LSH tables. -/
theorem flpsi_postVerify_fmr_zero {d t q n B θ : ℕ} [NeZero n] (k L : ℕ)
    (s : Negacyclic (ZMod q) d) (x y : Fin n → Bool) (ct : Fin n → Ciphertext d q)
    (v : Fin n → Negacyclic ℤ d)
    (hct : ∀ i, PhaseRel t s (ct i) (slotPoly ((x i).toNat : ℤ)) (v i))
    (hv : ∀ i j, |(v i).coeffs j| ≤ B) (hnt : n < t)
    (hq : 2 * (t * (n * B) + (q % t) * n) < q) (j₀ : Fin d) (hfar : θ < hammingDist x y) :
    ((PMF.iid (projSeedLaw n k) L).toOuterMeasure
      {σ | (∃ l, projHash n k (σ l) x = projHash n k (σ l) y) ∧
        flpsiVerify θ (decrypt t s (bfvHammingEval t y ct)) j₀ = true}).toReal = 0 := by
  have hrej : flpsiVerify θ (decrypt t s (bfvHammingEval t y ct)) j₀ = false := by
    rw [← Bool.not_eq_true, flpsiVerify_bfvHammingEval_iff s x y ct v hct hv hnt hq j₀]
    omega
  simp [hrej]

/-! ### 2. Unified Query/Execution Laws, Server Privacy, and Single-Coordinate Query Privacy -/

/-- BFV plaintext of a query bit `b`, broadcast as `0/1` to every slot. -/
@[expose] def flpsiBitMsg (t d : ℕ) (b : Bool) : Negacyclic (ZMod t) d :=
  slotPoly (b.toNat : ZMod t)

/-- Client query output pairing the BFV secret key with the `n` per-bit query ciphertexts. -/
structure Query (d q n : ℕ) where
  /-- Client's BFV secret key `s`. -/
  secret : Negacyclic (ZMod q) d
  /-- Per-coordinate BFV query ciphertexts encrypting `x_i ∈ {0, 1}`. -/
  ciphertexts : Fin n → Ciphertext d q

/-- Full client-server FLPSI execution transcript. -/
structure Execution (d q n θ : ℕ) where
  /-- Client's BFV secret key `s`. -/
  secret : Negacyclic (ZMod q) d
  /-- Client's per-bit query ciphertexts. -/
  query : Fin n → Ciphertext d q
  /-- Server's masked label-release ciphertexts for `j ∈ {0, …, θ}`. -/
  response : Fin (θ + 1) → Ciphertext d q

/-- Client's decrypted view of an FLPSI execution: secret key, query ciphertexts, and decrypted
server responses. -/
structure DecryptedView (d q t n θ : ℕ) where
  /-- Client's BFV secret key `s`. -/
  secret : Negacyclic (ZMod q) d
  /-- Client's per-bit query ciphertexts. -/
  query : Fin n → Ciphertext d q
  /-- Decrypted server label responses for `j ∈ {0, …, θ}`. -/
  decrypted : Fin (θ + 1) → Negacyclic (ZMod t) d

/-- Extract the client's decrypted view from an `Execution` transcript. -/
@[expose] def Execution.decryptedView (t : ℕ) {d q n θ : ℕ} (ω : Execution d q n θ) :
    DecryptedView d q t n θ where
  secret := ω.secret
  query := ω.query
  decrypted := fun j => decrypt t ω.secret (ω.response j)

private theorem phaseRel_flpsiBitMsg {d t q : ℕ} (s a e : Negacyclic (ZMod q) d) (b : Bool) :
    PhaseRel t s ⟨a, a * s + e + scalePlain (q := q) (flpsiBitMsg t d b)⟩
      (slotPoly (b.toNat : ℤ)) (centerLiftPoly e) := by
  have he := castPoly_centerLiftPoly e
  unfold PhaseRel Ciphertext.phase scalePlain
  rw [map_add, he]
  ext i
  simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
    coeffs_mapPoly, Int.coe_castRingHom, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_mul, Int.cast_natCast]
  have hsc : (delta q t : ZMod q) * ((plainLift (flpsiBitMsg t d b)).coeffs i : ZMod q) =
      (delta q t : ZMod q) * (((slotPoly (b.toNat : ℤ)).coeffs i : ℤ) : ZMod q) := by
    match t with
    | 0 => simp [delta]
    | 1 => simp [delta]
    | t + 2 =>
      have : Fact (1 < t + 2) := ⟨by omega⟩
      cases b <;> simp [flpsiBitMsg, slotPoly, ZMod.val_one]
  rw [hsc]
  ring

/-- **Client query law**: sample shared secret `s ← S`, independent uniform masks `a_i`, and
independent errors `e_i ← E`, returning `⟨s, fun i => ⟨a i, a i * s + e i + Δ • x_i⟩⟩`. -/
@[expose] noncomputable def flpsiQueryLaw (t : ℕ) {d q n : ℕ} [NeZero q]
    (S E : PMF (Negacyclic (ZMod q) d)) (x : Fin n → Bool) : PMF (Query d q n) :=
  S.bind fun s => (PMF.iid (PMF.uniformOfFintype (Negacyclic (ZMod q) d)) n).bind fun a =>
    (PMF.iid E n).bind fun e =>
      PMF.pure ⟨s, fun i => ⟨a i, a i * s + e i + scalePlain (q := q) (flpsiBitMsg t d (x i))⟩⟩

/-- **Unified FLPSI execution law**: sample a client query from `flpsiQueryLaw` followed by the
server's masked label release `flpsiServerLaw`. -/
@[expose] noncomputable def flpsiExecLaw (t θ : ℕ) [NeZero t] {d q n : ℕ} [NeZero q]
    (S E : PMF (Negacyclic (ZMod q) d)) (x y : Fin n → Bool) (lbl : ZMod t) :
    PMF (Execution d q n θ) :=
  (flpsiQueryLaw t S E x).bind fun qy =>
    (flpsiServerLaw t θ y qy.ciphertexts lbl).map fun resp =>
      ⟨qy.secret, qy.ciphertexts, resp⟩

/-- Every query in the support of `flpsiQueryLaw` satisfies the bit phase invariant with noise
bounded by `B` whenever every error in `E.support` has centered coefficients `≤ B`. -/
theorem flpsiQueryLaw_support {d t q n B : ℕ} [NeZero q]
    {S E : PMF (Negacyclic (ZMod q) d)} {x : Fin n → Bool}
    (hE : ∀ e ∈ E.support, ∀ j, |(e.coeffs j).valMinAbs| ≤ B)
    {qy : Query d q n} (hqy : qy ∈ (flpsiQueryLaw t S E x).support) :
    ∃ v : Fin n → Negacyclic ℤ d,
      (∀ i, PhaseRel t qy.secret (qy.ciphertexts i) (slotPoly ((x i).toNat : ℤ)) (v i)) ∧
        ∀ i j, |(v i).coeffs j| ≤ B := by
  unfold flpsiQueryLaw at hqy
  supp_cases hqy with ⟨s, -, a, -, e, he, rfl⟩
  refine ⟨fun i => centerLiftPoly (e i), fun i => phaseRel_flpsiBitMsg s (a i) (e i) (x i),
    fun i j => by simpa using hE (e i) ((PMF.mem_support_iid_iff E e).mp he i) j⟩

/-- **Execution-level label recovery**: in every execution in the support of `flpsiExecLaw` with
`hammingDist x y = j ≤ θ`, the `j`-th response ciphertext decrypts to `slotPoly lbl`. -/
theorem flpsiExecLaw_label_correct {d t q n θ B : ℕ} [NeZero t] [NeZero q]
    {S E : PMF (Negacyclic (ZMod q) d)} (x y : Fin n → Bool)
    (hE : ∀ e ∈ E.support, ∀ j, |(e.coeffs j).valMinAbs| ≤ B)
    (hq : 2 * (t * ((t - 1) * (n * B)) + (q % t) * ((t - 1) * max (n + 1) θ)) < q)
    (lbl : ZMod t) (j : Fin (θ + 1)) (hj : hammingDist x y = j) :
    ∀ ω ∈ (flpsiExecLaw t θ S E x y lbl).support,
      decrypt t ω.secret (ω.response j) = slotPoly lbl := by
  intro ω hω
  unfold flpsiExecLaw at hω
  supp_cases hω with ⟨qy, hqy, resp, hresp, rfl⟩
  obtain ⟨v, hct, hv⟩ := flpsiQueryLaw_support hE hqy
  exact flpsi_label_correct qy.secret x y qy.ciphertexts v hct hv hq lbl j hj resp hresp

/-- **Execution-level decrypted-view server privacy**: for `θ < hammingDist x y`, `n < t`, and
prime `t`, the client's decrypted view (`Execution.decryptedView`) is distributed as the honest
query paired with an independent uniform vector in `Fin (θ + 1) → ZMod t` — in particular
independent of `lbl`. Note that this holds for the client's **decrypted** view only: `flpsiExecLaw`
inherits `flpsiServerLaw` without ciphertext re-randomization or noise flooding (tracked on
`#14000`). -/
theorem flpsiExecLaw_decryptedView_server_privacy {d t q n θ B : ℕ} [Fact t.Prime] [NeZero q]
    {S E : PMF (Negacyclic (ZMod q) d)} (x y : Fin n → Bool)
    (hE : ∀ e ∈ E.support, ∀ j, |(e.coeffs j).valMinAbs| ≤ B) (hnt : n < t)
    (hq : 2 * (t * ((t - 1) * (n * B)) + (q % t) * ((t - 1) * max (n + 1) θ)) < q)
    (lbl : ZMod t) (hfar : θ < hammingDist x y) :
    (flpsiExecLaw t θ S E x y lbl).map (Execution.decryptedView t) =
      (flpsiQueryLaw t S E x).bind fun qy =>
        (PMF.uniformOfFintype (Fin (θ + 1) → ZMod t)).map fun u =>
          ⟨qy.secret, qy.ciphertexts, fun j => slotPoly (u j)⟩ := by
  rw [flpsiExecLaw, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun qy hqy => ?_
  obtain ⟨v, hct, hv⟩ := flpsiQueryLaw_support hE hqy
  have hpriv :=
    flpsi_decryptedView_server_privacy qy.secret x y qy.ciphertexts v hct hv hnt hq lbl hfar
  have h1 := congrArg
    (PMF.map fun dec => (⟨qy.secret, qy.ciphertexts, dec⟩ : DecryptedView d q t n θ)) hpriv
  simp only [PMF.map_comp] at h1 ⊢
  exact h1

private theorem iid_bind_eval {α β : Type*} (μ : PMF α) {n : ℕ} (i : Fin n) (g : α → PMF β) :
    (PMF.iid μ n).bind (fun a => g (a i)) = μ.bind g := by
  conv_rhs => rw [← PMF.iid_map_eval μ i]
  rw [PMF.bind_map]
  rfl

/-- **Query coordinate marginal equals `BFV.ciphertextLaw`**: the `i`-th query ciphertext of
`flpsiQueryLaw t S E x` has law `BFV.ciphertextLaw S E (flpsiBitMsg t d (x i))` for any secret
and error laws `S, E`. -/
theorem flpsiQueryLaw_map_coord (t : ℕ) {d q n : ℕ} [NeZero q]
    (S E : PMF (Negacyclic (ZMod q) d)) (x : Fin n → Bool) (i : Fin n) :
    (flpsiQueryLaw t S E x).map (fun qy => qy.ciphertexts i) =
      ciphertextLaw S E (flpsiBitMsg t d (x i)) := by
  unfold flpsiQueryLaw ciphertextLaw shiftCtLaw
  simp only [pmf_norm, PMF.map_bind, PMF.pure_map]
  refine congrArg (PMF.bind S) (funext fun s => ?_)
  refine (iid_bind_eval (PMF.uniformOfFintype (Negacyclic (ZMod q) d)) i
    (fun a' => (PMF.iid E n).bind fun e =>
      PMF.pure (Ciphertext.mk a'
        (a' * s + e i + scalePlain (q := q) (flpsiBitMsg t d (x i)))))).trans ?_
  refine congrArg (PMF.bind _) (funext fun a' => ?_)
  exact iid_bind_eval E i (fun e' =>
    PMF.pure (Ciphertext.mk a' (a' * s + e' + scalePlain (q := q) (flpsiBitMsg t d (x i)))))

/-- **Concrete single-coordinate query privacy**: any distinguisher `D` on the `i`-th query
ciphertext of `flpsiQueryLaw` has advantage between fixed templates `x₀, x₁` bounded by twice
the rank-1 `ModuleLWE.advantage` (via `BFV.oneTime_advantage_le`). -/
theorem queryCoord_oneTime_advantage_le (t : ℕ) {d q n : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (x₀ x₁ : Fin n → Bool) (i : Fin n)
    (D : Ciphertext d q → ProbComp Bool) :
    Game.advantage
        ((flpsiQueryLaw t (polyLaw secretLaw) (polyLaw errorLaw) x₀).bind fun qy =>
          ProbComp.eval (D (qy.ciphertexts i)))
        ((flpsiQueryLaw t (polyLaw secretLaw) (polyLaw errorLaw) x₁).bind fun qy =>
          ProbComp.eval (D (qy.ciphertexts i))) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (scalePlain (q := q) (flpsiBitMsg t d (x₀ i))) (pairToCtEquiv d q (A, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (scalePlain (q := q) (flpsiBitMsg t d (x₁ i))) (pairToCtEquiv d q (A, b)))) := by
  have key (x : Fin n → Bool) :
      ((flpsiQueryLaw t (polyLaw secretLaw) (polyLaw errorLaw) x).bind fun qy =>
          ProbComp.eval (D (qy.ciphertexts i))) =
        (ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) (flpsiBitMsg t d (x i))).bind
          fun ct => ProbComp.eval (D ct) := by
    rw [← flpsiQueryLaw_map_coord, PMF.bind_map]
    rfl
  rw [key x₀, key x₁]
  exact BFV.oneTime_advantage_le secretLaw errorLaw _ _ D

/-- **Asymptotic single-coordinate query privacy from `DecisionModuleLWEWith`**: for fixed
template families `x₀, x₁` and coordinate `i`, the encoded `i`-th query ciphertext of
`flpsiQueryLaw` is computationally indistinguishable between `x₀` and `x₁` against uniform
strict-PPT word distinguishers under rank-1 `DecisionModuleLWEWith`. -/
theorem queryCoord_oneTime_indistinguishable_of_moduleLWEWith (d q t n : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (x₀ x₁ : (κ : ℕ) → Fin (n κ) → Bool) (i : (κ : ℕ) → Fin (n κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ =>
      coeffResidues (scalePlain (q := q κ) (flpsiBitMsg (t κ) (d κ) (x₀ κ (i κ)))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ =>
      coeffResidues (scalePlain (q := q κ) (flpsiBitMsg (t κ) (d κ) (x₁ κ (i κ)))))
      encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error) :
    ComputationallyIndistinguishable
      (fun κ => (flpsiQueryLaw (t κ) (polyLaw (secret κ)) (polyLaw (error κ)) (x₀ κ)).map
        fun qy => encodeCiphertext (qy.ciphertexts (i κ)))
      (fun κ => (flpsiQueryLaw (t κ) (polyLaw (secret κ)) (polyLaw (error κ)) (x₁ κ)).map
        fun qy => encodeCiphertext (qy.ciphertexts (i κ))) := by
  have heq (x : (κ : ℕ) → Fin (n κ) → Bool) :
      (fun κ => (flpsiQueryLaw (t κ) (polyLaw (secret κ)) (polyLaw (error κ)) (x κ)).map
          fun qy => encodeCiphertext (qy.ciphertexts (i κ))) =
        encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ))
          (fun κ => flpsiBitMsg (t κ) (d κ) (x κ (i κ))) := by
    funext κ
    rw [encodedEnsemble, ← flpsiQueryLaw_map_coord, PMF.map_comp]
    rfl
  rw [heq x₀, heq x₁]
  exact BFV.oneTime_indistinguishable_of_moduleLWEWith d q t secret error _ _ hq hm₀ hm₁ hlwe

/-- **Asymptotic single-coordinate query privacy from uniform-secret `DecisionModuleLWE`**:
specialization of `queryCoord_oneTime_indistinguishable_of_moduleLWEWith` to uniform
secrets and i.i.d. polynomial errors. -/
theorem queryCoord_oneTime_indistinguishable_of_moduleLWE (d q t n : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (noise : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (x₀ x₁ : (κ : ℕ) → Fin (n κ) → Bool) (i : (κ : ℕ) → Fin (n κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ =>
      coeffResidues (scalePlain (q := q κ) (flpsiBitMsg (t κ) (d κ) (x₀ κ (i κ)))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ =>
      coeffResidues (scalePlain (q := q κ) (flpsiBitMsg (t κ) (d κ) (x₁ κ (i κ)))))
      encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun _ => 1) (fun _ => 1) d q noise) :
    ComputationallyIndistinguishable
      (fun κ => (flpsiQueryLaw (t κ)
        (polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) (x₀ κ)).map
        fun qy => encodeCiphertext (qy.ciphertexts (i κ)))
      (fun κ => (flpsiQueryLaw (t κ)
        (polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) (x₁ κ)).map
        fun qy => encodeCiphertext (qy.ciphertexts (i κ))) :=
  queryCoord_oneTime_indistinguishable_of_moduleLWEWith d q t n _ _ x₀ x₁ i hq hm₀ hm₁
    ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe)

/-! ### 3. Concrete End-to-End Non-Vacuity Witness -/

/- Concrete witness on `d = 2, n = 8, θ = 1, t = 11, k = 2, L = 4, q = 4096, B = 1` with non-zero
query template `x` exercising all four `(x i, y₃ i)` bit pairs: checks
`FNMR = (15 / 64) ^ 4 < 0.004 < 1`, execution-level label recovery at distance `1`,
execution-level decrypted-view server privacy at distance `3`, and `flpsiQueryLaw_support` at the
`t = 0` boundary without `1 < t`. -/
private example :
    let x : Fin 8 → Bool := fun i => decide (i.val < 2)
    let y₁ : Fin 8 → Bool := fun i => decide (i.val < 3)
    let y₃ : Fin 8 → Bool := fun i => decide (1 ≤ i.val ∧ i.val < 4)
    let S : PMF (Negacyclic (ZMod 4096) 2) := PMF.pure (slotPoly 1)
    let E : PMF (Negacyclic (ZMod 4096) 2) := PMF.pure (castPoly (slotPoly 1))
    (flpsiFNMR 8 2 4 x y₁ = (15 / 64) ^ 4 ∧ ((15 : ℝ) / 64) ^ 4 < 0.004 ∧ (0.004 : ℝ) < 1) ∧
      (∀ qy ∈ (flpsiQueryLaw 0 S E x).support, ∃ v : Fin 8 → Negacyclic ℤ 2,
        (∀ i, PhaseRel 0 qy.secret (qy.ciphertexts i) (slotPoly ((x i).toNat : ℤ)) (v i)) ∧
          ∀ i j, |(v i).coeffs j| ≤ (1 : ℕ)) ∧
      (∀ lbl : ZMod 11,
        (∀ ω ∈ (flpsiExecLaw 11 1 S E x y₁ lbl).support,
          decrypt 11 ω.secret (ω.response 1) = slotPoly lbl) ∧
        (flpsiExecLaw 11 1 S E x y₃ lbl).map (Execution.decryptedView 11) =
          (flpsiQueryLaw 11 S E x).bind fun qy =>
            (PMF.uniformOfFintype (Fin 2 → ZMod 11)).map fun u =>
              ⟨qy.secret, qy.ciphertexts, fun j => slotPoly (u j)⟩) := by
  intro x y₁ y₃ S E
  have h1 : hammingDist x y₁ = 1 := by decide
  have h3 : hammingDist x y₃ = 3 := by decide
  have hE : ∀ e ∈ E.support, ∀ j : Fin 2, |(e.coeffs j).valMinAbs| ≤ (1 : ℕ) := by
    intro e he j
    simp only [E, PMF.mem_support_pure_iff] at he
    subst he
    have h1val : ((1 : ZMod 4096).valMinAbs) = 1 := by decide
    simp [castPoly, slotPoly, h1val]
  have hq : 2 * (11 * ((11 - 1) * (8 * 1)) + (4096 % 11) * ((11 - 1) * max (8 + 1) 1)) < 4096 := by
    decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hfnmr : flpsiFNMR 8 2 4 x y₁ = (15 / 64) ^ 4 := by
    rw [flpsiFNMR_eq, h1]
    norm_num
  refine ⟨⟨hfnmr, by norm_num, by norm_num⟩,
    fun qy hqy => flpsiQueryLaw_support hE hqy,
    fun lbl => ⟨?_, ?_⟩⟩
  · exact flpsiExecLaw_label_correct x y₁ hE hq lbl 1 h1
  · exact flpsiExecLaw_decryptedView_server_privacy x y₃ hE (by decide) hq lbl (by omega)

end Cslib.Crypto.Protocols.FuzzyLabeledPSI
