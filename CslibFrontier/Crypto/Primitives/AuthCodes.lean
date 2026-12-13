/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.PairwiseIndependentHash
import CslibFrontier.Probability.PairwiseIndependentHash.Affine
import CslibFrontier.Probability.PairwiseIndependentHash.Universal

/-!
# Unconditional Authentication Codes (Uniform Keys)

Standalone combinatorial bounds for uniform-key unconditional authentication codes (`AuthCode`),
Cartesian codes (`CartesianAuthCode`), deception-probability lower bounds, key-size lower bounds,
and tight `|T|⁻¹` optimality of pairwise-independent and affine tag families over a finite field.

In the model of Simmons (1984, 1985), Massey (1986), and Stinson (1990), an authentication code
`AuthCode S M K` encodes each source state `s : S` under key `k : K` as an authenticated message
`c.encode k s : M` injectively per key. An adversary attempts either impersonation (forging a
message `m : M` before observing traffic) or substitution (replacing an observed message `m : M`
with `m' ≠ m`).

## Main definitions

* `Cslib.Crypto.Primitives.AuthCodes.AuthCode`: authentication code with injective per-key
  encoding.
* `Cslib.Crypto.Primitives.AuthCodes.AuthCode.valid`,
  `Cslib.Crypto.Primitives.AuthCodes.AuthCode.consistentKeys`: message validity and keys
  consistent with an observed message.
* `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode`,
  `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.toAuthCode`: Cartesian authentication codes
  with explicit `(state, tag)` separation.
* `Cslib.Crypto.Primitives.AuthCodes.impProb`,
  `Cslib.Crypto.Primitives.AuthCodes.subJointProb`,
  `Cslib.Crypto.Primitives.AuthCodes.subCondProb`: impersonation, joint substitution, and
  transcript-conditioned substitution probabilities under uniform keys.
* `Cslib.Crypto.Primitives.AuthCodes.affineAuthCode`: two-parameter affine Cartesian code
  `(a, b) ↦ (s ↦ a * s + b)` over a ring/field `F`.

## Main results

* `Cslib.Crypto.Primitives.AuthCodes.subCondProb_mul_impProb`: Bayes conditioning identity relating
  `subCondProb`, `impProb`, and `subJointProb`.
* `Cslib.Crypto.Primitives.AuthCodes.sum_impProb`,
  `Cslib.Crypto.Primitives.AuthCodes.exists_impProb_ge`: impersonation sum identity
  `∑ m, impProb c m = |S|` and lower bound `|S| / |M| ≤ impProb c m`.
* `Cslib.Crypto.Primitives.AuthCodes.sum_subCondProb_erase`,
  `Cslib.Crypto.Primitives.AuthCodes.exists_subCondProb_ge`: conditional substitution sum identity
  `∑ m' ≠ m, subCondProb c m m' hm = |S| - 1` and lower bound `(|S| - 1) / (|M| - 1)`.
* `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.valid_iff`,
  `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.sum_impProb`,
  `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.exists_impProb_ge`,
  `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.sum_subCondProb`,
  `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.exists_subCondProb_ge`: Cartesian message
  validity and `|T|⁻¹` deception bounds.
* `Cslib.Crypto.Primitives.AuthCodes.card_le_card_key_mul_source`,
  `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.card_tag_le_card_key`,
  `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.sq_card_tag_le_card_key`: uniform-key
  key-size lower bounds `|M| ≤ |K| * |S|`, `|T| ≤ |K|`, and `|T|^2 ≤ |K|`.
* `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.consistentKeys_nonempty`,
  `Cslib.Crypto.Primitives.AuthCodes.impProb_of_isPairwiseIndependentHash`,
  `Cslib.Crypto.Primitives.AuthCodes.subCondProb_of_isPairwiseIndependentHash`,
  `Cslib.Crypto.Primitives.AuthCodes.isPairwiseIndependentHash_affineAuthCode`,
  `Cslib.Crypto.Primitives.AuthCodes.affineAuthCode_impProb`,
  `Cslib.Crypto.Primitives.AuthCodes.affineAuthCode_subCondProb`: pairwise-independent Cartesian
  codes have nonempty consistent key sets and achieve exact `|T|⁻¹` impersonation and substitution
  probabilities, instantiated by `affineAuthCode F` via
  `Cslib.Probability.isPairwiseIndependentHash_mul_add`.

## Scope

This is a standalone uniform-key formalization; no numbered primary-source theorems, checked PDF
locators, or `register_result` entries are claimed.

`impProb` hardcodes `uniformOfFintype K` and `subCondProb` hardcodes
`uniformOfFinset (c.consistentKeys m) hm`, corresponding to uniform keys and—for general
non-Cartesian `AuthCode`—a uniform source-state distribution (under a non-uniform source prior,
observing `m` weights each consistent key by its preimage source state's prior mass). This is
strictly weaker than general bounds over arbitrary key-encoding strategies and arbitrary source
distributions.

`card_le_card_key_mul_source` uses impersonation optimality alone (`∀ m, impProb c m ≤ |S| / |M|`).
`CartesianAuthCode.sq_card_tag_le_card_key` omits `s ≠ s'` (harmless since `hsub` is unsatisfiable
when `s = s'` and `1 < |T|`). Confidentiality, splitting attacks, multiple-message authentication,
and computational/PPT certificates are out of scope.
-/

public section

namespace Cslib.Crypto.Primitives.AuthCodes

open scoped ENNReal
open Cslib.Probability
open Cslib.Probability.PMF (uniformOfFintype uniformOfFinset toOuterMeasure_uniformOfFintype
  toOuterMeasure_uniformOfFinset)

variable {S M T K : Type*}

/-! ### Authentication Codes and Deception Probabilities -/

/-- An authentication code mapping source states `S` under keys `K` into authenticated messages
`M` injectively per key. -/
structure AuthCode (S M K : Type*) where
  /-- Authenticated encoding map `encode k s`. -/
  encode : K → S → M
  /-- Every key encodes distinct source states to distinct messages. -/
  encode_injective : ∀ k, Function.Injective (encode k)

namespace AuthCode

/-- A message `m : M` is valid under key `k : K` when it encodes some source state `s : S`. -/
@[expose] def valid (c : AuthCode S M K) (k : K) (m : M) : Prop :=
  ∃ s, c.encode k s = m

instance [Fintype S] [DecidableEq M] (c : AuthCode S M K) (k : K) (m : M) :
    Decidable (c.valid k m) :=
  inferInstanceAs (Decidable (∃ s, c.encode k s = m))

/-- All keys in `K` under which `m : M` is valid. -/
@[expose] def consistentKeys [Fintype K] [Fintype S] [DecidableEq M]
    (c : AuthCode S M K) (m : M) : Finset K :=
  Finset.univ.filter fun k => c.valid k m

end AuthCode

/-- A Cartesian authentication code where each authenticated message explicitly appends a tag
`tag k s : T` to the plaintext state `s : S`. -/
structure CartesianAuthCode (S T K : Type*) where
  /-- Tag generation function `tag k s`. -/
  tag : K → S → T

/-- View a Cartesian authentication code as an `AuthCode` encoding `s` as `(s, tag k s)`. -/
@[expose] def CartesianAuthCode.toAuthCode (c : CartesianAuthCode S T K) :
    AuthCode S (S × T) K where
  encode k s := (s, c.tag k s)
  encode_injective _ _ _ h := (Prod.mk.inj h).left

/-- Impersonation success probability of message `m` under a uniformly sampled key `k : K`. -/
@[expose] noncomputable def impProb [Fintype K] [Nonempty K]
    (c : AuthCode S M K) (m : M) : ℝ≥0∞ :=
  (uniformOfFintype K).toOuterMeasure {k | c.valid k m}

/-- Joint probability that a uniformly sampled key `k : K` validates both `m` and `m'`. -/
@[expose] noncomputable def subJointProb [Fintype K] [Nonempty K]
    (c : AuthCode S M K) (m m' : M) : ℝ≥0∞ :=
  (uniformOfFintype K).toOuterMeasure {k | c.valid k m ∧ c.valid k m'}

/-- Conditional substitution probability that `m'` is valid given a uniformly chosen key from the
nonempty set `c.consistentKeys m`. -/
@[expose] noncomputable def subCondProb [Fintype K] [Fintype S] [DecidableEq M]
    (c : AuthCode S M K) (m m' : M) (hm : (c.consistentKeys m).Nonempty) : ℝ≥0∞ :=
  (uniformOfFinset (c.consistentKeys m) hm).toOuterMeasure {k | c.valid k m'}

private theorem impProb_eq_card_mul_inv [Fintype K] [Nonempty K] [Fintype S] [DecidableEq M]
    (c : AuthCode S M K) (m : M) :
    impProb c m = ((c.consistentKeys m).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  classical
  simpa [impProb, AuthCode.consistentKeys] using
    toOuterMeasure_uniformOfFintype {k : K | c.valid k m}

private theorem subCondProb_eq_card_mul_inv [Fintype K] [Fintype S] [DecidableEq M]
    (c : AuthCode S M K) (m m' : M) (hm : (c.consistentKeys m).Nonempty) :
    subCondProb c m m' hm =
      (((c.consistentKeys m).filter fun k => c.valid k m').card : ℝ≥0∞) *
        ((c.consistentKeys m).card : ℝ≥0∞)⁻¹ := by
  classical
  simpa [subCondProb] using
    toOuterMeasure_uniformOfFinset (c.consistentKeys m) hm {k : K | c.valid k m'}

/-- Bayes conditioning identity: `subCondProb c m m' hm * impProb c m = subJointProb c m m'`. -/
theorem subCondProb_mul_impProb [Fintype K] [Nonempty K] [Fintype S] [DecidableEq M]
    (c : AuthCode S M K) (m m' : M) (hm : (c.consistentKeys m).Nonempty) :
    subCondProb c m m' hm * impProb c m = subJointProb c m m' := by
  classical
  rw [subCondProb_eq_card_mul_inv, impProb_eq_card_mul_inv, subJointProb,
    toOuterMeasure_uniformOfFintype]
  have hpos : ((c.consistentKeys m).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr hm.card_pos.ne'
  have hset :
      Finset.univ.filter (fun k : K => k ∈ {k | c.valid k m ∧ c.valid k m'}) =
        (c.consistentKeys m).filter fun k => c.valid k m' := by
    ext k
    simp [AuthCode.consistentKeys]
  rw [mul_assoc, ← mul_assoc ((c.consistentKeys m).card : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _), one_mul, hset]

/-! ### Counting Identities, Deception Bounds, and Key-Size Lower Bounds -/

private theorem nat_mul_le_of_mul_inv_le {a D N B : ℕ} (hD : D ≠ 0) (hB : B ≠ 0)
    (h : (a : ℝ≥0∞) * (D : ℝ≥0∞)⁻¹ ≤ (N : ℝ≥0∞) * (B : ℝ≥0∞)⁻¹) : a * B ≤ N * D := by
  have hD0 : (D : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hB0 : (B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hB
  have hmul : (a : ℝ≥0∞) * (D : ℝ≥0∞)⁻¹ * ((D : ℝ≥0∞) * (B : ℝ≥0∞)) ≤
      (N : ℝ≥0∞) * (B : ℝ≥0∞)⁻¹ * ((D : ℝ≥0∞) * (B : ℝ≥0∞)) := by gcongr
  rw [mul_assoc (a : ℝ≥0∞), ← mul_assoc (D : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel hD0 (ENNReal.natCast_ne_top _), one_mul,
    mul_assoc (N : ℝ≥0∞), mul_left_comm (B : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel hB0 (ENNReal.natCast_ne_top _), mul_one] at hmul
  exact_mod_cast hmul

private theorem mul_inv_le_of_nat_mul_le {a D N B : ℕ} (hD : D ≠ 0) (hB : B ≠ 0)
    (h : N * D ≤ a * B) : (N : ℝ≥0∞) * (B : ℝ≥0∞)⁻¹ ≤ (a : ℝ≥0∞) * (D : ℝ≥0∞)⁻¹ := by
  have hD0 : (D : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hB0 : (B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hB
  have hcast : (N : ℝ≥0∞) * (D : ℝ≥0∞) ≤ (a : ℝ≥0∞) * (B : ℝ≥0∞) := by exact_mod_cast h
  have hmul : (N : ℝ≥0∞) * (D : ℝ≥0∞) * ((B : ℝ≥0∞)⁻¹ * (D : ℝ≥0∞)⁻¹) ≤
      (a : ℝ≥0∞) * (B : ℝ≥0∞) * ((B : ℝ≥0∞)⁻¹ * (D : ℝ≥0∞)⁻¹) := by gcongr
  rwa [mul_assoc (N : ℝ≥0∞), mul_left_comm (D : ℝ≥0∞),
    ENNReal.mul_inv_cancel hD0 (ENNReal.natCast_ne_top _), mul_one,
    mul_assoc (a : ℝ≥0∞), ← mul_assoc (B : ℝ≥0∞),
    ENNReal.mul_inv_cancel hB0 (ENNReal.natCast_ne_top _), one_mul] at hmul

private theorem exists_mul_inv_le_of_sum {ι : Type*} (u : Finset ι) (hu : u.Nonempty)
    (w : ι → ℕ) (D N : ℕ) (hD : D ≠ 0) (hsum : ∑ i ∈ u, w i = D * N) :
    ∃ i ∈ u, (N : ℝ≥0∞) * (u.card : ℝ≥0∞)⁻¹ ≤ (w i : ℝ≥0∞) * (D : ℝ≥0∞)⁻¹ := by
  have hle : ∑ _i ∈ u, D * N ≤ ∑ i ∈ u, u.card * w i := by
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hsum]
  obtain ⟨i, hi, hwi⟩ := Finset.exists_le_of_sum_le hu hle
  exact ⟨i, hi, mul_inv_le_of_nat_mul_le hD hu.card_pos.ne' (by simpa [mul_comm] using hwi)⟩

private theorem mul_eq_of_sum_eq_of_mul_inv_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (D N : ℕ) (hD : D ≠ 0) (hsum : ∑ i : ι, w i = D * N)
    (hle : ∀ i : ι, (w i : ℝ≥0∞) * (D : ℝ≥0∞)⁻¹ ≤ (N : ℝ≥0∞) * (Fintype.card ι : ℝ≥0∞)⁻¹)
    (i : ι) : w i * Fintype.card ι = N * D := by
  have hpoint : ∀ j ∈ (Finset.univ : Finset ι), Fintype.card ι * w j ≤ D * N := fun j _ => by
    simpa [mul_comm] using nat_mul_le_of_mul_inv_le hD Fintype.card_ne_zero (hle j)
  have hsum_eq : ∑ j : ι, Fintype.card ι * w j = ∑ _j : ι, D * N := by
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  simpa [mul_comm] using ((Finset.sum_eq_sum_iff_of_le hpoint).mp hsum_eq) i (Finset.mem_univ i)

private theorem card_filter_valid_eq [Fintype S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (k : K) :
    (Finset.univ.filter fun m : M => c.valid k m).card = Fintype.card S := by
  have himg : Finset.univ.filter (fun m : M => c.valid k m) = Finset.univ.image (c.encode k) := by
    ext m
    rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨_, s, hs⟩ => ⟨s, Finset.mem_univ s, hs⟩,
      fun ⟨s, _, hs⟩ => ⟨Finset.mem_univ m, s, hs⟩⟩
  rw [himg, Finset.card_image_of_injective Finset.univ (c.encode_injective k), Finset.card_univ]

private theorem sum_card_consistentKeys [Fintype K] [Fintype S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) :
    ∑ m : M, (c.consistentKeys m).card = Fintype.card K * Fintype.card S := by
  simp only [AuthCode.consistentKeys, Finset.card_filter]
  rw [Finset.sum_comm]
  simp [card_filter_valid_eq]

/-- Impersonation sum identity under uniform keys: summing `impProb c m` over all messages
in `M` equals `|S|`. -/
theorem sum_impProb [Fintype K] [Nonempty K] [Fintype S] [Fintype M]
    (c : AuthCode S M K) :
    ∑ m : M, impProb c m = (Fintype.card S : ℝ≥0∞) := by
  classical
  simp only [impProb_eq_card_mul_inv, ← Finset.sum_mul]
  have hcast :
      ∑ m : M, ((c.consistentKeys m).card : ℝ≥0∞) =
        (Fintype.card K : ℝ≥0∞) * Fintype.card S := by
    exact_mod_cast sum_card_consistentKeys c
  rw [hcast, mul_comm (Fintype.card K : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _),
    mul_one]

/-- Impersonation lower bound under uniform keys: some message `m : M` has
`impProb c m ≥ |S| / |M|`. -/
theorem exists_impProb_ge [Fintype K] [Nonempty K] [Fintype S] [Fintype M] [Nonempty M]
    (c : AuthCode S M K) :
    ∃ m : M, (Fintype.card S : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞) ≤ impProb c m := by
  classical
  obtain ⟨m, _, hm⟩ := exists_mul_inv_le_of_sum (Finset.univ : Finset M) Finset.univ_nonempty
    (fun m => (c.consistentKeys m).card) (Fintype.card K) (Fintype.card S)
    Fintype.card_ne_zero (sum_card_consistentKeys c)
  exact ⟨m, by simpa [impProb_eq_card_mul_inv, div_eq_mul_inv] using hm⟩

private theorem sum_card_filter_consistent_erase [Fintype K] [Fintype S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (m : M) :
    ∑ m' ∈ Finset.univ.erase m, ((c.consistentKeys m).filter fun k => c.valid k m').card =
      (c.consistentKeys m).card * (Fintype.card S - 1) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hcard : ∀ k ∈ c.consistentKeys m,
      ((Finset.univ.erase m).filter fun m' => c.valid k m').card = Fintype.card S - 1 := by
    intro k hk
    have hvm : c.valid k m := (Finset.mem_filter.mp hk).right
    have himg : (Finset.univ.erase m).filter (fun m' => c.valid k m') =
        (Finset.univ.filter fun m' : M => c.valid k m').erase m := by
      ext m'
      simp [Finset.mem_erase, and_comm]
    rw [himg, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvm⟩),
      card_filter_valid_eq]
  rw [Finset.sum_congr rfl fun k hk => by rw [← Finset.card_filter, hcard k hk],
    Finset.sum_const, smul_eq_mul]

/-- Conditional substitution sum identity under uniform keys and uniform posterior on
`c.consistentKeys m`: summing `subCondProb` over all `m' ≠ m` equals `|S| - 1`. -/
theorem sum_subCondProb_erase [Fintype K] [Fintype S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (m : M) (hm : (c.consistentKeys m).Nonempty) :
    ∑ m' ∈ Finset.univ.erase m, subCondProb c m m' hm = ((Fintype.card S - 1 : ℕ) : ℝ≥0∞) := by
  simp only [subCondProb_eq_card_mul_inv, ← Finset.sum_mul]
  have hcast :
      ∑ m' ∈ Finset.univ.erase m,
          (((c.consistentKeys m).filter fun k => c.valid k m').card : ℝ≥0∞) =
        ((c.consistentKeys m).card : ℝ≥0∞) * ((Fintype.card S - 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast sum_card_filter_consistent_erase c m
  rw [hcast, mul_comm ((c.consistentKeys m).card : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm.card_pos.ne') (ENNReal.natCast_ne_top _),
    mul_one]

/-- Conditional substitution lower bound: when `1 < |M|`, for every observable message `m` there
exists `m' ≠ m` with `(|S| - 1) / (|M| - 1) ≤ subCondProb c m m' hm`. -/
theorem exists_subCondProb_ge [Fintype K] [Fintype S] [Fintype M] [DecidableEq M]
    (hM : 1 < Fintype.card M) (c : AuthCode S M K) (m : M)
    (hm : (c.consistentKeys m).Nonempty) :
    ∃ m' ≠ m, ((Fintype.card S - 1 : ℕ) : ℝ≥0∞) / ((Fintype.card M - 1 : ℕ) : ℝ≥0∞) ≤
      subCondProb c m m' hm := by
  have hcard_erase : (Finset.univ.erase m).card = Fintype.card M - 1 := by
    simp [Finset.card_erase_of_mem]
  have hne : (Finset.univ.erase m).Nonempty := Finset.card_pos.mp (by rw [hcard_erase]; omega)
  obtain ⟨m', hm', hle⟩ := exists_mul_inv_le_of_sum (Finset.univ.erase m) hne
    (fun m' => ((c.consistentKeys m).filter fun k => c.valid k m').card)
    (c.consistentKeys m).card (Fintype.card S - 1) hm.card_pos.ne'
    (sum_card_filter_consistent_erase c m)
  rw [hcard_erase, ← div_eq_mul_inv, ← subCondProb_eq_card_mul_inv c m m' hm] at hle
  exact ⟨m', (Finset.mem_erase.mp hm').left, hle⟩

namespace CartesianAuthCode

/-- Validity of a Cartesian message `(s, t)` under key `k` is equivalent to `c.tag k s = t`. -/
@[simp]
theorem valid_iff (c : CartesianAuthCode S T K) (k : K) (s : S) (t : T) :
    c.toAuthCode.valid k (s, t) ↔ c.tag k s = t :=
  ⟨fun ⟨_, h⟩ => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl,
   fun h => ⟨s, Prod.ext rfl h⟩⟩

private theorem sum_card_filter_valid_eq [Fintype T]
    (c : CartesianAuthCode S T K) (A : Finset K) (s' : S)
    [∀ t', DecidablePred fun k => c.toAuthCode.valid k (s', t')] :
    ∑ t' : T, (A.filter fun k => c.toAuthCode.valid k (s', t')).card = A.card := by
  classical
  have hcongr (t' : T) : (A.filter fun k => c.toAuthCode.valid k (s', t')) =
      A.filter fun k => c.tag k s' = t' :=
    Finset.filter_congr fun k _ => c.valid_iff k s' t'
  simp_rw [hcongr]
  exact (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm

/-- For every source state `s`, impersonation probabilities across tags sum to `1` in a Cartesian
authentication code. -/
theorem sum_impProb [Fintype K] [Nonempty K] [Fintype T]
    (c : CartesianAuthCode S T K) (s : S) :
    ∑ t : T, impProb c.toAuthCode (s, t) = 1 := by
  classical
  have hcount :
      ∑ t : T, (Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, t)).card =
        Fintype.card K :=
    (sum_card_filter_valid_eq c Finset.univ s).trans Finset.card_univ
  have himp : ∀ t : T,
      impProb c.toAuthCode (s, t) =
        ((Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, t)).card : ℝ≥0∞) *
          (Fintype.card K : ℝ≥0∞)⁻¹ := fun t => by
    simpa [impProb] using toOuterMeasure_uniformOfFintype {k : K | c.toAuthCode.valid k (s, t)}
  simp only [himp, ← Finset.sum_mul]
  rw [show (∑ t : T, ((Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, t)).card : ℝ≥0∞)) =
      (Fintype.card K : ℝ≥0∞) from by exact_mod_cast hcount,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)]

/-- For every source state `s` in a Cartesian code, some tag `t : T` achieves impersonation
probability at least `|T|⁻¹`. -/
theorem exists_impProb_ge [Fintype K] [Nonempty K] [Fintype T] [Nonempty T]
    (c : CartesianAuthCode S T K) (s : S) :
    ∃ t : T, (Fintype.card T : ℝ≥0∞)⁻¹ ≤ impProb c.toAuthCode (s, t) := by
  classical
  have hcount :
      ∑ t : T, (Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, t)).card =
        Fintype.card K * 1 := by
    rw [mul_one]
    exact (sum_card_filter_valid_eq c Finset.univ s).trans Finset.card_univ
  obtain ⟨t, _, ht⟩ := exists_mul_inv_le_of_sum (Finset.univ : Finset T) Finset.univ_nonempty
    (fun t => (Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, t)).card)
    (Fintype.card K) 1 Fintype.card_ne_zero hcount
  refine ⟨t, ?_⟩
  rw [impProb, toOuterMeasure_uniformOfFintype]
  simpa only [Set.mem_ofPred_eq, Nat.cast_one, one_mul, Finset.card_univ] using ht

/-- Conditioned on a valid Cartesian message `(s, t)`, substitution probabilities across tags for
any target state `s'` sum to `1`. -/
theorem sum_subCondProb [Fintype K] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (c : CartesianAuthCode S T K) (s s' : S) (t : T)
    (hm : (c.toAuthCode.consistentKeys (s, t)).Nonempty) :
    ∑ t' : T, subCondProb c.toAuthCode (s, t) (s', t') hm = 1 := by
  simp only [subCondProb_eq_card_mul_inv, ← Finset.sum_mul]
  have hcast :
      ∑ t' : T, (((c.toAuthCode.consistentKeys (s, t)).filter
          fun k => c.toAuthCode.valid k (s', t')).card : ℝ≥0∞) =
        ((c.toAuthCode.consistentKeys (s, t)).card : ℝ≥0∞) := by
    exact_mod_cast sum_card_filter_valid_eq c (c.toAuthCode.consistentKeys (s, t)) s'
  rw [hcast, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm.card_pos.ne')
    (ENNReal.natCast_ne_top _)]

/-- Conditioned on a valid Cartesian message `(s, t)`, for every target state `s'` some tag `t'`
achieves conditional substitution probability at least `|T|⁻¹`. -/
theorem exists_subCondProb_ge [Fintype K] [Fintype S] [DecidableEq S]
    [Fintype T] [Nonempty T] [DecidableEq T] (c : CartesianAuthCode S T K)
    (s s' : S) (t : T) (hm : (c.toAuthCode.consistentKeys (s, t)).Nonempty) :
    ∃ t' : T, (Fintype.card T : ℝ≥0∞)⁻¹ ≤ subCondProb c.toAuthCode (s, t) (s', t') hm := by
  have hcount :
      ∑ t' : T, ((c.toAuthCode.consistentKeys (s, t)).filter
          fun k => c.toAuthCode.valid k (s', t')).card =
        (c.toAuthCode.consistentKeys (s, t)).card * 1 := by
    rw [mul_one]
    exact sum_card_filter_valid_eq c (c.toAuthCode.consistentKeys (s, t)) s'
  obtain ⟨t', _, ht'⟩ := exists_mul_inv_le_of_sum (Finset.univ : Finset T) Finset.univ_nonempty
    (fun t' => ((c.toAuthCode.consistentKeys (s, t)).filter
      fun k => c.toAuthCode.valid k (s', t')).card)
    (c.toAuthCode.consistentKeys (s, t)).card 1 hm.card_pos.ne' hcount
  exact ⟨t', by simpa [subCondProb_eq_card_mul_inv] using ht'⟩

end CartesianAuthCode

/-- Uniform-key message-space vs. key-space bound: any authentication code achieving
`impProb c m ≤ |S| / |M|` across all `m : M` satisfies `|M| ≤ |K| * |S|`. -/
theorem card_le_card_key_mul_source [Fintype K] [Nonempty K] [Fintype S] [Nonempty S]
    [Fintype M] [Nonempty M] (c : AuthCode S M K)
    (hopt : ∀ m : M, impProb c m ≤ (Fintype.card S : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞)) :
    Fintype.card M ≤ Fintype.card K * Fintype.card S := by
  classical
  have hcount := sum_card_consistentKeys c
  have hpos : ∀ m : M, 1 ≤ (c.consistentKeys m).card := fun m => by
    have heq := mul_eq_of_sum_eq_of_mul_inv_le (fun u => (c.consistentKeys u).card)
      (Fintype.card K) (Fintype.card S) Fintype.card_ne_zero hcount
      (fun u => by simpa [impProb_eq_card_mul_inv, div_eq_mul_inv] using hopt u) m
    have hmulpos : 0 < (c.consistentKeys m).card * Fintype.card M := by
      rw [heq]
      exact Nat.mul_pos Fintype.card_pos Fintype.card_pos
    exact Nat.pos_of_mul_pos_right hmulpos
  calc Fintype.card M = ∑ _m : M, 1 := by simp
    _ ≤ ∑ m : M, (c.consistentKeys m).card := Finset.sum_le_sum fun m _ => hpos m
    _ = Fintype.card K * Fintype.card S := hcount

namespace CartesianAuthCode

private theorem card_consistentKeys_of_impProb_le [Fintype K] [Nonempty K]
    [Fintype T] [Nonempty T] (c : CartesianAuthCode S T K)
    (s : S) (hopt : ∀ t : T, impProb c.toAuthCode (s, t) ≤ (Fintype.card T : ℝ≥0∞)⁻¹)
    (t : T) [DecidablePred fun k : K => c.toAuthCode.valid k (s, t)] :
    (Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, t)).card * Fintype.card T =
      Fintype.card K := by
  classical
  have hcount :
      ∑ u : T, (Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, u)).card =
        Fintype.card K * 1 := by
    rw [mul_one]
    exact (sum_card_filter_valid_eq c Finset.univ s).trans Finset.card_univ
  have himp (u : T) :
      ((Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, u)).card : ℝ≥0∞) *
          (Fintype.card K : ℝ≥0∞)⁻¹ ≤
        ((1 : ℕ) : ℝ≥0∞) * (Fintype.card T : ℝ≥0∞)⁻¹ := by
    have h0 := hopt u
    rw [impProb, toOuterMeasure_uniformOfFintype] at h0
    simpa only [Set.mem_ofPred_eq, Nat.cast_one, one_mul] using h0
  have heq := mul_eq_of_sum_eq_of_mul_inv_le
    (fun u => (Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, u)).card)
    (Fintype.card K) 1 Fintype.card_ne_zero hcount himp t
  rw [one_mul] at heq
  convert heq

/-- Uniform-key impersonation key-size bound for Cartesian codes: any Cartesian code with
`impProb ≤ |T|⁻¹` across all tags for some `s : S` satisfies `|T| ≤ |K|`. -/
theorem card_tag_le_card_key [Fintype K] [Nonempty K] [Fintype T] [Nonempty T]
    (c : CartesianAuthCode S T K) (s : S)
    (himp : ∀ t : T, impProb c.toAuthCode (s, t) ≤ (Fintype.card T : ℝ≥0∞)⁻¹) :
    Fintype.card T ≤ Fintype.card K := by
  classical
  have hprod := card_consistentKeys_of_impProb_le c s himp (Classical.arbitrary T)
  have hpos :
      0 < (Finset.univ.filter fun k : K =>
        c.toAuthCode.valid k (s, Classical.arbitrary T)).card :=
    Nat.pos_of_mul_pos_right (by rw [hprod]; exact Fintype.card_pos)
  calc Fintype.card T = 1 * Fintype.card T := (one_mul _).symm
    _ ≤ (Finset.univ.filter fun k : K =>
          c.toAuthCode.valid k (s, Classical.arbitrary T)).card * Fintype.card T :=
          Nat.mul_le_mul_right _ hpos
    _ = Fintype.card K := hprod

/-- Uniform-key substitution key-size bound for Cartesian codes: any Cartesian code achieving
`impProb ≤ |T|⁻¹` and `subCondProb ≤ |T|⁻¹` from `(s, t)` to `s'` satisfies `|T| ^ 2 ≤ |K|`.
(When `s = s'` and `1 < |T|`, `hsub` is unsatisfiable.) -/
theorem sq_card_tag_le_card_key [Fintype K] [Nonempty K] [Fintype S] [DecidableEq S]
    [Fintype T] [Nonempty T] [DecidableEq T] (c : CartesianAuthCode S T K)
    (s s' : S) (t : T)
    (himp : ∀ u : T, impProb c.toAuthCode (s, u) ≤ (Fintype.card T : ℝ≥0∞)⁻¹)
    (hm : (c.toAuthCode.consistentKeys (s, t)).Nonempty)
    (hsub : ∀ t' : T, subCondProb c.toAuthCode (s, t) (s', t') hm ≤ (Fintype.card T : ℝ≥0∞)⁻¹) :
    Fintype.card T ^ 2 ≤ Fintype.card K := by
  have hcount :
      ∑ t' : T, ((c.toAuthCode.consistentKeys (s, t)).filter
          fun k => c.toAuthCode.valid k (s', t')).card =
        (c.toAuthCode.consistentKeys (s, t)).card * 1 := by
    rw [mul_one]
    exact sum_card_filter_valid_eq c (c.toAuthCode.consistentKeys (s, t)) s'
  have hpos : ∀ t' : T,
      1 ≤ ((c.toAuthCode.consistentKeys (s, t)).filter
        fun k => c.toAuthCode.valid k (s', t')).card :=
    fun t' => by
      have heq := mul_eq_of_sum_eq_of_mul_inv_le
        (fun u => ((c.toAuthCode.consistentKeys (s, t)).filter
          fun k => c.toAuthCode.valid k (s', u)).card)
        (c.toAuthCode.consistentKeys (s, t)).card 1 hm.card_pos.ne' hcount
        (fun u => by simpa [subCondProb_eq_card_mul_inv] using hsub u) t'
      have hmulpos :
          0 < ((c.toAuthCode.consistentKeys (s, t)).filter
            fun k => c.toAuthCode.valid k (s', t')).card * Fintype.card T := by
        rw [heq, one_mul]
        exact hm.card_pos
      exact Nat.pos_of_mul_pos_right hmulpos
  have hsub_le : Fintype.card T ≤ (c.toAuthCode.consistentKeys (s, t)).card := by
    calc Fintype.card T = ∑ _t' : T, 1 := by simp
      _ ≤ ∑ t' : T, ((c.toAuthCode.consistentKeys (s, t)).filter
            fun k => c.toAuthCode.valid k (s', t')).card := Finset.sum_le_sum fun t' _ => hpos t'
      _ = (c.toAuthCode.consistentKeys (s, t)).card := by rw [hcount, mul_one]
  calc Fintype.card T ^ 2 = Fintype.card T * Fintype.card T := sq _
    _ ≤ (c.toAuthCode.consistentKeys (s, t)).card * Fintype.card T :=
          Nat.mul_le_mul_right _ hsub_le
    _ = Fintype.card K := card_consistentKeys_of_impProb_le c s himp t

end CartesianAuthCode

/-! ### Pairwise-Independent Hashes and Optimal Affine Construction -/

/-- Any Cartesian code with a pairwise-independent tag family has a nonempty consistent key set
for every `(s, t)`. -/
theorem CartesianAuthCode.consistentKeys_nonempty [Fintype K] [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] (c : CartesianAuthCode S T K)
    (hh : IsPairwiseIndependentHash c.tag) (s : S) (t : T) :
    (c.toAuthCode.consistentKeys (s, t)).Nonempty := by
  have : Nonempty T := ⟨t⟩
  have hne : ({k | c.tag k s = t} : Finset K).Nonempty := by
    rw [← Finset.dens_ne_zero, hh.dens_filter_apply_eq]
    simp [Fintype.card_ne_zero]
  simpa [AuthCode.consistentKeys, c.valid_iff] using hne

/-- Any Cartesian code whose tag function is pairwise independent achieves exact impersonation
probability `|T|⁻¹` on every `(s, t)`. -/
theorem impProb_of_isPairwiseIndependentHash [Fintype K] [Nonempty K]
    [Fintype T] [DecidableEq T] (c : CartesianAuthCode S T K)
    (hh : IsPairwiseIndependentHash c.tag) (s : S) (t : T) :
    impProb c.toAuthCode (s, t) = (Fintype.card T : ℝ≥0∞)⁻¹ := by
  classical
  have : Nonempty T := ⟨t⟩
  have hT0 : (Fintype.card T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard : ({k : K | c.tag k s = t} : Finset K).card * Fintype.card T = Fintype.card K := by
    have hd := hh.dens_filter_apply_eq s t
    rw [Finset.dens, div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hd
    exact_mod_cast (by
      rw [hd, mul_comm, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul] :
      (({k : K | c.tag k s = t} : Finset K).card : ℚ≥0) * Fintype.card T = Fintype.card K)
  have hfilt : Finset.univ.filter (fun k : K => k ∈ {k | c.toAuthCode.valid k (s, t)}) =
      Finset.univ.filter fun k => c.tag k s = t := by
    ext k
    simp [c.valid_iff]
  apply (ENNReal.mul_right_inj hT0 (ENNReal.natCast_ne_top _)).mp
  rw [impProb, toOuterMeasure_uniformOfFintype, hfilt, ← mul_assoc, ← Nat.cast_mul,
    mul_comm (Fintype.card T), hcard,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _),
    ENNReal.mul_inv_cancel hT0 (ENNReal.natCast_ne_top _)]

/-- Any Cartesian code whose tag function is pairwise independent achieves exact conditional
substitution probability `|T|⁻¹` for every `s ≠ s'`. -/
theorem subCondProb_of_isPairwiseIndependentHash [Fintype K] [Nonempty K] [Fintype S]
    [DecidableEq S] [Fintype T] [DecidableEq T] (c : CartesianAuthCode S T K)
    (hh : IsPairwiseIndependentHash c.tag) {s s' : S} (hs : s ≠ s') (t t' : T)
    (hm : (c.toAuthCode.consistentKeys (s, t)).Nonempty) :
    subCondProb c.toAuthCode (s, t) (s', t') hm = (Fintype.card T : ℝ≥0∞)⁻¹ := by
  have : Nonempty T := ⟨t⟩
  have hT0 : (Fintype.card T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_top.mpr hT0)).mp
  conv_lhs =>
    rw [mul_comm, ← impProb_of_isPairwiseIndependentHash c hh s t, subCondProb_mul_impProb]
  have hpre : {k : K | c.toAuthCode.valid k (s, t) ∧ c.toAuthCode.valid k (s', t')} =
      (fun k => (c.tag k s, c.tag k s')) ⁻¹' {(t, t')} := by
    ext k
    simp [c.valid_iff]
  rw [subJointProb, hpre, ← PMF.toOuterMeasure_map_apply, hh.map_pair_eq_uniform hs,
    PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_prod,
    Nat.cast_mul, ENNReal.mul_inv (Or.inl hT0) (Or.inl (ENNReal.natCast_ne_top _))]

/-- Optimal affine Cartesian authentication code over a ring/field `F`, with key `(a, b) : F × F`
and tag `a * s + b`. -/
@[expose] def affineAuthCode (F : Type*) [Mul F] [Add F] : CartesianAuthCode F F (F × F) where
  tag k s := Prod.fst k * s + Prod.snd k

/-- `affineAuthCode F` is pairwise independent over any finite field `F`: its tags are the scalar
affine maps `Cslib.Probability.isPairwiseIndependentHash_mul_add`. -/
theorem isPairwiseIndependentHash_affineAuthCode (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] : IsPairwiseIndependentHash (affineAuthCode F).tag :=
  isPairwiseIndependentHash_mul_add

/-- Impersonation probability in `affineAuthCode F` is exact `(Fintype.card F)⁻¹`. -/
theorem affineAuthCode_impProb (F : Type*) [Field F] [Fintype F] (s t : F) :
    impProb (affineAuthCode F).toAuthCode (s, t) = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  exact impProb_of_isPairwiseIndependentHash (affineAuthCode F)
    (isPairwiseIndependentHash_affineAuthCode F) s t

/-- Conditional substitution probability in `affineAuthCode F` for `s ≠ s'` is exact
`(Fintype.card F)⁻¹`. -/
theorem affineAuthCode_subCondProb (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {s s' : F} (hss' : s ≠ s') (t t' : F) :
    subCondProb (affineAuthCode F).toAuthCode (s, t) (s', t')
        (CartesianAuthCode.consistentKeys_nonempty (affineAuthCode F)
          (isPairwiseIndependentHash_affineAuthCode F) s t) =
      (Fintype.card F : ℝ≥0∞)⁻¹ :=
  subCondProb_of_isPairwiseIndependentHash (affineAuthCode F)
    (isPairwiseIndependentHash_affineAuthCode F) hss' t t' _

end Cslib.Crypto.Primitives.AuthCodes
