/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.HierarchicalIdentityBased
public import CslibFrontier.Crypto.Computational.Pairing
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Ring

/-!
# The Boneh–Boyen–Goh (`BBG '05`) constant-size-ciphertext HIBE scheme

This module defines the Boneh–Boyen–Goh (`BBG '05`) constant-size-ciphertext hierarchical
identity-based encryption (HIBE) scheme [BonehBoyenGoh2005] over an asymmetric (Type-3) bilinear
pairing `e : G₀ × G₁ → G_T` of prime order `q` (`Cslib.Crypto.PairingGroupFamily`), instantiating
`Cslib.Crypto.HIBE` (`CslibFrontier.Crypto.Computational.Encryption.HierarchicalIdentityBased`).
It achieves **constant 3-element ciphertexts** `BBGCT P d` (`c₀, c₁ ∈ G₁`, `c₂ ∈ G_T`) and
**constant 2-pairing decryption** regardless of the maximum hierarchy depth `ℓ` or the identity
depth `k ≤ ℓ`.

The word-level scheme, uniform strict-PPT selective-ID reduction, and intermediate selective-ID
IND-sID-CPA step under the novel asymmetric `BGWBroadcastEnc.DecisionBDHEHard` assumption live in
`CslibFrontier.Crypto.Computational.BBGHIBE.Scheme` and `.Security`.

## Soundness guard on identities

An identity `ID : List (ZMod q)` is valid (`BBGValidID ℓ ID`) iff `ID.length ≤ ℓ` and **every**
component is nonzero (`∀ x ∈ ID, x ≠ 0`). Without `x ≠ 0`, `ID ++ [0]` is not a prefix of `ID`
yet shares the identical identity hash `bbgIdSum δ h (ID ++ [0]) = bbgIdSum δ h ID`, so a secret
key for `ID ++ [0]` decrypts ciphertexts encrypted to `ID` (`bbg_zero_component_collision`).

## Scope

This module provides an **intermediate algebraic and exact-`PMF` construction** (not a
source-registered formalization; the published EUROCRYPT 2005 PDF was not inspected locally, so no
internal section, theorem, or page locators are asserted):
- Groups are written additively over an asymmetric `PairingGroupFamily` (recovering the symmetric
  form when `P.G₁ = P.G₀.self`).
- `bbgTypedHIBE` samples exact uniform exponents in `ZMod (P.G₀.order d)` at the `PMF` level;
  the word-level PPT scheme, explicit selective-ID-to-`BGWBroadcastEnc.DecisionBDHEHard`
  reduction, and uniform strict-PPT certificate live in `BBGHIBE.Scheme` and `BBGHIBE.Security`
  (`#5293`).
- Depth-1 comparison with Boneh–Boyen `BB₁` IBE is omitted here to avoid duplicating ongoing
  Boneh–Boyen IBE formalizations (`#5739`).

## Main definitions

* `Cslib.Crypto.BBGHIBE.BBGValidID`, `.bbgValidIDBool`: nonzero-component identity validity
  predicate and decision procedure.
* `Cslib.Crypto.BBGHIBE.BBGMPK`, `.BBGMSK`, `.BBGSK`, `.BBGCT`: master public/secret keys
  (including `u₁ = α • g₁` and `g₂ = β • g₀`), hierarchical secret keys of tail length `ℓ - k` in
  `G₀`, and constant 3-element ciphertexts.
* `Cslib.Crypto.BBGHIBE.bbgPadID`, `.bbgIdSum`, `.bbgHash₀`, `.bbgHash₁`, `.bbgMPKOf`,
  `.bbgSecretKey`, `.bbgDelegateDet`, `.bbgCiphertext`, `.bbgDecrypt`, `.bbgTypedHIBE`:
  deterministic core algorithms and uniform typed `HIBE` instance.

## Main results

* `Cslib.Crypto.BBGHIBE.bbgDecrypt_ciphertext_of_idSum_eq`, `.bbgDecrypt_ciphertext`: exact
  decryption whenever identity hashes agree, and for any identity at any depth.
* `Cslib.Crypto.BBGHIBE.bbg_zero_component_collision`: a key for `ID ++ [0]` decrypts ciphertexts
  for `ID`, witnessing why `BBGValidID` forbids `0` components.
* `Cslib.Crypto.BBGHIBE.bbg_delegateDet_eq_secretKey`, `.bbg_delegate_dist_eq_keyGen_of_r`,
  `.bbg_delegateChain_dist_eq_keyGen`, `.bbg_delegate_correct`: exact `PMF` equality of delegated
  keys and fresh `keyGen` keys, and multi-hop delegation correctness (specializing via
  `HIBE.DelegateCorrect.correct` to all-depths key-generation correctness).

## References

* [D. Boneh, X. Boyen, and E.-J. Goh, *Hierarchical Identity Based Encryption with Constant Size
  Ciphertext*][BonehBoyenGoh2005], EUROCRYPT 2005, LNCS 3494, pp. 440–456.
-/

public section

namespace Cslib.Crypto.BBGHIBE

open Cslib.Crypto Cslib.Probability
open scoped Cslib.Probability.PMF

/-- Valid BBG '05 hierarchical identities of depth at most `ℓ`: length `≤ ℓ` and **every**
component is nonzero. Forbidding `0` is essential for soundness (`bbg_zero_component_collision`):
otherwise `ID ++ [0]` is not a prefix of `ID` yet shares the exact same `bbgIdSum`. -/
@[expose] def BBGValidID {q : ℕ} (ℓ : ℕ) (ID : List (ZMod q)) : Prop :=
  ID.length ≤ ℓ ∧ ∀ x ∈ ID, x ≠ 0

/-- Boolean decision procedure for `BBGValidID ℓ ID`. -/
@[expose] def bbgValidIDBool {q : ℕ} (ℓ : ℕ) (ID : List (ZMod q)) : Bool :=
  decide (ID.length ≤ ℓ) && ID.all (fun x => decide (x ≠ 0))

/-- `bbgValidIDBool` decides `BBGValidID`. -/
theorem bbgValidIDBool_eq_true_iff {q : ℕ} {ℓ : ℕ} {ID : List (ZMod q)} :
    bbgValidIDBool ℓ ID = true ↔ BBGValidID ℓ ID := by
  simp [bbgValidIDBool, BBGValidID]

/-- Pad a hierarchical identity `ID` with trailing zeros to length `ℓ`. -/
@[expose] def bbgPadID {q : ℕ} (ℓ : ℕ) (ID : List (ZMod q)) (i : Fin ℓ) : ZMod q :=
  ID.getD i.val 0

/-- The linear identity exponent `δ + ∑_{i < ID.length} ID[i] * h_i` (ignoring indices `≥ ℓ`). -/
@[expose] def bbgIdSum {q : ℕ} {ℓ : ℕ} (δ : ZMod q) (h : Fin ℓ → ZMod q)
    (ID : List (ZMod q)) : ZMod q :=
  δ + ∑ i : Fin ID.length, ID[i] * (if hi : i.val < ℓ then h ⟨i.val, hi⟩ else 0)

/-- For every identity `ID` (regardless of length), `bbgIdSum` equals the full `Fin ℓ` sum against
the zero-padded identity `bbgPadID ℓ ID`. -/
theorem bbgIdSum_eq_sum_padID {q ℓ : ℕ} (δ : ZMod q) (h : Fin ℓ → ZMod q)
    (ID : List (ZMod q)) :
    bbgIdSum δ h ID = δ + ∑ i : Fin ℓ, bbgPadID ℓ ID i * h i := by
  unfold bbgIdSum bbgPadID
  congr 1
  have hL : ∑ i : Fin ID.length, ID[i] * (if hi : i.val < ℓ then h ⟨i.val, hi⟩ else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin ID.length => i.val < ℓ),
        ID[i] * (if hi : i.val < ℓ then h ⟨i.val, hi⟩ else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi]
  have hR : ∑ i : Fin ℓ, ID.getD i.val 0 * h i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.val < ID.length),
        ID.getD i.val 0 * h i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rw [hL, hR]
  refine Finset.sum_bij (fun (i : Fin ID.length) hi =>
      (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin ℓ))
    (fun i _ => by simp [i.isLt])
    (fun _ _ _ _ hij => Fin.ext (congrArg (Fin.val (n := ℓ)) hij))
    (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj⟩, by simp [j.isLt], Fin.ext rfl⟩)
    (fun i hi => by
      have hlt : i.val < ℓ := (Finset.mem_filter.mp hi).2
      simp [hlt, List.getD_eq_getElem?_getD])

/-- Appending one component `x` to an identity `ID` adds `x * h (ID.length)` to `bbgIdSum`. -/
theorem bbgIdSum_append_singleton {q ℓ : ℕ} (δ : ZMod q) (h : Fin ℓ → ZMod q)
    (ID : List (ZMod q)) (x : ZMod q) :
    bbgIdSum δ h (ID ++ [x]) =
      bbgIdSum δ h ID + x * (if hi : ID.length < ℓ then h ⟨ID.length, hi⟩ else 0) := by
  unfold bbgIdSum
  rw [add_assoc]
  congr 1
  let e : Fin (ID ++ [x]).length ≃ Fin (ID.length + 1) := finCongr (by simp)
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [e, List.getElem_append_left i.isLt]
  · simp [e]

section Scheme

variable (P : PairingGroupFamily)

/-- Master public key of the asymmetric BBG '05 HIBE scheme of max depth `ℓ`:
`u₁ = α • g₁`, `g₂ = β • g₀`, and `h₀, h₁, …, h_ℓ` in both `G₀` (for delegation) and `G₁`
(for encryption). -/
structure BBGMPK (d : P.G₀.Desc) (ℓ : ℕ) where
  /-- `α • g₁ ∈ G₁`. -/
  u₁ : P.G₁.Carrier d
  /-- `β • g₀ ∈ G₀`. -/
  g₂ : P.G₀.Carrier d
  /-- `δ • g₀ ∈ G₀` (for delegation). -/
  h₀Zero : P.G₀.Carrier d
  /-- `i ↦ h_i • g₀ ∈ G₀` (for delegation). -/
  hsZero : Fin ℓ → P.G₀.Carrier d
  /-- `δ • g₁ ∈ G₁` (for encryption). -/
  h₀One : P.G₁.Carrier d
  /-- `i ↦ h_i • g₁ ∈ G₁` (for encryption). -/
  hsOne : Fin ℓ → P.G₁.Carrier d

/-- Master secret key `(α, β, δ, h)` of the BBG '05 HIBE scheme of max depth `ℓ`. -/
structure BBGMSK (d : P.G₀.Desc) (ℓ : ℕ) where
  /-- Master exponent `α`. -/
  α : ZMod (P.G₀.order d)
  /-- Master exponent `β`. -/
  β : ZMod (P.G₀.order d)
  /-- Base hash exponent `δ`. -/
  δ : ZMod (P.G₀.order d)
  /-- Per-level hash exponents `h_0, …, h_{ℓ - 1}`. -/
  h : Fin ℓ → ZMod (P.G₀.order d)

/-- Hierarchical secret key `(a₀, a₁, bs)` in `G₀`. For an identity of depth `k ≤ ℓ`, `bs` has
length `ℓ - k` with `bs[j] = (r * h (k + j)) • g₀`. -/
@[ext]
structure BBGSK (d : P.G₀.Desc) where
  /-- Primary decryption component `(α * β + r * bbgIdSum δ h ID) • g₀`. -/
  a₀ : P.G₀.Carrier d
  /-- Randomness component `r • g₀`. -/
  a₁ : P.G₀.Carrier d
  /-- Delegation tail components `(r * h (k + j)) • g₀` for `0 ≤ j < ℓ - k`. -/
  bs : List (P.G₀.Carrier d)

instance (d : P.G₀.Desc) : DecidableEq (BBGSK P d) := fun x y =>
  decidable_of_iff (x.a₀ = y.a₀ ∧ x.a₁ = y.a₁ ∧ x.bs = y.bs)
    ⟨fun ⟨h₀, h₁, h₂⟩ => BBGSK.ext h₀ h₁ h₂, fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- Constant-size BBG '05 ciphertext `(c₀, c₁, c₂) ∈ G₁ × G₁ × G_T`: **always 3 group elements**
regardless of the maximum hierarchy depth `ℓ` or identity depth `k`. -/
@[ext]
structure BBGCT (d : P.G₀.Desc) where
  /-- Ephemeral base component `s • g₁ ∈ G₁`. -/
  c₀ : P.G₁.Carrier d
  /-- Identity-hash component `s • bbgHash₁ mpk ID ∈ G₁`. -/
  c₁ : P.G₁.Carrier d
  /-- Masked message component `s • e(mpk.g₂, mpk.u₁) + m ∈ G_T`. -/
  c₂ : P.GT.Carrier d

instance (d : P.G₀.Desc) : DecidableEq (BBGCT P d) := fun x y =>
  decidable_of_iff (x.c₀ = y.c₀ ∧ x.c₁ = y.c₁ ∧ x.c₂ = y.c₂)
    ⟨fun ⟨h₀, h₁, h₂⟩ => BBGCT.ext h₀ h₁ h₂, fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- The `G₀`-side identity hash `h₀Zero + ∑_{i < ID.length} ID[i] • hsZero i` computed from
`mpk`. -/
@[expose] def bbgHash₀ {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) : P.G₀.Carrier d :=
  mpk.h₀Zero + ∑ i : Fin ID.length, ID[i] • (if hi : i.val < ℓ then mpk.hsZero ⟨i.val, hi⟩ else 0)

/-- The `G₁`-side identity hash `h₀One + ∑_{i < ID.length} ID[i] • hsOne i` computed from `mpk`. -/
@[expose] def bbgHash₁ {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) : P.G₁.Carrier d :=
  mpk.h₀One + ∑ i : Fin ID.length, ID[i] • (if hi : i.val < ℓ then mpk.hsOne ⟨i.val, hi⟩ else 0)

/-- Derive the master public key from a master secret key `msk`. -/
@[expose] def bbgMPKOf {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ) : BBGMPK P d ℓ where
  u₁ := msk.α • P.G₁.generator d
  g₂ := msk.β • P.G₀.generator d
  h₀Zero := msk.δ • P.G₀.generator d
  hsZero i := msk.h i • P.G₀.generator d
  h₀One := msk.δ • P.G₁.generator d
  hsOne i := msk.h i • P.G₁.generator d

/-- Deterministic BBG '05 key generation for `ID` with randomness `r`. -/
@[expose] def bbgSecretKey {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (r : ZMod (P.G₀.order d)) : BBGSK P d where
  a₀ := (msk.α * msk.β + r * bbgIdSum msk.δ msk.h ID) • P.G₀.generator d
  a₁ := r • P.G₀.generator d
  bs := (List.range (ℓ - ID.length)).map fun j =>
    if hj : ID.length + j < ℓ then
      (r * msk.h ⟨ID.length + j, hj⟩) • P.G₀.generator d
    else 0

/-- Deterministic BBG '05 delegation from `ID` to `ID ++ [idNext]` with rerandomization `t`,
using **only** `mpk` and `sk` (never `msk`). -/
@[expose] def bbgDelegateDet {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (sk : BBGSK P d)
    (idNext t : ZMod (P.G₀.order d)) : BBGSK P d where
  a₀ := sk.a₀ + idNext • sk.bs.headD 0 +
    t • (bbgHash₀ P mpk ID +
      idNext • (if h : ID.length < ℓ then mpk.hsZero ⟨ID.length, h⟩ else 0))
  a₁ := sk.a₁ + t • P.G₀.generator d
  bs := List.zipWith (fun bⱼ hⱼ => bⱼ + t • hⱼ) sk.bs.tail
    ((List.range (ℓ - (ID.length + 1))).map fun j =>
      if hj : ID.length + 1 + j < ℓ then mpk.hsZero ⟨ID.length + 1 + j, hj⟩ else 0)

/-- Constant-size (3-element) BBG '05 encryption of `m ∈ G_T` to `ID` with randomness `s`. -/
@[expose] def bbgCiphertext {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (s : ZMod (P.G₀.order d))
    (m : P.GT.Carrier d) : BBGCT P d where
  c₀ := s • P.G₁.generator d
  c₁ := s • bbgHash₁ P mpk ID
  c₂ := s • P.pair d mpk.g₂ mpk.u₁ + m

/-- Constant-time (2-pairing) BBG '05 decryption: `ct.c₂ - (e(sk.a₀, ct.c₀) - e(sk.a₁, ct.c₁))`. -/
@[expose] def bbgDecrypt {d : P.G₀.Desc} (sk : BBGSK P d) (ct : BBGCT P d) : P.GT.Carrier d :=
  ct.c₂ - (P.pair d sk.a₀ ct.c₀ - P.pair d sk.a₁ ct.c₁)

/-- The typed BBG '05 HIBE scheme over group `d` with maximum depth `ℓ`, using exact uniform
exponent sampling in `ZMod q`. -/
@[expose] noncomputable def bbgTypedHIBE (d : P.G₀.Desc) (ℓ : ℕ) :
    HIBE (BBGMPK P d ℓ) (BBGMSK P d ℓ) (ZMod (P.G₀.order d)) (BBGSK P d)
      (P.GT.Carrier d) (BBGCT P d) where
  setup := do
    let α ← ProbComp.uniform (ZMod (P.G₀.order d))
    let β ← ProbComp.uniform (ZMod (P.G₀.order d))
    let δ ← ProbComp.uniform (ZMod (P.G₀.order d))
    let h ← ProbComp.uniform (Fin ℓ → ZMod (P.G₀.order d))
    let msk : BBGMSK P d ℓ := ⟨α, β, δ, h⟩
    return (bbgMPKOf P msk, msk)
  keyGen msk ID := (fun r => bbgSecretKey P msk ID r) <$> ProbComp.uniform (ZMod (P.G₀.order d))
  delegate mpk ID sk idNext :=
    (fun t => bbgDelegateDet P mpk ID sk idNext t) <$> ProbComp.uniform (ZMod (P.G₀.order d))
  encrypt mpk ID m :=
    (fun s => bbgCiphertext P mpk ID s m) <$> ProbComp.uniform (ZMod (P.G₀.order d))
  decrypt sk ct := some (bbgDecrypt P sk ct)

/-! #### Algebraic identities, correctness, and delegation rerandomization -/

/-- `bbgHash₀` under `bbgMPKOf msk` equals `bbgIdSum msk.δ msk.h ID • g₀`. -/
theorem bbgHash₀_mpkOf {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) :
    bbgHash₀ P (bbgMPKOf P msk) ID = bbgIdSum msk.δ msk.h ID • P.G₀.generator d := by
  unfold bbgHash₀ bbgMPKOf bbgIdSum
  rw [add_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [mul_smul]

/-- `bbgHash₁` under `bbgMPKOf msk` equals `bbgIdSum msk.δ msk.h ID • g₁`. -/
theorem bbgHash₁_mpkOf {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) :
    bbgHash₁ P (bbgMPKOf P msk) ID = bbgIdSum msk.δ msk.h ID • P.G₁.generator d := by
  unfold bbgHash₁ bbgMPKOf bbgIdSum
  rw [add_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [mul_smul]

/-- Decrypting a ciphertext for `ID₂` with a secret key for `ID₁` recovers `m` whenever the two
identities share the same `bbgIdSum`. -/
theorem bbgDecrypt_ciphertext_of_idSum_eq {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    {ID₁ ID₂ : List (ZMod (P.G₀.order d))}
    (hsum : bbgIdSum msk.δ msk.h ID₁ = bbgIdSum msk.δ msk.h ID₂)
    (r s : ZMod (P.G₀.order d)) (m : P.GT.Carrier d) :
    bbgDecrypt P (bbgSecretKey P msk ID₁ r)
      (bbgCiphertext P (bbgMPKOf P msk) ID₂ s m) = m := by
  simp only [bbgDecrypt, bbgSecretKey, bbgCiphertext, hsum]
  rw [bbgHash₁_mpkOf]
  simp only [bbgMPKOf, smul_smul, P.pair_smul_generator_smul_generator]
  have hcancel : (s * (msk.β * msk.α)) • P.GT.generator d -
      (((msk.α * msk.β + r * bbgIdSum msk.δ msk.h ID₂) * s) • P.GT.generator d -
        (r * (s * bbgIdSum msk.δ msk.h ID₂)) • P.GT.generator d) = 0 := by
    rw [← sub_smul, ← sub_smul]
    exact (congrArg (· • P.GT.generator d) (by ring)).trans (zero_smul _ _)
  rw [add_sub_right_comm, hcancel, zero_add]

/-- **Exact decryption at all depths**: for every identity `ID`, decrypting a ciphertext for `ID`
with a key for `ID` recovers `m`. -/
theorem bbgDecrypt_ciphertext {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (r s : ZMod (P.G₀.order d)) (m : P.GT.Carrier d) :
    bbgDecrypt P (bbgSecretKey P msk ID r)
      (bbgCiphertext P (bbgMPKOf P msk) ID s m) = m :=
  bbgDecrypt_ciphertext_of_idSum_eq P msk rfl r s m

/-- **Why `BBGValidID` forbids `0` components**: a secret key for `ID ++ [0]` (which is **not** a
prefix of `ID`) decrypts any ciphertext encrypted to `ID`. -/
theorem bbg_zero_component_collision {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (r s : ZMod (P.G₀.order d)) (m : P.GT.Carrier d) :
    ¬ (ID ++ [0] <+: ID) ∧
      bbgDecrypt P (bbgSecretKey P msk (ID ++ [0]) r)
        (bbgCiphertext P (bbgMPKOf P msk) ID s m) = m :=
  ⟨fun hp => by have := hp.length_le; simp at this,
    bbgDecrypt_ciphertext_of_idSum_eq P msk (by simp [bbgIdSum_append_singleton]) r s m⟩

/-- **Deterministic delegation**: delegating a secret key for `ID` (randomness `r`) to
`ID ++ [idNext]` with rerandomization `t` produces the exact secret key for `ID ++ [idNext]` with
randomness `r + t`. -/
theorem bbg_delegateDet_eq_secretKey {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (hID : ID.length < ℓ)
    (r idNext t : ZMod (P.G₀.order d)) :
    bbgDelegateDet P (bbgMPKOf P msk) ID (bbgSecretKey P msk ID r) idNext t =
      bbgSecretKey P msk (ID ++ [idNext]) (r + t) := by
  have hlen : ℓ - ID.length = (ℓ - (ID.length + 1)) + 1 := by omega
  refine BBGSK.ext ?_ ?_ ?_
  · simp only [bbgDelegateDet, bbgSecretKey, bbgIdSum_append_singleton, hID, ↓reduceDIte]
    rw [bbgHash₀_mpkOf]
    have hhead : ((List.range (ℓ - ID.length)).map fun j =>
        if hj : ID.length + j < ℓ then (r * msk.h ⟨ID.length + j, hj⟩) • P.G₀.generator d
        else 0).headD 0 = (r * msk.h ⟨ID.length, hID⟩) • P.G₀.generator d := by
      rw [hlen, List.range_succ_eq_map]
      simp [hID]
    rw [hhead]
    simp only [bbgMPKOf, smul_smul, ← add_smul]
    exact congrArg (· • P.G₀.generator d) (by ring)
  · simp only [bbgDelegateDet, bbgSecretKey, add_smul]
  · simp only [bbgDelegateDet, bbgSecretKey, bbgMPKOf, List.length_append, List.length_singleton]
    rw [hlen, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    simp only [List.length_zipWith, List.length_map, List.length_range, min_self] at hi₁
    have hik : ID.length + 1 + i < ℓ := by omega
    have hik' : ID.length + (i + 1) < ℓ := by omega
    have hfin : (⟨ID.length + (i + 1), hik'⟩ : Fin ℓ) = ⟨ID.length + 1 + i, hik⟩ :=
      Fin.ext (by dsimp; omega)
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, Function.comp_apply,
      hik, hik', ↓reduceDIte, hfin, smul_smul, ← add_smul]
    exact congrArg (· • P.G₀.generator d) (by ring)

/-- **Delegation rerandomization (fixed parent randomness)**: for any fixed parent randomness `r`,
the output distribution of `delegate` on `bbgSecretKey msk ID r` is **identical** (`PMF` equality)
to fresh `keyGen` on `ID ++ [idNext]`. -/
theorem bbg_delegate_dist_eq_keyGen_of_r (d : P.G₀.Desc) {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (hID : ID.length < ℓ)
    (r idNext : ZMod (P.G₀.order d)) :
    ProbComp.eval
        ((bbgTypedHIBE P d ℓ).delegate (bbgMPKOf P msk) ID (bbgSecretKey P msk ID r) idNext) =
      ProbComp.eval ((bbgTypedHIBE P d ℓ).keyGen msk (ID ++ [idNext])) := by
  simp only [bbgTypedHIBE, pmf_norm, ProbComp.eval_uniform]
  relabel_uniform (Equiv.addLeft r) with t
  exact bbg_delegateDet_eq_secretKey P msk ID hID r idNext t

private theorem bbg_delegate_dist_eq_keyGen (d : P.G₀.Desc) {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (hID : ID.length < ℓ)
    (idNext : ZMod (P.G₀.order d)) :
    ProbComp.eval (do
        let sk ← (bbgTypedHIBE P d ℓ).keyGen msk ID
        (bbgTypedHIBE P d ℓ).delegate (bbgMPKOf P msk) ID sk idNext) =
      ProbComp.eval ((bbgTypedHIBE P d ℓ).keyGen msk (ID ++ [idNext])) := by
  simp only [bbgTypedHIBE, pmf_norm, ProbComp.eval_uniform]
  drop_uniform with r
  simpa only [bbgTypedHIBE, pmf_norm, ProbComp.eval_uniform] using
    bbg_delegate_dist_eq_keyGen_of_r P d msk ID hID r idNext

/-- **Iterated delegation rerandomization**: sampling a key via `keyGen` and running any chain of
`delegate` calls yields the exact same `PMF` as fresh `keyGen` on `ID ++ ext`. -/
theorem bbg_delegateChain_dist_eq_keyGen (d : P.G₀.Desc) {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID ext : List (ZMod (P.G₀.order d))) (hlen : (ID ++ ext).length ≤ ℓ) :
    ProbComp.eval (do
        let sk ← (bbgTypedHIBE P d ℓ).keyGen msk ID
        (bbgTypedHIBE P d ℓ).delegateChain (bbgMPKOf P msk) ID sk ext) =
      ProbComp.eval ((bbgTypedHIBE P d ℓ).keyGen msk (ID ++ ext)) := by
  induction ext generalizing ID with
  | nil => simp [HIBE.delegateChain]
  | cons x xs ih =>
    have hIDlt : ID.length < ℓ := by
      simp at hlen
      omega
    have hlen' : ((ID ++ [x]) ++ xs).length ≤ ℓ := by simpa [List.append_assoc] using hlen
    calc ProbComp.eval (do
            let sk ← (bbgTypedHIBE P d ℓ).keyGen msk ID
            (bbgTypedHIBE P d ℓ).delegateChain (bbgMPKOf P msk) ID sk (x :: xs))
        = (ProbComp.eval (do
            let sk ← (bbgTypedHIBE P d ℓ).keyGen msk ID
            (bbgTypedHIBE P d ℓ).delegate (bbgMPKOf P msk) ID sk x)).bind (fun sk' =>
            ProbComp.eval ((bbgTypedHIBE P d ℓ).delegateChain (bbgMPKOf P msk)
              (ID ++ [x]) sk' xs)) := by
          simp only [HIBE.delegateChain, pmf_norm]
      _ = ProbComp.eval (do
            let sk' ← (bbgTypedHIBE P d ℓ).keyGen msk (ID ++ [x])
            (bbgTypedHIBE P d ℓ).delegateChain (bbgMPKOf P msk) (ID ++ [x]) sk' xs) := by
          rw [bbg_delegate_dist_eq_keyGen P d msk ID hIDlt x, ProbComp.eval_bind]
      _ = ProbComp.eval ((bbgTypedHIBE P d ℓ).keyGen msk (ID ++ x :: xs)) := by
          simpa [List.append_assoc] using ih (ID ++ [x]) hlen'

private theorem mem_support_delegateChain_of_secretKey (d : P.G₀.Desc) {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID ext : List (ZMod (P.G₀.order d))) (hlen : (ID ++ ext).length ≤ ℓ)
    (r : ZMod (P.G₀.order d)) {sk' : BBGSK P d}
    (hsk' : sk' ∈ (ProbComp.eval
      ((bbgTypedHIBE P d ℓ).delegateChain (bbgMPKOf P msk) ID
        (bbgSecretKey P msk ID r) ext)).support) :
    ∃ r', sk' = bbgSecretKey P msk (ID ++ ext) r' := by
  induction ext generalizing ID r with
  | nil =>
    supp_cases hsk' [HIBE.delegateChain]
    exact ⟨r, by simp⟩
  | cons x xs ih =>
    supp_cases hsk' [HIBE.delegateChain] with ⟨sk₁, hsk₁, hsk₂⟩
    supp_cases hsk₁ [bbgTypedHIBE] with ⟨t, rfl⟩
    have hIDlt : ID.length < ℓ := by
      simp at hlen
      omega
    rw [bbg_delegateDet_eq_secretKey P msk ID hIDlt r x t] at hsk₂
    have hlen' : ((ID ++ [x]) ++ xs).length ≤ ℓ := by simpa [List.append_assoc] using hlen
    obtain ⟨r', hr'⟩ := ih (ID ++ [x]) hlen' (r + t) hsk₂
    exact ⟨r', by simpa [List.append_assoc] using hr'⟩

/-- **Multi-hop delegation correctness**: decrypting after an arbitrary chain of `delegate` calls
always returns `some m` (specializing via `HIBE.DelegateCorrect.correct` to all-depths
key-generation correctness). -/
theorem bbg_delegate_correct (d : P.G₀.Desc) (ℓ : ℕ) :
    (bbgTypedHIBE P d ℓ).DelegateCorrect (fun ID => ID.length ≤ ℓ) := by
  intro keys hkeys
  supp_cases hkeys [bbgTypedHIBE] with ⟨α, β, δ, h, rfl⟩
  intro ID ext _ hlen m sk hsk sk' hsk' c hc
  supp_cases hsk [bbgTypedHIBE] with ⟨r, rfl⟩
  supp_cases hc [bbgTypedHIBE] with ⟨s, rfl⟩
  obtain ⟨r', rfl⟩ := mem_support_delegateChain_of_secretKey P d ⟨α, β, δ, h⟩ ID ext hlen r hsk'
  exact congrArg some (bbgDecrypt_ciphertext P ⟨α, β, δ, h⟩ (ID ++ ext) r' s m)

end Scheme

end Cslib.Crypto.BBGHIBE
