/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.Int.ZPowMod
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Crypto.Protocols.ThresholdRSA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Tactic.RealizePPT
import Mathlib.FieldTheory.Finite.Basic

/-!
# Word-level Shoup `2Δ`-scaled threshold RSA scheme and polynomial-time certificates

This module formalizes word-level encodings, executable polynomial-time algorithms, uniform strict
polynomial-time certificates, and algebraic completeness bridges from
`CslibFrontier/Crypto/Protocols/ThresholdRSA.lean` for the unverified-share core of Victor Shoup's
`2Δ`-scaled threshold RSA signature scheme (after `[Shoup2000Threshold]`; verification keys and
Chaum–Pedersen share-validity proofs remain open under `#5293`).

## Main definitions

* `Cslib.Crypto.ThresholdRSA.ThresholdRSAPublicKey`, `encThresholdRSAPublicKey`: public RSA key
  `(N, e)` bundled with unary party count `parties` and threshold `threshold`.
* `Cslib.Crypto.ThresholdRSA.ThresholdKeyShare`, `encThresholdKeyShare`: party index and integer
  secret share.
* `Cslib.Crypto.ThresholdRSA.ThresholdPartialSig`, `encThresholdPartialSig`: party index and partial
  signature value modulo `N`.
* `Cslib.Crypto.ThresholdRSA.ThresholdRSASig`, `encThresholdRSASig`: extracted RSA signature word.
* `Cslib.Crypto.ThresholdRSA.ThresholdCoalition`, `encThresholdCoalition`: coalition index list.
* `Cslib.Crypto.ThresholdRSA.thresholdPartialSignWord`,
  `Cslib.Crypto.ThresholdRSA.thresholdCombineWord`,
  `Cslib.Crypto.ThresholdRSA.thresholdExtractSigWord`,
  `Cslib.Crypto.ThresholdRSA.thresholdVerifyWord`: total polynomial-time word algorithms for
  partial signing, Shoup combination, Bézout signature extraction, and verification.

## Main results

* `Cslib.Crypto.ThresholdRSA.computableInPolyTime_thresholdPartialSignWord`,
  `Cslib.Crypto.ThresholdRSA.computableInPolyTime_thresholdCombineWord`,
  `Cslib.Crypto.ThresholdRSA.computableInPolyTime_thresholdExtractSigWord`,
  `Cslib.Crypto.ThresholdRSA.computableInPolyTime_thresholdVerifyWord`: polynomial-time
  certificates for all four scheme algorithms on arbitrary words.
* `Cslib.Crypto.ThresholdRSA.thresholdVerifyWord_thresholdExtractSigWord`,
  `Cslib.Crypto.ThresholdRSA.thresholdExtractSigWord_eq_pow_secret`: end-to-end word-level
  bridges to `Protocols.ThresholdRSA.thresholdRSA_shoup_zmodUnits` and
  `Protocols.ThresholdRSA.thresholdRSA_shoup_zmodUnits_eq_pow`.
-/

public section

namespace Cslib.Crypto.ThresholdRSA

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Protocols.ThresholdRSA

/-! ### 1. Word-level structures and `enc_structure` encodings -/

/-- Public parameters of Shoup's `2Δ`-scaled threshold RSA scheme: the RSA public key `(N, e)`,
total number of parties `parties`, and signing threshold `threshold`. -/
structure ThresholdRSAPublicKey where
  /-- Underlying RSA public key `(N, e)`. -/
  rsa : RSAPublicKey
  /-- Number of signing servers `n` (encoded in unary). -/
  parties : ℕ
  /-- Signing threshold `t` (encoded in unary). -/
  threshold : ℕ

/-- Encoding of `ThresholdRSAPublicKey`: framed `encRSAPublicKey`, unary `parties`, and unary
`threshold`. -/
enc_structure encThresholdRSAPublicKey : ThresholdRSAPublicKey where
  rsa : encRSAPublicKey, parties : encUnary, threshold : encUnary

/-- A server's partial secret-key share: party index `0 ≤ index < parties` and share `share`. -/
structure ThresholdKeyShare where
  /-- Server index (encoded in unary). -/
  index : ℕ
  /-- Secret share integer value (encoded in binary sign-magnitude). -/
  share : ℤ
  deriving DecidableEq, Repr

/-- Encoding of `ThresholdKeyShare`: unary `index` and binary sign-magnitude `share`. -/
enc_structure encThresholdKeyShare : ThresholdKeyShare where
  index : encUnary, share : encIntBin

/-- A partial signature issued by server `index` on a message digest. -/
structure ThresholdPartialSig where
  /-- Server index (encoded in unary). -/
  index : ℕ
  /-- Partial signature residue modulo `N` (encoded in binary). -/
  value : ℕ
  deriving DecidableEq, Repr

/-- Encoding of `ThresholdPartialSig`: unary `index` and binary `value`. -/
enc_structure encThresholdPartialSig : ThresholdPartialSig where
  index : encUnary, value : encNat

/-- A combined/extracted threshold RSA signature residue. -/
structure ThresholdRSASig where
  /-- Extracted RSA signature value modulo `N`. -/
  value : ℕ
  deriving DecidableEq, Repr

/-- Encoding of `ThresholdRSASig`: binary `value`. -/
enc_structure encThresholdRSASig : ThresholdRSASig where
  value : encNat

/-- A coalition of party indices participating in signing or corrupted in security games. -/
structure ThresholdCoalition where
  /-- List of participating or corrupted server indices (encoded in unary). -/
  indices : List ℕ
  deriving DecidableEq, Repr

/-- Framed list encoding of unary party indices. -/
abbrev encUnaryList : List ℕ ↪ List Bool := encList encUnary

/-- Encoding of `ThresholdCoalition`: framed list of unary indices. -/
enc_structure encThresholdCoalition : ThresholdCoalition where
  indices : encUnaryList

/-! ### 2. List-indexed integer Lagrange weights and scheme word algorithms -/

/-- List-indexed Lagrange numerator product `∏ j ∈ indices \ {i}, (j + 1 : ℤ)`. -/
@[expose] def lagrangeNumList (indices : List ℕ) (i : ℕ) : ℤ :=
  ((indices.filter (fun j => j != i)).map (fun (j : ℕ) => (j : ℤ) + 1)).prod

/-- List-indexed Lagrange denominator product `∏ j ∈ indices \ {i}, (j - i : ℤ)`. -/
@[expose] def lagrangeDenomList (indices : List ℕ) (i : ℕ) : ℤ :=
  ((indices.filter (fun j => j != i)).map (fun (j : ℕ) => (j : ℤ) - (i : ℤ))).prod

/-- List-indexed integer-cleared Lagrange weight at `0`: `((n! : ℤ) / denom) * num`. -/
@[expose] def lagrangeIntList (n : ℕ) (indices : List ℕ) (i : ℕ) : ℤ :=
  ((Nat.factorial n : ℤ) / lagrangeDenomList indices i) * lagrangeNumList indices i

private theorem finset_prod_fin_eq_list_map_prod {n : ℕ} {indices : List ℕ}
    (hnodup : indices.Nodup) (hbound : ∀ j ∈ indices, j < n) {S : Finset (Fin n)}
    (hS : ∀ j : Fin n, j ∈ S ↔ j.val ∈ indices) (i : Fin n) (f : ℕ → ℤ) :
    ((indices.filter (fun j => j != i.val)).map f).prod = ∏ j ∈ S.erase i, f j.val := by
  have hfnodup : (indices.filter (fun j => j != i.val)).Nodup := hnodup.filter _
  rw [← List.prod_toFinset f hfnodup]
  have himg : (indices.filter (fun j => j != i.val)).toFinset = (S.erase i).image Fin.val := by
    ext k
    simp only [List.mem_toFinset, List.mem_filter, bne_iff_ne, ne_eq, Finset.mem_image,
      Finset.mem_erase]
    constructor
    · rintro ⟨hkmem, hkne⟩
      refine ⟨⟨k, hbound k hkmem⟩, ⟨fun h => hkne (congrArg Fin.val h), (hS _).mpr hkmem⟩, rfl⟩
    · rintro ⟨j, ⟨hjne, hjS⟩, rfl⟩
      exact ⟨(hS j).mp hjS, fun h => hjne (Fin.ext h)⟩
  rw [himg, Finset.prod_image fun a _ b _ h => Fin.ext h]

private theorem lagrangeNumList_eq {n : ℕ} {indices : List ℕ} (hnodup : indices.Nodup)
    (hbound : ∀ j ∈ indices, j < n) {S : Finset (Fin n)}
    (hS : ∀ j : Fin n, j ∈ S ↔ j.val ∈ indices) (i : Fin n) :
    lagrangeNumList indices i.val = lagrangeNum n S i :=
  finset_prod_fin_eq_list_map_prod hnodup hbound hS i (fun j => (j : ℤ) + 1)

private theorem lagrangeDenomList_eq {n : ℕ} {indices : List ℕ} (hnodup : indices.Nodup)
    (hbound : ∀ j ∈ indices, j < n) {S : Finset (Fin n)}
    (hS : ∀ j : Fin n, j ∈ S ↔ j.val ∈ indices) (i : Fin n) :
    lagrangeDenomList indices i.val = lagrangeDenom n S i :=
  finset_prod_fin_eq_list_map_prod hnodup hbound hS i (fun j => (j : ℤ) - (i.val : ℤ))

private theorem lagrangeIntList_eq {n : ℕ} {indices : List ℕ} (hnodup : indices.Nodup)
    (hbound : ∀ j ∈ indices, j < n) {S : Finset (Fin n)}
    (hS : ∀ j : Fin n, j ∈ S ↔ j.val ∈ indices) (i : Fin n) :
    lagrangeIntList n indices i.val = lagrangeInt n S i := by
  unfold lagrangeIntList lagrangeInt
  rw [lagrangeDenomList_eq hnodup hbound hS i, lagrangeNumList_eq hnodup hbound hS i]

/-- Shoup `2Δ`-scaled partial signing on words: computes `digest ^ (2 * n! * sk.share) mod N`. -/
@[expose] def thresholdPartialSignWord (pk : ThresholdRSAPublicKey) (sk : ThresholdKeyShare)
    (digest : ℕ) : ThresholdPartialSig :=
  ⟨sk.index, zpowMod pk.rsa.N digest (2 * (Nat.factorial pk.parties : ℤ) * sk.share)⟩

/-- Look up party `i`'s partial signature value in `partials`, returning `0` if absent. -/
@[expose] def partialSigLookup (partials : List ThresholdPartialSig) (i : ℕ) : ℕ :=
  ((partials.find? (fun p => p.index == i)).map (fun p => p.value)).getD 0

/-- Shoup `2Δ`-scaled partial signature combination across a coalition `coalition`. -/
@[expose] def thresholdCombineWord (pk : ThresholdRSAPublicKey) (coalition : ThresholdCoalition)
    (partials : List ThresholdPartialSig) : ℕ :=
  coalition.indices.foldl
    (fun acc i =>
      if pk.rsa.N = 0 then 0
      else acc * zpowMod pk.rsa.N (partialSigLookup partials i)
        (2 * lagrangeIntList pk.parties coalition.indices i) % pk.rsa.N)
    (if pk.rsa.N = 0 then 0 else 1 % pk.rsa.N)

/-- Bézout signature extraction on words: given `combined = w` and `digest = x` with
`w ^ e ≡ x ^ (4 * n! ^ 2) [MOD N]`, extracts `y` satisfying `y ^ e ≡ x [MOD N]`. -/
@[expose] def thresholdExtractSigWord (pk : ThresholdRSAPublicKey) (combined digest : ℕ) :
    ThresholdRSASig :=
  let c := 4 * Nat.factorial pk.parties ^ 2
  if pk.rsa.N = 0 then ⟨0⟩
  else if pk.rsa.e = 1 then ⟨digest % pk.rsa.N⟩
  else
    let u := BinaryGcd.modInv c pk.rsa.e
    let k := (c * u - 1) / pk.rsa.e
    ⟨powMod pk.rsa.N combined u *
      powMod pk.rsa.N (BinaryGcd.modInv digest pk.rsa.N) k % pk.rsa.N⟩

/-- Word-level threshold RSA verification on digest `digest`: accepts iff `0 < N`, `sig.value < N`,
and `sig.value ^ e % N = digest % N`. -/
@[expose] def thresholdVerifyWord (pk : ThresholdRSAPublicKey) (digest : ℕ)
    (sig : ThresholdRSASig) : Bool :=
  decide (0 < pk.rsa.N ∧ sig.value < pk.rsa.N ∧
    rsaEval pk.rsa.N pk.rsa.e sig.value = digest % pk.rsa.N)

/-! ### 3. Polynomial-time certificates for word algorithms -/

attribute [local fun_prop] computableInPolyTime_powMod ComputableInPolyTime.binary_modInv'

@[local fun_prop]
private theorem computableInPolyTime_lagrangeNumList {α : Type} {enc : α ↪ List Bool}
    {indices : α → List ℕ} {i : α → ℕ}
    (hindices : ComputableInPolyTime indices enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => lagrangeNumList (indices a) (i a)) enc encIntBin := by
  realize_ppt [lagrangeNumList]

@[local fun_prop]
private theorem computableInPolyTime_lagrangeDenomList {α : Type} {enc : α ↪ List Bool}
    {indices : α → List ℕ} {i : α → ℕ}
    (hindices : ComputableInPolyTime indices enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => lagrangeDenomList (indices a) (i a)) enc encIntBin := by
  realize_ppt [lagrangeDenomList]

@[local fun_prop]
private theorem computableInPolyTime_lagrangeIntList {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {indices : α → List ℕ} {i : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hindices : ComputableInPolyTime indices enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => lagrangeIntList (n a) (indices a) (i a)) enc encIntBin := by
  realize_ppt [lagrangeIntList]

@[local fun_prop]
private theorem computableInPolyTime_partialSigLookup {α : Type} {enc : α ↪ List Bool}
    {partials : α → List ThresholdPartialSig} {i : α → ℕ}
    (hp : ComputableInPolyTime partials enc (encList encThresholdPartialSig))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => partialSigLookup (partials a) (i a)) enc encNat := by
  realize_ppt [partialSigLookup]

/-- `thresholdPartialSignWord` is computable in polynomial time. -/
@[fun_prop, program_certificate] theorem computableInPolyTime_thresholdPartialSignWord :
    ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × ThresholdKeyShare × ℕ =>
        thresholdPartialSignWord p.1 p.2.1 p.2.2)
      (encProd encThresholdRSAPublicKey (encProd encThresholdKeyShare encNat))
      encThresholdPartialSig := by
  realize_ppt [thresholdPartialSignWord]

/-- `thresholdCombineWord` is computable in polynomial time. -/
@[fun_prop, program_certificate] theorem computableInPolyTime_thresholdCombineWord :
    ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × ThresholdCoalition × List ThresholdPartialSig =>
        thresholdCombineWord p.1 p.2.1 p.2.2)
      (encProd encThresholdRSAPublicKey
        (encProd encThresholdCoalition (encList encThresholdPartialSig)))
      encNat := by
  let E := encProd encThresholdRSAPublicKey
    (encProd encThresholdCoalition (encList encThresholdPartialSig))
  unfold thresholdCombineWord
  refine ComputableInPolyTime.foldlWith_nat_le (encP := E) (encA := encUnary) (par := id)
    (step := fun (p : ThresholdRSAPublicKey × ThresholdCoalition × List ThresholdPartialSig)
      acc i =>
      if p.1.rsa.N = 0 then 0
      else acc * zpowMod p.1.rsa.N (partialSigLookup p.2.2 i)
        (2 * lagrangeIntList p.1.parties p.2.1.indices i) % p.1.rsa.N)
    (list := fun p => p.2.1.indices) (init := fun p => if p.1.rsa.N = 0 then 0 else 1 % p.1.rsa.N)
    (bound := fun p => p.1.rsa.N)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) ?_ ?_
  · intro p
    split_ifs with h0
    · exact Nat.zero_le _
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le
  · intro p acc i _ _
    split_ifs with h0
    · exact Nat.zero_le _
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le

/-- `thresholdExtractSigWord` is computable in polynomial time. -/
@[fun_prop, program_certificate] theorem computableInPolyTime_thresholdExtractSigWord :
    ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × ℕ × ℕ => thresholdExtractSigWord p.1 p.2.1 p.2.2)
      (encProd encThresholdRSAPublicKey (encProd encNat encNat)) encThresholdRSASig := by
  simp only [thresholdExtractSigWord, pow_two]
  realize_ppt

/-- `thresholdVerifyWord` is computable in polynomial time. -/
@[fun_prop, program_certificate] theorem computableInPolyTime_thresholdVerifyWord :
    ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × ℕ × ThresholdRSASig => thresholdVerifyWord p.1 p.2.1 p.2.2)
      (encProd encThresholdRSAPublicKey (encProd encNat encThresholdRSASig)) encBool := by
  have hrew : (fun p : ThresholdRSAPublicKey × ℕ × ThresholdRSASig =>
      thresholdVerifyWord p.1 p.2.1 p.2.2) =
      fun p => decide (0 < p.1.rsa.N) && decide (p.2.2.value < p.1.rsa.N) &&
        decide ((if p.1.rsa.N = 0 then 0 else powMod p.1.rsa.N p.2.2.value p.1.rsa.e) =
          p.2.1 % p.1.rsa.N) := by
    funext p
    unfold thresholdVerifyWord rsaEval
    by_cases h0 : p.1.rsa.N = 0 <;> simp [h0, powMod_of_ne_zero, Bool.and_assoc]
  rw [hrew]
  realize_ppt

/-! ### 4. Algebraic completeness and equivalence bridges to `Protocols.ThresholdRSA` -/

/-- `thresholdPartialSignWord` computes the canonical `(ZMod N)ˣ` residue of `partialSigShoup`. -/
theorem thresholdPartialSignWord_eq_partialSigShoup {N : ℕ} [NeZero N] (pk : ThresholdRSAPublicKey)
    (hN : pk.rsa.N = N) (i : ℕ) (s : ℤ) (x : (ZMod N)ˣ) :
    (thresholdPartialSignWord pk ⟨i, s⟩ (x : ZMod N).val).value =
      ((partialSigShoup pk.parties x s : (ZMod N)ˣ) : ZMod N).val := by
  subst hN
  exact zpowMod_unit x _

private theorem foldl_combineStep_eq {pk : ThresholdRSAPublicKey} [NeZero pk.rsa.N]
    {coalition : ThresholdCoalition} (hnodup : coalition.indices.Nodup)
    (hbound : ∀ i ∈ coalition.indices, i < pk.parties) {S : Finset (Fin pk.parties)}
    (hS : ∀ i : Fin pk.parties, i ∈ S ↔ i.val ∈ coalition.indices)
    (sigs : Fin pk.parties → (ZMod pk.rsa.N)ˣ)
    (partials : List ThresholdPartialSig)
    (hpart : ∀ i ∈ S, partialSigLookup partials i.val = (sigs i : ZMod pk.rsa.N).val)
    (l : List ℕ) (hl : ∀ i ∈ l, i ∈ coalition.indices) (acc : (ZMod pk.rsa.N)ˣ) :
    l.foldl (fun acc i =>
        if pk.rsa.N = 0 then 0
        else acc * zpowMod pk.rsa.N (partialSigLookup partials i)
          (2 * lagrangeIntList pk.parties coalition.indices i) % pk.rsa.N)
        (acc : ZMod pk.rsa.N).val =
      ((l.foldl (fun a i =>
        if h : i < pk.parties then
          a * sigs ⟨i, h⟩ ^ (2 * lagrangeInt pk.parties S ⟨i, h⟩)
        else a) acc : (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
  have hN0 : pk.rsa.N ≠ 0 := NeZero.ne pk.rsa.N
  induction l generalizing acc with
  | nil => rfl
  | cons i tl ih =>
    have hi_mem : i ∈ coalition.indices := hl i List.mem_cons_self
    have hi_lt : i < pk.parties := hbound i hi_mem
    have hval := hpart ⟨i, hi_lt⟩ ((hS ⟨i, hi_lt⟩).mpr hi_mem)
    have hlag := lagrangeIntList_eq hnodup hbound hS ⟨i, hi_lt⟩
    have hstep_val : (if pk.rsa.N = 0 then 0
          else (acc : ZMod pk.rsa.N).val * zpowMod pk.rsa.N (partialSigLookup partials i)
            (2 * lagrangeIntList pk.parties coalition.indices i) % pk.rsa.N) =
        (((acc * sigs ⟨i, hi_lt⟩ ^ (2 * lagrangeInt pk.parties S ⟨i, hi_lt⟩) :
          (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N)).val := by
      rw [ite_eq_right hN0, hval, hlag, zpowMod_unit, Units.val_mul, ← ZMod.val_natCast,
        Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simp only [List.foldl_cons, hstep_val]
    rw [dite_eq_left hi_lt]
    exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _

private theorem foldl_combineGroup_eq_prod {pk : ThresholdRSAPublicKey}
    {S : Finset (Fin pk.parties)} (sigs : Fin pk.parties → (ZMod pk.rsa.N)ˣ)
    (l : List ℕ) (hbound : ∀ i ∈ l, i < pk.parties) (hn : l.Nodup) (acc : (ZMod pk.rsa.N)ˣ) :
    l.foldl (fun a i => if h : i < pk.parties then
        a * sigs ⟨i, h⟩ ^ (2 * lagrangeInt pk.parties S ⟨i, h⟩) else a) acc =
      acc * ∏ i ∈ l.toFinset, if h : i < pk.parties then
        sigs ⟨i, h⟩ ^ (2 * lagrangeInt pk.parties S ⟨i, h⟩) else 1 := by
  induction l generalizing acc with
  | nil => simp
  | cons i tl ih =>
    obtain ⟨hni, hntl⟩ := List.nodup_cons.mp hn
    have hi_lt : i < pk.parties := hbound i List.mem_cons_self
    simp only [List.foldl_cons, List.toFinset_cons]
    split_ifs
    rw [ih (fun j hj => hbound j (List.mem_cons_of_mem _ hj)) hntl,
      Finset.prod_insert (by simpa using hni)]
    split_ifs
    rw [mul_assoc]

/-- `thresholdCombineWord` computes the canonical `(ZMod N)ˣ` residue of `combineShoup`. -/
theorem thresholdCombineWord_eq_combineShoup {pk : ThresholdRSAPublicKey} [NeZero pk.rsa.N]
    {coalition : ThresholdCoalition} (hnodup : coalition.indices.Nodup)
    (hbound : ∀ i ∈ coalition.indices, i < pk.parties) {S : Finset (Fin pk.parties)}
    (hS : ∀ i : Fin pk.parties, i ∈ S ↔ i.val ∈ coalition.indices)
    (sigs : Fin pk.parties → (ZMod pk.rsa.N)ˣ)
    (partials : List ThresholdPartialSig)
    (hpart : ∀ i ∈ S, partialSigLookup partials i.val = (sigs i : ZMod pk.rsa.N).val) :
    thresholdCombineWord pk coalition partials =
      ((combineShoup pk.parties S sigs : (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
  have hN0 : pk.rsa.N ≠ 0 := NeZero.ne pk.rsa.N
  have h1 : (if pk.rsa.N = 0 then 0 else 1 % pk.rsa.N) =
      (((1 : (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N)).val := by
    rw [ite_eq_right hN0, Units.val_one, ← ZMod.val_natCast, Nat.cast_one]
  unfold thresholdCombineWord
  rw [h1, foldl_combineStep_eq hnodup hbound hS sigs partials hpart coalition.indices
    (fun _ hi => hi) 1, foldl_combineGroup_eq_prod sigs coalition.indices hbound hnodup 1,
    one_mul]
  refine congrArg (fun g : (ZMod pk.rsa.N)ˣ => (g : ZMod pk.rsa.N).val) ?_
  refine Finset.prod_bij (fun i hi => ⟨i, hbound i (List.mem_toFinset.mp hi)⟩)
    (fun i hi => (hS _).mpr (List.mem_toFinset.mp hi))
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun j hj => ⟨j.val, List.mem_toFinset.mpr ((hS j).mp hj), Fin.eta j j.isLt⟩)
    fun i hi => by
      rw [dite_eq_left_of_eq_true (eq_true (hbound i (List.mem_toFinset.mp hi)))]

/-- Any two Bézout combinations for `(w, x)` with `w ^ e = x ^ c` and `e.Coprime c` agree. -/
private theorem bezout_extract_unique {G : Type*} [CommGroup G] {e c : ℕ} (hc : Nat.Coprime e c)
    (he0 : 0 < e) {w x : G} (hw : w ^ e = x ^ c) {u v : ℤ}
    (huv : (c : ℤ) * u + (e : ℤ) * v = 1) :
    w ^ u * x ^ v = extractSig e c w x := by
  have hbez : (c : ℤ) * Nat.gcdA c e + (e : ℤ) * Nat.gcdB c e = 1 := by
    have h := Nat.gcd_eq_gcd_ab c e
    rw [hc.symm.gcd_eq_one, Nat.cast_one] at h
    linarith
  have hdiff : (c : ℤ) * (u - Nat.gcdA c e) = (e : ℤ) * (Nat.gcdB c e - v) := by linarith
  rcases (Nat.isCoprime_iff_coprime.mpr hc).dvd_of_dvd_mul_left ⟨Nat.gcdB c e - v, hdiff⟩ with
    ⟨q, hq⟩
  have hq2 : Nat.gcdB c e - v = (c : ℤ) * q :=
    Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr he0.ne') (by rw [← hdiff, hq]; ring)
  have hkill : w ^ (u - Nat.gcdA c e) * x ^ (v - Nat.gcdB c e) = 1 := by
    rw [hq, show v - Nat.gcdB c e = -((c : ℤ) * q) by linarith, zpow_neg, zpow_mul, zpow_mul,
      show w ^ (e : ℤ) = x ^ (c : ℤ) by exact_mod_cast hw, mul_inv_cancel]
  calc w ^ u * x ^ v
      = (w ^ Nat.gcdA c e * x ^ Nat.gcdB c e) *
          (w ^ (u - Nat.gcdA c e) * x ^ (v - Nat.gcdB c e)) := by
        rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, add_sub_cancel, add_sub_cancel]
    _ = extractSig e c w x := by rw [hkill, mul_one]; rfl

/-- `thresholdExtractSigWord` computes the canonical `(ZMod N)ˣ` residue of `extractSig`. -/
theorem thresholdExtractSigWord_eq_extractSig {pk : ThresholdRSAPublicKey} [NeZero pk.rsa.N]
    (he : Nat.Coprime pk.rsa.e (4 * Nat.factorial pk.parties ^ 2))
    {w x : (ZMod pk.rsa.N)ˣ} (hw : w ^ pk.rsa.e = x ^ (4 * Nat.factorial pk.parties ^ 2)) :
    (thresholdExtractSigWord pk (w : ZMod pk.rsa.N).val (x : ZMod pk.rsa.N).val).value =
      ((extractSig pk.rsa.e (4 * Nat.factorial pk.parties ^ 2) w x :
        (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
  have hN0 : pk.rsa.N ≠ 0 := NeZero.ne pk.rsa.N
  set c := 4 * Nat.factorial pk.parties ^ 2
  have hc4 : 4 ≤ c := by
    have := Nat.one_le_pow 2 (Nat.factorial pk.parties) (Nat.factorial_pos pk.parties)
    omega
  unfold thresholdExtractSigWord
  dsimp only
  rw [ite_eq_right hN0]
  by_cases he1 : pk.rsa.e = 1
  · rw [ite_eq_left he1, he1]
    have hxpow : extractSig 1 c w x = x := by
      have hpow1 := extractSig_pow_e (w := w) (x := x) (he1 ▸ hw) (he1 ▸ he)
      simpa only [pow_one] using hpow1
    rw [hxpow, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  · rw [ite_eq_right he1]
    have hepos : 0 < pk.rsa.e := Nat.pos_of_ne_zero fun h0 => by
      have : c = 1 := by simpa [h0] using he
      omega
    set u := BinaryGcd.modInv c pk.rsa.e
    have hmod := BinaryGcd.mul_modInv_modEq_one hepos he.symm
    have hcu_pos : 1 ≤ c * u := Nat.pos_of_ne_zero fun h0 => by
      rw [Nat.ModEq, h0, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < pk.rsa.e)] at hmod
      cases hmod
    have hbez : (c : ℤ) * (u : ℤ) + (pk.rsa.e : ℤ) * (-(((c * u - 1) / pk.rsa.e : ℕ) : ℤ)) = 1 := by
      have hk := Nat.div_mul_cancel ((Nat.modEq_iff_dvd' hcu_pos).mp hmod.symm)
      zify [hcu_pos] at hk ⊢
      linarith
    have hinv : BinaryGcd.modInv (x : ZMod pk.rsa.N).val pk.rsa.N =
        ((x⁻¹ : (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
      have hunit : ZMod.unitOfCoprime (x : ZMod pk.rsa.N).val (ZMod.val_coe_unit_coprime x) = x :=
        Units.ext (by simp [ZMod.coe_unitOfCoprime])
      rw [BinaryGcd.modInv_eq_zmod_inv_val (NeZero.pos pk.rsa.N) (ZMod.val_coe_unit_coprime x)]
      conv_rhs => rw [← hunit]
      rfl
    rw [powMod_of_ne_zero hN0, powMod_of_ne_zero hN0, hinv,
      ← bezout_extract_unique he hepos hw hbez, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow,
      ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow,
      Nat.cast_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul]

private theorem combineShoup_pow_e_of_totient {m d : ℕ} {pk : ThresholdRSAPublicKey}
    (hm : pk.rsa.N.totient ∣ 4 * m)
    {S : Finset (Fin pk.parties)} (x : (ZMod pk.rsa.N)ˣ)
    (hed4 : (x ^ 4) ^ (pk.rsa.e * d) = x ^ 4) {f : Polynomial ℤ}
    (hf : f.degree < S.card) (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD m]) :
    (combineShoup pk.parties S fun i => partialSigShoup pk.parties x (f.eval ((i.val : ℤ) + 1))) ^
        pk.rsa.e = x ^ (4 * Nat.factorial pk.parties ^ 2) := by
  rcases hm with ⟨k, hk⟩
  have hx4m : x ^ (4 * m) = 1 := by rw [hk, pow_mul, ZMod.pow_totient, one_pow]
  exact combineShoup_pow_e hx4m hed4 hf hsec

/-- Word-level Shoup threshold RSA completeness over `(ZMod N)ˣ`: for any `m` with
`N.totient ∣ 4 * m`, `e * d ≡ 1 [MOD m]`, `Nat.Coprime e (4 * (n!)^2)`, valid coalition
`coalition` matching `S : Finset (Fin n)` with `f.degree < S.card` and `f.eval 0 ≡ d [ZMOD m]`,
and partial signatures matching `partialSigShoup`, combining, extracting, and verifying accepts `x`.
-/
theorem thresholdVerifyWord_thresholdExtractSigWord {m d : ℕ} {pk : ThresholdRSAPublicKey}
    [NeZero pk.rsa.N] (hm : pk.rsa.N.totient ∣ 4 * m) (hed : pk.rsa.e * d ≡ 1 [MOD m])
    (he : Nat.Coprime pk.rsa.e (4 * Nat.factorial pk.parties ^ 2))
    {coalition : ThresholdCoalition} (hnodup : coalition.indices.Nodup)
    (hbound : ∀ i ∈ coalition.indices, i < pk.parties) {S : Finset (Fin pk.parties)}
    (hS : ∀ i : Fin pk.parties, i ∈ S ↔ i.val ∈ coalition.indices)
    (x : (ZMod pk.rsa.N)ˣ) {f : Polynomial ℤ} (hf : f.degree < S.card)
    (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD m]) (partials : List ThresholdPartialSig)
    (hpart : ∀ i ∈ S, partialSigLookup partials i.val =
      ((partialSigShoup pk.parties x (f.eval ((i.val : ℤ) + 1)) :
        (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val) :
    thresholdVerifyWord pk (x : ZMod pk.rsa.N).val
      (thresholdExtractSigWord pk (thresholdCombineWord pk coalition partials)
        (x : ZMod pk.rsa.N).val) = true := by
  let sigs : Fin pk.parties → (ZMod pk.rsa.N)ˣ :=
    fun i => partialSigShoup pk.parties x (f.eval ((i.val : ℤ) + 1))
  have hcomb := thresholdCombineWord_eq_combineShoup hnodup hbound hS sigs partials hpart
  have hpow := combineShoup_pow_e_of_totient hm x
    ((pow_eq_pow_of_modEq hed (by
      rcases hm with ⟨k, hk⟩
      rw [← pow_mul, hk, pow_mul, ZMod.pow_totient, one_pow])).trans (pow_one _))
    hf hsec
  have hy := thresholdRSA_shoup_zmodUnits hm hed he x hf hsec
  unfold thresholdVerifyWord
  rw [hcomb, thresholdExtractSigWord_eq_extractSig he hpow, decide_eq_true_eq]
  refine ⟨NeZero.pos pk.rsa.N, ZMod.val_lt _, ?_⟩
  rw [rsaEval, ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val,
    hy, Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- When additionally `e * d ≡ 1 [MOD N.totient]`, `thresholdExtractSigWord` of the combined
word equals `x ^ d`. -/
theorem thresholdExtractSigWord_eq_pow_secret {m d : ℕ} {pk : ThresholdRSAPublicKey}
    [NeZero pk.rsa.N] (hm : pk.rsa.N.totient ∣ 4 * m)
    (hed : pk.rsa.e * d ≡ 1 [MOD pk.rsa.N.totient])
    (he : Nat.Coprime pk.rsa.e (4 * Nat.factorial pk.parties ^ 2))
    {coalition : ThresholdCoalition} (hnodup : coalition.indices.Nodup)
    (hbound : ∀ i ∈ coalition.indices, i < pk.parties) {S : Finset (Fin pk.parties)}
    (hS : ∀ i : Fin pk.parties, i ∈ S ↔ i.val ∈ coalition.indices)
    (x : (ZMod pk.rsa.N)ˣ) {f : Polynomial ℤ} (hf : f.degree < S.card)
    (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD m]) (partials : List ThresholdPartialSig)
    (hpart : ∀ i ∈ S, partialSigLookup partials i.val =
      ((partialSigShoup pk.parties x (f.eval ((i.val : ℤ) + 1)) :
        (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val) :
    (thresholdExtractSigWord pk (thresholdCombineWord pk coalition partials)
      (x : ZMod pk.rsa.N).val).value =
        ((x ^ d : (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
  let sigs : Fin pk.parties → (ZMod pk.rsa.N)ˣ :=
    fun i => partialSigShoup pk.parties x (f.eval ((i.val : ℤ) + 1))
  have hcomb := thresholdCombineWord_eq_combineShoup hnodup hbound hS sigs partials hpart
  have hpow := combineShoup_pow_e_of_totient hm x
    ((pow_eq_pow_of_modEq hed (ZMod.pow_totient _)).trans (pow_one _)) hf hsec
  rw [hcomb, thresholdExtractSigWord_eq_extractSig he hpow,
    thresholdRSA_shoup_zmodUnits_eq_pow hm hed he x hf hsec]

end Cslib.Crypto.ThresholdRSA
