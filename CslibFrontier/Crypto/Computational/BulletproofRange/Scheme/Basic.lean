/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.TreeExtract
public import CslibFrontier.Crypto.Protocols.BulletproofRange

/-!
# Word-Level Bulletproofs Range Proof: Base Types and Vector-Relation Embeddings

Core word-level data types, `enc_structure` bit-string encodings, and unified `IsVectorRelation`
embeddings for the Bulletproofs range proof (`CslibFrontier/Crypto/Protocols/BulletproofRange.lean`)
over any `F : PrimeOrderGroupFamily`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.rangeParamsOfVec`: constructs algebraic range-proof
  `Params` from `F.generator d` and a flat vector of `2 * 2 ^ k + 2` generators
  `(gVec, hVec, h, u)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.RangeIPALeafWord`, `encRangeIPALeafWord`: word-level IPA
  leaf carrying scalar responses `(τx, μ, tHat)` and two `(w, tree)` IPA subtrees, with its
  bit-string encoding.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isVectorRelation_of_blindOrBase`: embeds any non-trivial
  `IPABasisDecomp` relation on `(gVec, hVec, h)` or `(gVec, hVec, u)` into `IsVectorRelation`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM Protocols.BulletproofIPA Protocols.BulletproofRange

variable (F : PrimeOrderGroupFamily)

/-! ### Flat generator vector to range-proof parameters -/

/-- Build typed `Params` from `F.generator d` and a flat vector of `2 * 2 ^ k + 2` generators
`(gVec, hVec, h, u)`. -/
@[expose] def rangeParamsOfVec (d : F.Desc) (k : ℕ)
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) : Params (F.Carrier d) k where
  g := F.generator d
  h := gens ⟨2 * 2 ^ k, by omega⟩
  gVec i := gens ⟨i.val, by omega⟩
  hVec i := gens ⟨2 ^ k + i.val, by omega⟩
  u := gens ⟨2 * 2 ^ k + 1, by omega⟩

/-! ### Word-level IPA leaf -/

/-- Word-level leaf of a Bulletproofs range-proof IPA tree: scalar responses `(τx, μ, tHat)`,
two scaling challenges `(w0, w1)`, and their corresponding `4 ^ k`-leaf `IPATreeWord`s. -/
@[ext] structure RangeIPALeafWord where
  /-- Aggregate polynomial blinding opening `τ_x`. -/
  τx : ℕ
  /-- Vector commitment blinding opening `μ`. -/
  μ : ℕ
  /-- Claimed inner product `t̂`. -/
  tHat : ℕ
  /-- First inner-product scaling challenge `w₀`. -/
  w0 : ℕ
  /-- Second inner-product scaling challenge `w₁`. -/
  w1 : ℕ
  /-- First `4 ^ k`-leaf IPA transcript tree. -/
  tree0 : IPATreeWord
  /-- Second `4 ^ k`-leaf IPA transcript tree. -/
  tree1 : IPATreeWord
  deriving DecidableEq

/-- Bit-string encoding of `RangeIPALeafWord`. -/
enc_structure encRangeIPALeafWord : RangeIPALeafWord where
  τx : encNat,
  μ : encNat,
  tHat : encNat,
  w0 : encNat,
  w1 : encNat,
  tree0 : encIPATreeWord,
  tree1 : encIPATreeWord

/-! ### Unified `IsVectorRelation` embedding for `(gVec, hVec, h)` and `(gVec, hVec, u)` -/

/-- Embed a non-trivial relation on `(gVec, hVec, h)` (`isBase = false`, `.blindRelation`) or
`(gVec, hVec, u)` (`isBase = true`, `.baseRelation`) into `IsVectorRelation` over
`(F.generator d; gVec, hVec, h, u)`. -/
theorem isVectorRelation_of_blindOrBase (d : F.Desc) {k : ℕ}
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) (isBase : Bool)
    {dec : IPABasisDecomp (ZMod (F.order d)) (2 ^ k)}
    (hne : dec ≠ ⟨0, 0, 0⟩)
    (hsum : ipaBasisCommit
      ⟨(F.rangeParamsOfVec d k gens).gVec, (F.rangeParamsOfVec d k gens).hVec,
        if isBase then (F.rangeParamsOfVec d k gens).u else (F.rangeParamsOfVec d k gens).h⟩
      dec = 0) :
    F.IsVectorRelation d gens
      ⟨0, dec.toWord.a ++ dec.toWord.b ++
        if isBase then [0, dec.toWord.z] else [dec.toWord.z, 0]⟩ := by
  set ab : List ℕ := dec.toWord.a ++ dec.toWord.b
  set tail : List ℕ := if isBase then [0, dec.toWord.z] else [dec.toWord.z, 0]
  set w : List ℕ := ab ++ tail
  have hlenab : ab.length = 2 * 2 ^ k := by simp [ab, IPABasisDecomp.toWord, two_mul]
  have hlen : w.length = 2 * 2 ^ k + 2 := by
    rw [List.length_append, hlenab, show tail.length = 2 by cases isBase <;> rfl]
  have hget1 (i : Fin (2 ^ k)) : w.getD i.val 0 = (dec.a i).val := by
    rw [show w = dec.toWord.a ++ (dec.toWord.b ++ tail) from List.append_assoc ..,
      List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [IPABasisDecomp.toWord, i.isLt])]
    simp [IPABasisDecomp.toWord, i.isLt]
  have hget2 (i : Fin (2 ^ k)) : w.getD (2 ^ k + i.val) 0 = (dec.b i).val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [ab, IPABasisDecomp.toWord]),
      List.getElem?_append_right (by simp [IPABasisDecomp.toWord])]
    simp [IPABasisDecomp.toWord, i.isLt]
  have h0 : w.getD (2 * 2 ^ k) 0 = tail.getD 0 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlenab.le, hlenab, Nat.sub_self,
      ← List.getD_eq_getElem?_getD]
  have h1 : w.getD (2 * 2 ^ k + 1) 0 = tail.getD 1 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenab,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  have hnontriv : ∃ j : Fin (2 * 2 ^ k + 2), ((w.getD j.val 0 : ℕ) : ZMod (F.order d)) ≠ 0 := by
    have hne' : dec.a ≠ 0 ∨ dec.b ≠ 0 ∨ dec.z ≠ 0 := by
      cases dec
      simpa only [ne_eq, IPABasisDecomp.mk.injEq, not_and_or] using hne
    rcases hne' with ha | hb | hz
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      exact ⟨⟨i.val, by omega⟩, by
        simpa only [hget1 i, ZMod.natCast_zmod_val, Pi.zero_apply] using hi⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
      exact ⟨⟨2 ^ k + i.val, by omega⟩, by
        simpa only [hget2 i, ZMod.natCast_zmod_val, Pi.zero_apply] using hi⟩
    · cases isBase
      · exact ⟨⟨2 * 2 ^ k, by omega⟩, by
          simpa only [h0, tail, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero,
            IPABasisDecomp.toWord, ZMod.natCast_zmod_val] using hz⟩
      · exact ⟨⟨2 * 2 ^ k + 1, by omega⟩, by
          simpa only [h1, tail, ↓reduceIte, List.getD_cons_succ, List.getD_cons_zero,
            IPABasisDecomp.toWord, ZMod.natCast_zmod_val] using hz⟩
  refine ⟨hlen, Or.inr hnontriv, ?_⟩
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Nat.cast_zero, zero_smul, zero_add, Fin.val_castSucc, Fin.val_last]
  have hsplit : ∑ i : Fin (2 * 2 ^ k),
      ((w.getD i.val 0 : ℕ) : ZMod (F.order d)) • gens i.castSucc.castSucc =
      (∑ i : Fin (2 ^ k), dec.a i • (F.rangeParamsOfVec d k gens).gVec i) +
        ∑ i : Fin (2 ^ k), dec.b i • (F.rangeParamsOfVec d k gens).hVec i := by
    refine (Fintype.sum_equiv (finCongr (two_mul (2 ^ k))) _ (fun i : Fin (2 ^ k + 2 ^ k) =>
        ((w.getD i.val 0 : ℕ) : ZMod (F.order d)) • gens ⟨i.val, by omega⟩) (fun _ => rfl)).trans ?_
    rw [Fin.sum_univ_add]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by
      simp only [Fin.val_castAdd, Fin.val_natAdd, hget1, hget2, ZMod.natCast_zmod_val,
        rangeParamsOfVec]
  rw [hsplit, h0, h1, show (Fin.last (2 * 2 ^ k)).castSucc = ⟨2 * 2 ^ k, by omega⟩ from Fin.ext rfl,
    show Fin.last (2 * 2 ^ k + 1) = ⟨2 * 2 ^ k + 1, by omega⟩ from Fin.ext rfl]
  cases isBase <;>
    simpa only [tail, ipaBasisCommit, rangeParamsOfVec, IPABasisDecomp.toWord,
      Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_zero,
      zero_smul, add_zero, zero_add, ZMod.natCast_zmod_val, add_assoc] using hsum

/-! ### Inline non-vacuity witnesses -/

/-- Non-vacuity of `isVectorRelation_of_blindOrBase` at `k = 0` for both `isBase = false` and
`isBase = true` when all generators coincide with `F.generator d` (`1 • gVec 0 + (-1) • h/u = 0`).
-/
private example (F : PrimeOrderGroupFamily) (d : F.Desc) (isBase : Bool) :
    let gens : Fin (2 * 2 ^ 0 + 2) → F.Carrier d := fun _ => F.generator d
    let dec : IPABasisDecomp (ZMod (F.order d)) (2 ^ 0) := ⟨fun _ => 1, fun _ => 0, -1⟩
    F.IsVectorRelation d gens
      ⟨0, dec.toWord.a ++ dec.toWord.b ++
        if isBase then [0, dec.toWord.z] else [dec.toWord.z, 0]⟩ := by
  let : Fact (1 < F.order d) := ⟨(F.prime_order d).one_lt⟩
  have hne : (⟨fun _ => 1, fun _ => 0, -1⟩ : IPABasisDecomp (ZMod (F.order d)) (2 ^ 0)) ≠
      ⟨0, 0, 0⟩ := fun h =>
    neg_ne_zero.mpr (one_ne_zero (α := ZMod (F.order d)))
      (by simpa using congrArg IPABasisDecomp.z h)
  refine F.isVectorRelation_of_blindOrBase d (k := 0) (fun _ => F.generator d) isBase hne ?_
  cases isBase <;>
    simp [ipaBasisCommit, rangeParamsOfVec]

end Cslib.Crypto.PrimeOrderGroupFamily
