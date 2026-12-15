/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofRange.Scheme.Basic
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Bulletproofs Range Proof: IPA Leaf Extractor

Word-level IPA leaf extractor `Cslib.Crypto.PrimeOrderGroupFamily.rangeExtractLeafWord`, realizing
the leaf-level extraction step of `Cslib.Crypto.Protocols.BulletproofRange.Tree.extractIPA` over any
`F : PrimeOrderGroupFamily`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.rangeExtractLeafWord`: extracts either a vector opening
  `IPAWitnessWord` or a `(gVec, hVec, u)` `VectorRelWord` from a single `RangeIPALeafWord` by
  running `ipaExtractTreeWord` on its two `4 ^ k`-leaf IPA trees and checking the scaling
  discrepancy (using the shared modular arithmetic `subModNat`, `vecSubMod`, `vecMulMod`, and
  `powVecWord` from `DiscreteLog.WordArithmetic`).

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_rangeExtractLeafWord`: uniform
  polynomial-time certificate for `rangeExtractLeafWord`.
* `Cslib.Crypto.PrimeOrderGroupFamily.rangeExtractLeafWord_spec`: soundness specification tying
  `.inl` to `Params.OpensVec` and `.inr` to `IsVectorRelation`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM Protocols.BulletproofIPA Protocols.BulletproofRange

/-! ### Word-level IPA leaf extractor -/

private def liftIpaGensWord (q len y w : ℕ) (rel : IPABasisDecompWord) : IPABasisDecompWord :=
  { a := rel.a.map (· % q)
    b := vecMulMod q rel.b (powVecWord q len (invModNat q y))
    z := (rel.z * w) % q }

private def splitDiscWord (q len y w₀ w₁ tHat : ℕ) (v₀ v₁ : IPAWitnessWord) :
    IPABasisDecompWord :=
  let yiPow := powVecWord q len (invModNat q y)
  let d₀ := subModNat q (dotProductNat q v₀.a v₀.b) tHat
  let d₁ := subModNat q (dotProductNat q v₁.a v₁.b) tHat
  { a := vecSubMod q v₀.a v₁.a
    b := vecSubMod q (vecMulMod q v₀.b yiPow) (vecMulMod q v₁.b yiPow)
    z := subModNat q ((w₀ * d₀) % q) ((w₁ * d₁) % q) }

variable (F : PrimeOrderGroupFamily)

/-- Extract the vector opening `(l, r)` or a `(gVec, hVec, u)` `VectorRelWord` from a single
word-level IPA leaf at challenge `y`. -/
def rangeExtractLeafWord (d : F.Desc) (len y : ℕ) (lf : RangeIPALeafWord) :
    IPAWitnessWord ⊕ VectorRelWord :=
  let q := F.order d
  let r0 := F.ipaExtractTreeWord d lf.tree0
  let r1 := F.ipaExtractTreeWord d lf.tree1
  if r0.relation?.isSome then
    let dec := liftIpaGensWord q len y lf.w0 (r0.relation?.getD ⟨[], [], 0⟩)
    .inr ⟨0, dec.a ++ dec.b ++ [0, dec.z]⟩
  else if r1.relation?.isSome then
    let dec := liftIpaGensWord q len y lf.w1 (r1.relation?.getD ⟨[], [], 0⟩)
    .inr ⟨0, dec.a ++ dec.b ++ [0, dec.z]⟩
  else
    let v0 := r0.witness?.getD ⟨[], []⟩
    let v1 := r1.witness?.getD ⟨[], []⟩
    let δ := splitDiscWord q len y lf.w0 lf.w1 lf.tHat v0 v1
    if decompIsNonzeroWord q δ then
      .inr ⟨0, δ.a ++ δ.b ++ [0, δ.z]⟩
    else .inl v0

@[local fun_prop]
private theorem computableInPolyTime_liftIpaGensWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len y w : α → ℕ} {rel : α → IPABasisDecompWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hy : ComputableInPolyTime y enc encNat) (hw : ComputableInPolyTime w enc encNat)
    (hrel : ComputableInPolyTime rel enc encIPABasisDecompWord) :
    ComputableInPolyTime (fun a => liftIpaGensWord (F.order (d a)) (len a) (y a) (w a) (rel a))
      enc encIPABasisDecompWord :=
  encIPABasisDecompWord_mk_polyTime (by realize_ppt) (by realize_ppt) (by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_splitDiscWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len y w₀ w₁ tHat : α → ℕ} {v₀ v₁ : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hy : ComputableInPolyTime y enc encNat) (hw₀ : ComputableInPolyTime w₀ enc encNat)
    (hw₁ : ComputableInPolyTime w₁ enc encNat) (ht : ComputableInPolyTime tHat enc encNat)
    (hv₀ : ComputableInPolyTime v₀ enc encIPAWitnessWord)
    (hv₁ : ComputableInPolyTime v₁ enc encIPAWitnessWord) :
    ComputableInPolyTime
      (fun a => splitDiscWord (F.order (d a)) (len a) (y a) (w₀ a) (w₁ a) (tHat a) (v₀ a) (v₁ a))
      enc encIPABasisDecompWord :=
  encIPABasisDecompWord_mk_polyTime (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-- `rangeExtractLeafWord` is uniformly computable in polynomial time (with `len` in unary). -/
@[fun_prop]
theorem computableInPolyTime_rangeExtractLeafWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len y : α → ℕ} {lf : α → RangeIPALeafWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hy : ComputableInPolyTime y enc encNat)
    (hlf : ComputableInPolyTime lf enc encRangeIPALeafWord) :
    ComputableInPolyTime (fun a => F.rangeExtractLeafWord (d a) (len a) (y a) (lf a))
      enc (encSum encIPAWitnessWord encVectorRelWord) := by
  let r0 : α → IPAExtractResultWord := fun a => F.ipaExtractTreeWord (d a) (lf a).tree0
  let r1 : α → IPAExtractResultWord := fun a => F.ipaExtractTreeWord (d a) (lf a).tree1
  have hr0 : ComputableInPolyTime r0 enc encIPAExtractResultWord := by realize_ppt
  have hr1 : ComputableInPolyTime r1 enc encIPAExtractResultWord := by realize_ppt
  have hrel0 := computableInPolyTime_ipaExtractRelation? hr0
  have hrel1 := computableInPolyTime_ipaExtractRelation? hr1
  let v0 : α → IPAWitnessWord := fun a => (r0 a).witness?.getD ⟨[], []⟩
  let v1 : α → IPAWitnessWord := fun a => (r1 a).witness?.getD ⟨[], []⟩
  have hv0 : ComputableInPolyTime v0 enc encIPAWitnessWord := by realize_ppt
  have hv1 : ComputableInPolyTime v1 enc encIPAWitnessWord := by realize_ppt
  let dec0 : α → IPABasisDecompWord := fun a =>
    liftIpaGensWord (F.order (d a)) (len a) (y a) (lf a).w0 ((r0 a).relation?.getD ⟨[], [], 0⟩)
  let dec1 : α → IPABasisDecompWord := fun a =>
    liftIpaGensWord (F.order (d a)) (len a) (y a) (lf a).w1 ((r1 a).relation?.getD ⟨[], [], 0⟩)
  let δ : α → IPABasisDecompWord := fun a =>
    splitDiscWord (F.order (d a)) (len a) (y a) (lf a).w0 (lf a).w1 (lf a).tHat (v0 a) (v1 a)
  have hdec0 : ComputableInPolyTime dec0 enc encIPABasisDecompWord := by realize_ppt
  have hdec1 : ComputableInPolyTime dec1 enc encIPABasisDecompWord := by realize_ppt
  have hδ : ComputableInPolyTime δ enc encIPABasisDecompWord := by realize_ppt
  have hmk {f : α → IPABasisDecompWord} (hf : ComputableInPolyTime f enc encIPABasisDecompWord) :
      ComputableInPolyTime
        (fun a => Sum.inr (α := IPAWitnessWord)
          (⟨0, (f a).a ++ (f a).b ++ [0, (f a).z]⟩ : VectorRelWord))
        enc (encSum encIPAWitnessWord encVectorRelWord) :=
    (ComputableInPolyTime.sumInr encIPAWitnessWord encVectorRelWord).comp
      (encVectorRelWord_mk_polyTime (.const 0) (by realize_ppt))
  have hbr2 := ComputableInPolyTime.ite
    (c := fun a => decompIsNonzeroWord (F.order (d a)) (δ a))
    (by realize_ppt) (hmk hδ)
    ((ComputableInPolyTime.sumInl encIPAWitnessWord encVectorRelWord).comp hv0)
  exact ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hrel0) (hmk hdec0)
    (ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hrel1) (hmk hdec1) hbr2)

private theorem liftIpaGensWord_toWord (d : F.Desc) {k : ℕ}
    (pp : Params (F.Carrier d) k) {y w : (ZMod (F.order d))ˣ}
    (rel : DLRelation (pp.ipaGens y w)) :
    liftIpaGensWord (F.order d) (2 ^ k) y.val.val w.val.val rel.coeffs.toWord =
      (liftIpaGens pp rel).coeffs.toWord := by
  refine IPABasisDecompWord.ext ?_ ?_ ?_
  · simp only [liftIpaGensWord, liftIpaGens, IPABasisDecomp.toWord, List.map_ofFn]
    congr 1
    funext i
    exact Nat.mod_eq_of_lt (ZMod.val_lt _)
  · simp only [liftIpaGensWord, liftIpaGens, IPABasisDecomp.toWord,
      powVecWord_inv_unit (F.prime_order d), vecMulMod_ofFn]
  · simp only [liftIpaGensWord, liftIpaGens, IPABasisDecomp.toWord, ZMod.val_mul]

private theorem splitDiscWord_toWord (d : F.Desc) {k : ℕ}
    (y w₀ w₁ : (ZMod (F.order d))ˣ) (tHat : ZMod (F.order d))
    (v₀ v₁ : IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    splitDiscWord (F.order d) (2 ^ k) y.val.val w₀.val.val w₁.val.val tHat.val
        v₀.toWord v₁.toWord =
      (splitDisc y w₀ w₁ tHat v₀ v₁).toWord := by
  refine IPABasisDecompWord.ext ?_ ?_ ?_
  · simp only [splitDiscWord, splitDisc, IPAWitness.toWord, IPABasisDecomp.toWord, vecSubMod_ofFn]
    rfl
  · simp only [splitDiscWord, splitDisc, IPAWitness.toWord, IPABasisDecomp.toWord,
      powVecWord_inv_unit (F.prime_order d), vecMulMod_ofFn, vecSubMod_ofFn]
    rfl
  · simp only [splitDiscWord, splitDisc, IPABasisDecomp.toWord, IPAWitness.toWord,
      dotProductNat_ofFn_val, subModNat_cast, ← ZMod.val_mul]

private theorem dlRelation_coeffs_ne_zero {F G : Type*} [CommSemiring F] [AddCommGroup G]
    [Module F G] {n : ℕ} {gens : IPAGens F G n} (rel : DLRelation gens) :
    rel.coeffs ≠ ⟨0, 0, 0⟩ := by
  intro h0
  rcases rel.nontrivial with ⟨i, hi⟩ | ⟨i, hi⟩ | hi <;> exact hi (by simp [h0])

/-- Soundness specification of `rangeExtractLeafWord`: on an accepting `IPALeaf`, an `.inl` output
encodes a valid vector opening `pp.OpensVec`, and an `.inr` output satisfies `IsVectorRelation`. -/
theorem rangeExtractLeafWord_spec (d : F.Desc) {k : ℕ}
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) {P : F.Carrier d} {y : (ZMod (F.order d))ˣ}
    {tHat : ZMod (F.order d)} {τx μ : ℕ} (lf : IPALeaf (ZMod (F.order d)) (F.Carrier d) k)
    (h : (F.rangeParamsOfVec d k gens).IPALeafAccepts P y tHat lf) :
    match F.rangeExtractLeafWord d (2 ^ k) y.val.val
        ⟨τx, μ, tHat.val, (lf.w 0).val.val, (lf.w 1).val.val,
          (lf.tree 0).toWord F d, (lf.tree 1).toWord F d⟩ with
    | .inl wWord =>
      ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ k),
        w.toWord = wWord ∧ (F.rangeParamsOfVec d k gens).OpensVec P y tHat w
    | .inr relWord => F.IsVectorRelation d gens relWord := by
  set pp := F.rangeParamsOfVec d k gens
  dsimp only [rangeExtractLeafWord]
  cases hr0 : F.ipaExtractTreeWord d ((lf.tree 0).toWord F d) with
  | relation r0 =>
    obtain ⟨rel, rfl⟩ := F.ipaExtractTreeWord_relation_spec d (lf.tree 0) _ _ (h 0) hr0
    simp only [IPAExtractResultWord.relation?, Option.isSome_some, ↓reduceIte, Option.getD_some,
      F.liftIpaGensWord_toWord d pp rel]
    exact F.isVectorRelation_of_blindOrBase d gens true
      (dlRelation_coeffs_ne_zero (liftIpaGens pp rel)) (liftIpaGens pp rel).sum_eq_zero
  | witness w0 =>
    obtain ⟨v0, rfl, hv0⟩ := F.ipaExtractTreeWord_witness_spec d (lf.tree 0) _ _ (h 0) hr0
    cases hr1 : F.ipaExtractTreeWord d ((lf.tree 1).toWord F d) with
    | relation r1 =>
      obtain ⟨rel, rfl⟩ := F.ipaExtractTreeWord_relation_spec d (lf.tree 1) _ _ (h 1) hr1
      simp only [IPAExtractResultWord.relation?, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, Option.getD_some, F.liftIpaGensWord_toWord d pp rel]
      exact F.isVectorRelation_of_blindOrBase d gens true
        (dlRelation_coeffs_ne_zero (liftIpaGens pp rel)) (liftIpaGens pp rel).sum_eq_zero
    | witness w1 =>
      obtain ⟨v1, rfl, hv1⟩ := F.ipaExtractTreeWord_witness_spec d (lf.tree 1) _ _ (h 1) hr1
      simp only [IPAExtractResultWord.relation?, IPAExtractResultWord.witness?,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
        F.splitDiscWord_toWord d y (lf.w 0) (lf.w 1) tHat v0 v1, decompIsNonzeroWord_toWord]
      split_ifs with hδ
      · have hne : splitDisc y (lf.w 0) (lf.w 1) tHat v0 v1 ≠ ⟨0, 0, 0⟩ := by
          intro h0
          simpa [h0] using of_decide_eq_true hδ
        exact F.isVectorRelation_of_blindOrBase d gens true hne
          (ipaBasisCommit_splitDisc pp hv0 hv1)
      · have h0 : splitDisc y (lf.w 0) (lf.w 1) tHat v0 v1 = ⟨0, 0, 0⟩ := by
          have hn := of_decide_eq_false (Bool.eq_false_iff.mpr hδ)
          push Not at hn
          exact IPABasisDecomp.ext hn.1 hn.2.1 hn.2.2
        exact ⟨v0, rfl, opensVec_of_splitDisc pp lf.w_ne hv0 h0⟩

/-- On a `0`-round IPA leaf whose `tree0` and `tree1` both encode `(l, r)` with `tHat = l * r`,
`rangeExtractLeafWord` outputs `.inl ⟨[l.val], [r.val]⟩`. -/
theorem rangeExtractLeafWord_zero_round_eq_inl (d : F.Desc) (y w₀ w₁ : (ZMod (F.order d))ˣ)
    {τx μ : ℕ} (l r : ZMod (F.order d)) :
    let leafTree : IPATreeWord := ⟨[], [⟨[l.val], [r.val]⟩]⟩
    let v : IPAWitness (ZMod (F.order d)) (2 ^ 0) := ⟨![l], ![r]⟩
    F.rangeExtractLeafWord d (2 ^ 0) y.val.val
        ⟨τx, μ, (l * r).val, w₀.val.val, w₁.val.val, leafTree, leafTree⟩ =
      .inl v.toWord := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  intro leafTree v
  have hex : F.ipaExtractTreeWord d leafTree = .witness v.toWord := by
    rw [show leafTree = ⟨[], [⟨[l.val], [r.val]⟩]⟩ from rfl, F.ipaExtractTreeWord_singleton,
      Nat.mod_eq_of_lt (ZMod.val_lt l), Nat.mod_eq_of_lt (ZMod.val_lt r)]
    simp only [v, IPAWitness.toWord, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero,
      Fin.isValue]
  have hsd : splitDisc y w₀ w₁ (l * r) v v = ⟨0, 0, 0⟩ := by
    refine IPABasisDecomp.ext (by simp only [splitDisc, sub_self])
      (by simp only [splitDisc, sub_self]) ?_
    have hsum : (∑ x : Fin (2 ^ 0), ![l] x * ![r] x) = l * r :=
      (Fintype.sum_eq_single 0 fun j hj => (hj (Fin.ext (by omega))).elim).trans rfl
    simp only [splitDisc, v, dotProduct, hsum, sub_self, mul_zero]
  dsimp only [rangeExtractLeafWord]
  rw [hex]
  simp only [IPAExtractResultWord.relation?, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    IPAExtractResultWord.witness?, Option.getD_some,
    F.splitDiscWord_toWord d y w₀ w₁ (l * r) v v, hsd, decompIsNonzeroWord_toWord]
  simp only [ne_eq, not_true_eq_false, or_self, decide_false, Bool.false_eq_true, ↓reduceIte]

/-! ### Inline non-vacuity witnesses -/

/-- Non-vacuity of `rangeExtractLeafWord_spec` on a `k = 0` honest accepting `IPALeaf`, together
with the `ComputableInPolyTime` certificate for `rangeExtractLeafWord`. -/
private example (F : PrimeOrderGroupFamily) (d : F.Desc)
    (gens : Fin (2 * 2 ^ 0 + 2) → F.Carrier d) (y w0 w1 : (ZMod (F.order d))ˣ) (hw : w0 ≠ w1)
    (a b : ZMod (F.order d)) :
    let pp := F.rangeParamsOfVec d 0 gens
    let P := a • pp.gVec 0 + b • pp.hVec 0
    let lf : IPALeaf (ZMod (F.order d)) (F.Carrier d) 0 :=
      ⟨fun i => if i = 0 then w0 else w1, by simpa using hw, fun _ => .leaf a b⟩
    pp.IPALeafAccepts P y (a * b) lf ∧
    ComputableInPolyTime
      (fun p : F.Desc × ℕ × ℕ × RangeIPALeafWord =>
        F.rangeExtractLeafWord p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd F.encDesc (encProd encUnary (encProd encNat encRangeIPALeafWord)))
      (encSum encIPAWitnessWord encVectorRelWord) := by
  refine ⟨fun i => ?_,
    F.computableInPolyTime_rangeExtractLeafWord (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt)⟩
  have hsum {α : Type} [AddCommMonoid α] (f : Fin (2 ^ 0) → α) : ∑ j, f j = f 0 :=
    Fintype.sum_eq_single 0 fun j hj => (hj (Fin.ext (by omega))).elim
  simp only [IPATree.Accepts, ipaCommit, Params.ipaGens, Params.hPrime, dotProduct, hsum,
    Fin.val_zero, pow_zero, ← mul_smul, mul_one, mul_comm (a * b)]

end Cslib.Crypto.PrimeOrderGroupFamily
