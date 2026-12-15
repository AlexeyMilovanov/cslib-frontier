/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofRange.Scheme.LeafExtract
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Bulletproofs Range Proof: Pure-Scalar Transcript-Tree Extractor

Word-level realization of the algebraic transcript-tree extractor
`Cslib.Crypto.Protocols.BulletproofRange.Tree.extractIPA` over any `F : PrimeOrderGroupFamily`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.rangeExtractIPAWord`: pure-scalar word-level extractor for a
  `RangeIPATreeWord` returning either an in-range opening `.opening v γ` of `V` or a unified
  `VectorRelWord` covering all three failure branches (`.baseRelation`, `.blindRelation`,
  `.collision`) of `Protocols.BulletproofRange.ExtractResult`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_rangeExtractIPAWord`: uniform
  polynomial-time certificate for `rangeExtractIPAWord` on arbitrary `RangeIPATreeWord` inputs.
* `Cslib.Crypto.PrimeOrderGroupFamily.rangeExtractIPAWord_opening_spec`: when
  `rangeExtractIPAWord` returns `.opening v γ` on an accepting range-proof tree, `v < 2 ^ 2 ^ k`,
  `γ < F.order d`, and `(v, γ)` opens `V`.
* `Cslib.Crypto.PrimeOrderGroupFamily.rangeExtractIPAWord_relation_spec`: when
  `rangeExtractIPAWord` returns `.relation relWord` on an accepting range-proof tree, `relWord`
  satisfies `IsVectorRelation d gens relWord`.
* `Cslib.Crypto.PrimeOrderGroupFamily.rangeExtractIPAWord_eq_relation_of_clear`,
  `Cslib.Crypto.PrimeOrderGroupFamily.rangeExtractIPAWord_eq_opening_of_clear`: explicit
  `.relation` vs `.opening` output characterization when every leaf extracts cleanly and every
  clear-tree discrepancy vanishes.

## Implementation notes

* The extractor performs only modular scalar arithmetic and delegates each leaf's two `4 ^ k`-leaf
  IPA subtrees to `rangeExtractLeafWord`, keeping all group operations outside the extractor.
* Little-endian bit reconstruction (`natOfBitsWord`) uses Horner evaluation over the reversed bit
  vector so intermediate bit lengths stay linear in the vector length on all inputs.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM Protocols.BulletproofIPA Protocols.BulletproofRange

/-! ### Private word-level opening helpers and tree indexing -/

private def natOfBitsWord (q : ℕ) (aL : List ℕ) : ℕ :=
  aL.reverse.foldl (fun acc v => 2 * acc + if v % q = 0 then 0 else 1) 0

private structure ASOpeningWord where
  aL : List ℕ
  aR : List ℕ
  sL : List ℕ
  sR : List ℕ
  α : ℕ
  ρ : ℕ
  deriving DecidableEq

private enc_structure encASOpeningWord : ASOpeningWord where
  aL : (encList encNat),
  aR : (encList encNat),
  sL : (encList encNat),
  sR : (encList encNat),
  α : encNat,
  ρ : encNat

private def openingOfTwoWord (q len y z x₀ x₁ μ₀ μ₁ : ℕ) (w₀ w₁ : IPAWitnessWord) :
    ASOpeningWord :=
  let dInv := invModNat q (subModNat q x₁ x₀)
  let yiPow := powVecWord q len (invModNat q y)
  let yPow := powVecWord q len y
  let twoPow := powVecWord q len 2
  let r₀ := vecMulMod q w₀.b yiPow
  let r₁ := vecMulMod q w₁.b yiPow
  let z2 := (z * z) % q
  let c := vecMulMod q (vecAddMod q (vecSMulMod q z yPow) (vecSMulMod q z2 twoPow)) yiPow
  let sL := vecSMulMod q dInv (vecSubMod q w₁.a w₀.a)
  let sR := vecSMulMod q dInv (vecSubMod q r₁ r₀)
  let ρ := (dInv * subModNat q μ₁ μ₀) % q
  { aL := vecSubMod q (vecAddMod q w₀.a (List.replicate len (z % q))) (vecSMulMod q x₀ sL)
    aR := vecSubMod q (vecSubMod q r₀ c) (vecSMulMod q x₀ sR)
    sL := sL
    sR := sR
    α := subModNat q μ₀ ((x₀ * ρ) % q)
    ρ := ρ }

private def discWord (q len : ℕ) (o : ASOpeningWord) (y z x μ : ℕ) (w : IPAWitnessWord) :
    IPABasisDecompWord :=
  let yiPow := powVecWord q len (invModNat q y)
  let yPow := powVecWord q len y
  let twoPow := powVecWord q len 2
  let zVec := List.replicate len (z % q)
  let z2 := (z * z) % q
  let l := vecAddMod q (vecSubMod q o.aL zVec) (vecSMulMod q x o.sL)
  let rInner := vecAddMod q (vecAddMod q o.aR zVec) (vecSMulMod q x o.sR)
  let r := vecAddMod q (vecMulMod q yPow rInner) (vecSMulMod q z2 twoPow)
  { a := vecSubMod q w.a l
    b := vecSubMod q (vecMulMod q w.b yiPow) (vecMulMod q r yiPow)
    z := subModNat q μ ((o.α + (o.ρ * x) % q) % q) }

private def vAtWord (q len : ℕ) (o : ASOpeningWord) (y z : ℕ) : ℕ :=
  let yPow := powVecWord q len y
  let twoPow := powVecWord q len 2
  let zVec := List.replicate len (z % q)
  let z2 := (z * z) % q
  let z3 := (z2 * z) % q
  let l0 := vecSubMod q o.aL zVec
  let r0 := vecAddMod q (vecMulMod q yPow (vecAddMod q o.aR zVec)) (vecSMulMod q z2 twoPow)
  let t0w := dotProductNat q l0 r0
  let ones := List.replicate len 1
  let sumY := dotProductNat q yPow ones
  let sum2 := dotProductNat q twoPow ones
  let del := subModNat q ((subModNat q z z2 * sumY) % q) ((z3 * sum2) % q)
  (invModNat q z2 * subModNat q t0w del) % q

private def defLeaf : RangeIPALeafWord := ⟨0, 0, 0, 0, 0, ⟨[], []⟩, ⟨[], []⟩⟩
private def defZNode : RangeIPAZNodeWord := ⟨[], [], [], []⟩
private def defYNode : RangeIPAYNodeWord := ⟨[], []⟩

private def γAtWord (q z : ℕ) (zn : RangeIPAZNodeWord) : ℕ :=
  let x0 := zn.xs.getD 0 0
  let x1 := zn.xs.getD 1 0
  let x2 := zn.xs.getD 2 0
  let τ0 := (zn.leaves.getD 0 defLeaf).τx
  let τ1 := (zn.leaves.getD 1 defLeaf).τx
  let τ2 := (zn.leaves.getD 2 defLeaf).τx
  let l0 := ((x1 * x2) % q * invModNat q ((subModNat q x0 x1 * subModNat q x0 x2) % q)) % q
  let l1 := ((x0 * x2) % q * invModNat q ((subModNat q x1 x0 * subModNat q x1 x2) % q)) % q
  let l2 := ((x0 * x1) % q * invModNat q ((subModNat q x2 x0 * subModNat q x2 x1) % q)) % q
  let num := (l0 * τ0 + l1 * τ1 + l2 * τ2) % q
  (invModNat q ((z * z) % q) * num) % q

private def treeYNode (tree : RangeIPATreeWord) (j : ℕ) : RangeIPAYNodeWord :=
  tree.yNodes.getD j defYNode

private def treeZNode (tree : RangeIPATreeWord) (j m : ℕ) : RangeIPAZNodeWord :=
  (treeYNode tree j).zNodes.getD m defZNode

private def treeLeaf (tree : RangeIPATreeWord) (j m s : ℕ) : RangeIPALeafWord :=
  (treeZNode tree j m).leaves.getD s defLeaf

private def indexPairs (len : ℕ) : List (ℕ × ℕ) :=
  (List.range len).flatMap fun j => [0, 1, 2].map fun m => (j, m)

private def indexTriples (len : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range len).flatMap fun j =>
    [0, 1, 2].flatMap fun m => [0, 1, 2].map fun s => (j, (m, s))

/-! ### Word-level tree extractor -/

variable (F : PrimeOrderGroupFamily)

private def rangeExtractClearWord (d : F.Desc) (len : ℕ) (tree : RangeIPATreeWord)
    (wits : List IPAWitnessWord) : RangeExtractResultWord :=
  let q := F.order d
  let y0 := tree.ys.getD 0 0
  let z0 := (treeYNode tree 0).zs.getD 0 0
  let zn0 := treeZNode tree 0 0
  let o := openingOfTwoWord q len y0 z0 (zn0.xs.getD 0 0) (zn0.xs.getD 1 0)
    (treeLeaf tree 0 0 0).μ (treeLeaf tree 0 0 1).μ
    (wits.getD 0 ⟨[], []⟩) (wits.getD 1 ⟨[], []⟩)
  let discs := ((indexTriples len).zip wits).map fun p =>
    discWord q len o (tree.ys.getD p.1.1 0) ((treeYNode tree p.1.1).zs.getD p.1.2.1 0)
      ((treeZNode tree p.1.1 p.1.2.1).xs.getD p.1.2.2 0)
      (treeLeaf tree p.1.1 p.1.2.1 p.1.2.2).μ p.2
  let badDisc? := discs.find? (decompIsNonzeroWord q)
  if badDisc?.isSome then
    let δ := badDisc?.getD ⟨[], [], 0⟩
    .relation ⟨0, δ.a ++ δ.b ++ [δ.z % q, 0]⟩
  else
    let opens := (indexPairs len).map fun p =>
      (vAtWord q len o (tree.ys.getD p.1 0) ((treeYNode tree p.1).zs.getD p.2 0),
       γAtWord q ((treeYNode tree p.1).zs.getD p.2 0) (treeZNode tree p.1 p.2))
    let open0 := opens.getD 0 (0, 0)
    let badOpen? := opens.find? fun op => decide (op ≠ open0)
    if badOpen?.isSome then
      let open1 := badOpen?.getD (0, 0)
      .relation ⟨subModNat q open1.1 open0.1,
        List.replicate (2 * len) 0 ++ [subModNat q open1.2 open0.2, 0]⟩
    else
      .opening (natOfBitsWord q o.aL) open0.2

private def leafAtTriple (d : F.Desc) (len : ℕ) (tree : RangeIPATreeWord)
    (p : ℕ × ℕ × ℕ) : IPAWitnessWord ⊕ VectorRelWord :=
  F.rangeExtractLeafWord d len (tree.ys.getD p.1 0) (treeLeaf tree p.1 p.2.1 p.2.2)

/-- Pure-scalar word-level extractor for a range-proof transcript tree with `4 ^ k`-leaf IPA
subtrees (word-level counterpart of `Tree.extractIPA`). -/
def rangeExtractIPAWord (d : F.Desc) (tree : RangeIPATreeWord) : RangeExtractResultWord :=
  let len := tree.ys.length
  let leafRes := (indexTriples len).map fun p => F.leafAtTriple d len tree p
  let badLeaf? := leafRes.find? fun r => r.getRight?.isSome
  if badLeaf?.isSome then
    .relation ((badLeaf?.getD (.inr ⟨0, []⟩)).getRight?.getD ⟨0, []⟩)
  else
    F.rangeExtractClearWord d len tree (leafRes.map fun r => r.getLeft?.getD ⟨[], []⟩)

/-! ### Polynomial-time certification -/

@[local fun_prop]
private theorem computableInPolyTime_natOfBitsWord {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {aL : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (haL : ComputableInPolyTime aL enc (encList encNat)) :
    ComputableInPolyTime (fun a => natOfBitsWord (q a) (aL a)) enc encNat := by
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encNat) (encL := encList encNat) (encB := encNat) (encP := encNat)
    (par := q) (list := fun a => (aL a).reverse) (init := fun _ => 0)
    (step := fun q' acc v => 2 * acc + if v % q' = 0 then 0 else 1)
    hq (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (growth := fun _ => 2) (.const 2) ?_
  intro a acc v _
  have hb : (if v % q a = 0 then 0 else 1) ≤ 1 := by split_ifs <;> omega
  have hle : 2 * acc + (if v % q a = 0 then 0 else 1) < 2 ^ (acc.size + 1) := by
    have hlt := Nat.lt_size_self acc
    rw [Nat.pow_succ]
    omega
  have hsize : (2 * acc + if v % q a = 0 then 0 else 1).size ≤ acc.size + 1 :=
    Nat.size_le.mpr hle
  simp only [encNat_apply, Nat.size_eq_bits_len] at hsize ⊢
  omega

@[local fun_prop]
private theorem computableInPolyTime_openingOfTwoWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len y z x₀ x₁ μ₀ μ₁ : α → ℕ} {w₀ w₁ : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hy : ComputableInPolyTime y enc encNat) (hz : ComputableInPolyTime z enc encNat)
    (hx₀ : ComputableInPolyTime x₀ enc encNat) (hx₁ : ComputableInPolyTime x₁ enc encNat)
    (hμ₀ : ComputableInPolyTime μ₀ enc encNat) (hμ₁ : ComputableInPolyTime μ₁ enc encNat)
    (hw₀ : ComputableInPolyTime w₀ enc encIPAWitnessWord)
    (hw₁ : ComputableInPolyTime w₁ enc encIPAWitnessWord) :
    ComputableInPolyTime
      (fun a => openingOfTwoWord (F.order (d a)) (len a) (y a) (z a) (x₀ a) (x₁ a)
        (μ₀ a) (μ₁ a) (w₀ a) (w₁ a))
      enc encASOpeningWord :=
  encASOpeningWord_mk_polyTime (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_discWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len y z x μ : α → ℕ} {o : α → ASOpeningWord} {w : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (ho : ComputableInPolyTime o enc encASOpeningWord)
    (hy : ComputableInPolyTime y enc encNat) (hz : ComputableInPolyTime z enc encNat)
    (hx : ComputableInPolyTime x enc encNat) (hμ : ComputableInPolyTime μ enc encNat)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord) :
    ComputableInPolyTime
      (fun a => discWord (F.order (d a)) (len a) (o a) (y a) (z a) (x a) (μ a) (w a))
      enc encIPABasisDecompWord :=
  encIPABasisDecompWord_mk_polyTime (by realize_ppt) (by realize_ppt) (by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_vAtWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len y z : α → ℕ} {o : α → ASOpeningWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (ho : ComputableInPolyTime o enc encASOpeningWord)
    (hy : ComputableInPolyTime y enc encNat) (hz : ComputableInPolyTime z enc encNat) :
    ComputableInPolyTime (fun a => vAtWord (F.order (d a)) (len a) (o a) (y a) (z a))
      enc encNat := by
  have _ : ComputableInPolyTime (fun a => F.order (d a)) enc encNat := by realize_ppt
  have _ : ComputableInPolyTime (fun a => powVecWord (F.order (d a)) (len a) (y a))
      enc (encList encNat) := by realize_ppt
  have _ : ComputableInPolyTime (fun a => powVecWord (F.order (d a)) (len a) 2)
      enc (encList encNat) := by realize_ppt
  realize_ppt [vAtWord]

@[local fun_prop]
private theorem computableInPolyTime_γAtWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {z : α → ℕ} {zn : α → RangeIPAZNodeWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hz : ComputableInPolyTime z enc encNat)
    (hzn : ComputableInPolyTime zn enc encRangeIPAZNodeWord) :
    ComputableInPolyTime (fun a => γAtWord (F.order (d a)) (z a) (zn a)) enc encNat := by
  realize_ppt [γAtWord, defLeaf]

@[local fun_prop]
private theorem computableInPolyTime_indexPairs {α : Type} {enc : α ↪ List Bool}
    {len : α → ℕ} (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime (fun a => indexPairs (len a)) enc
      (encList (encProd encUnary encUnary)) :=
  ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hlen)
    (ComputableInPolyTime.mapConst [0, 1, 2] fun _ _ => by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_indexTriples {α : Type} {enc : α ↪ List Bool}
    {len : α → ℕ} (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime (fun a => indexTriples (len a)) enc
      (encList (encProd encUnary (encProd encUnary encUnary))) :=
  ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hlen)
    (ComputableInPolyTime.flatMapConst [0, 1, 2] fun _ _ =>
      ComputableInPolyTime.mapConst [0, 1, 2] fun _ _ => by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_treeYNode {α : Type} {enc : α ↪ List Bool}
    {tree : α → RangeIPATreeWord} {j : α → ℕ}
    (htree : ComputableInPolyTime tree enc encRangeIPATreeWord)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => treeYNode (tree a) (j a)) enc encRangeIPAYNodeWord := by
  realize_ppt [treeYNode, defYNode]

@[local fun_prop]
private theorem computableInPolyTime_treeZNode {α : Type} {enc : α ↪ List Bool}
    {tree : α → RangeIPATreeWord} {j m : α → ℕ}
    (htree : ComputableInPolyTime tree enc encRangeIPATreeWord)
    (hj : ComputableInPolyTime j enc encUnary) (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun a => treeZNode (tree a) (j a) (m a)) enc encRangeIPAZNodeWord := by
  realize_ppt [treeZNode, defZNode]

@[local fun_prop]
private theorem computableInPolyTime_treeLeaf {α : Type} {enc : α ↪ List Bool}
    {tree : α → RangeIPATreeWord} {j m s : α → ℕ}
    (htree : ComputableInPolyTime tree enc encRangeIPATreeWord)
    (hj : ComputableInPolyTime j enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun a => treeLeaf (tree a) (j a) (m a) (s a))
      enc encRangeIPALeafWord := by
  realize_ppt [treeLeaf, defLeaf]

@[local fun_prop]
private theorem computableInPolyTime_rangeExtractClearWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len : α → ℕ} {tree : α → RangeIPATreeWord}
    {wits : α → List IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (htree : ComputableInPolyTime tree enc encRangeIPATreeWord)
    (hwits : ComputableInPolyTime wits enc (encList encIPAWitnessWord)) :
    ComputableInPolyTime (fun a => F.rangeExtractClearWord (d a) (len a) (tree a) (wits a))
      enc encRangeExtractResultWord := by
  let o : α → ASOpeningWord := fun a =>
    openingOfTwoWord (F.order (d a)) (len a) ((tree a).ys.getD 0 0)
      ((treeYNode (tree a) 0).zs.getD 0 0)
      ((treeZNode (tree a) 0 0).xs.getD 0 0) ((treeZNode (tree a) 0 0).xs.getD 1 0)
      (treeLeaf (tree a) 0 0 0).μ (treeLeaf (tree a) 0 0 1).μ
      ((wits a).getD 0 ⟨[], []⟩) ((wits a).getD 1 ⟨[], []⟩)
  have ho : ComputableInPolyTime o enc encASOpeningWord := by realize_ppt [o]
  let discs : α → List IPABasisDecompWord := fun a =>
    ((indexTriples (len a)).zip (wits a)).map fun p =>
      discWord (F.order (d a)) (len a) (o a) ((tree a).ys.getD p.1.1 0)
        ((treeYNode (tree a) p.1.1).zs.getD p.1.2.1 0)
        ((treeZNode (tree a) p.1.1 p.1.2.1).xs.getD p.1.2.2 0)
        (treeLeaf (tree a) p.1.1 p.1.2.1 p.1.2.2).μ p.2
  have hdiscs : ComputableInPolyTime discs enc (encList encIPABasisDecompWord) := by
    realize_ppt [discs]
  let badDisc? : α → Option IPABasisDecompWord := fun a =>
    (discs a).find? (decompIsNonzeroWord (F.order (d a)))
  have hbadDisc :
      ComputableInPolyTime badDisc? enc (encSilentOption encIPABasisDecompWord) :=
    ComputableInPolyTime.findWithInput hdiscs (by realize_ppt)
  let opens : α → List (ℕ × ℕ) := fun a =>
    (indexPairs (len a)).map fun p =>
      (vAtWord (F.order (d a)) (len a) (o a) ((tree a).ys.getD p.1 0)
          ((treeYNode (tree a) p.1).zs.getD p.2 0),
       γAtWord (F.order (d a)) ((treeYNode (tree a) p.1).zs.getD p.2 0)
          (treeZNode (tree a) p.1 p.2))
  have hopens : ComputableInPolyTime opens enc (encList (encProd encNat encNat)) := by
    realize_ppt [opens]
  let open0 : α → ℕ × ℕ := fun a => (opens a).getD 0 (0, 0)
  have hopen0 : ComputableInPolyTime open0 enc (encProd encNat encNat) := by realize_ppt
  let badOpen? : α → Option (ℕ × ℕ) := fun a => (opens a).find? fun op => decide (op ≠ open0 a)
  have hbadOpen : ComputableInPolyTime badOpen? enc (encSilentOption (encProd encNat encNat)) :=
    ComputableInPolyTime.findWithInput hopens (by realize_ppt)
  have hbrDisc : ComputableInPolyTime
      (fun a => RangeExtractResultWord.relation
        ⟨0, ((badDisc? a).getD ⟨[], [], 0⟩).a ++ ((badDisc? a).getD ⟨[], [], 0⟩).b ++
          [((badDisc? a).getD ⟨[], [], 0⟩).z % F.order (d a), 0]⟩)
      enc encRangeExtractResultWord :=
    computableInPolyTime_rangeExtractRelation.comp
      (encVectorRelWord_mk_polyTime (.const 0) (by realize_ppt))
  have hbrCol : ComputableInPolyTime
      (fun a => RangeExtractResultWord.relation
        ⟨subModNat (F.order (d a)) ((badOpen? a).getD (0, 0)).1 (open0 a).1,
          List.replicate (2 * len a) 0 ++
            [subModNat (F.order (d a)) ((badOpen? a).getD (0, 0)).2 (open0 a).2, 0]⟩)
      enc encRangeExtractResultWord :=
    computableInPolyTime_rangeExtractRelation.comp
      (encVectorRelWord_mk_polyTime (by realize_ppt) (by realize_ppt))
  have hopenPair : ComputableInPolyTime
      (fun a => (natOfBitsWord (F.order (d a)) (o a).aL, (open0 a).2))
      enc (encProd encNat encNat) := by realize_ppt
  have hbrOpen : ComputableInPolyTime
      (fun a => RangeExtractResultWord.opening (natOfBitsWord (F.order (d a)) (o a).aL)
        (open0 a).2)
      enc encRangeExtractResultWord :=
    computableInPolyTime_rangeExtractOpening.comp hopenPair
  exact ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hbadDisc) hbrDisc
    (ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hbadOpen) hbrCol hbrOpen)

/-- `rangeExtractIPAWord` is uniformly computable in polynomial time on all `RangeIPATreeWord`
inputs. -/
@[fun_prop]
theorem computableInPolyTime_rangeExtractIPAWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {tree : α → RangeIPATreeWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (htree : ComputableInPolyTime tree enc encRangeIPATreeWord) :
    ComputableInPolyTime (fun a => F.rangeExtractIPAWord (d a) (tree a))
      enc encRangeExtractResultWord := by
  have hlen : ComputableInPolyTime (fun a => (tree a).ys.length) enc encUnary := by realize_ppt
  let leafRes : α → List (IPAWitnessWord ⊕ VectorRelWord) := fun a =>
    (indexTriples (tree a).ys.length).map fun p =>
      F.leafAtTriple (d a) (tree a).ys.length (tree a) p
  have hleafRes : ComputableInPolyTime leafRes enc
      (encList (encSum encIPAWitnessWord encVectorRelWord)) := by
    realize_ppt [leafRes, leafAtTriple]
  let badLeaf? : α → Option (IPAWitnessWord ⊕ VectorRelWord) := fun a =>
    (leafRes a).find? fun r => r.getRight?.isSome
  have hbad : ComputableInPolyTime badLeaf? enc
      (encSilentOption (encSum encIPAWitnessWord encVectorRelWord)) :=
    ComputableInPolyTime.findWithInput hleafRes (by realize_ppt)
  have hbadRel : ComputableInPolyTime
      (fun a => ((badLeaf? a).getD (.inr ⟨0, []⟩)).getRight?.getD ⟨0, []⟩)
      enc encVectorRelWord := by realize_ppt
  have hwits : ComputableInPolyTime
      (fun a => (leafRes a).map fun r => r.getLeft?.getD ⟨[], []⟩)
      enc (encList encIPAWitnessWord) := by realize_ppt
  exact ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hbad)
    (computableInPolyTime_rangeExtractRelation.comp hbadRel)
    (F.computableInPolyTime_rangeExtractClearWord hd hlen htree hwits)

/-! ### Algebraic faithfulness and soundness specifications -/

private theorem natOfBitsWord_toWord {q : ℕ} [Fact q.Prime] :
    ∀ {n : ℕ} (aL : Fin n → ZMod q),
      natOfBitsWord q (List.ofFn fun i => (aL i).val) = natOfBits aL
  | 0, _ => by simp [natOfBitsWord, natOfBits]
  | n + 1, aL => by
    have hbit : (if (aL 0).val % q = 0 then 0 else 1) = if aL 0 = 0 then 0 else 1 := by
      have hiff : (aL 0).val % q = 0 ↔ aL 0 = 0 := by
        rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
        exact ⟨fun h => by rw [← ZMod.natCast_zmod_val (aL 0), h, Nat.cast_zero],
          fun h => by simp [h]⟩
      simp [hiff]
    have hsum : natOfBits aL =
        (if aL 0 = 0 then 0 else 1) + 2 * natOfBits (fun i : Fin n => aL i.succ) := by
      simp only [natOfBits, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
        pow_succ', Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]
    rw [natOfBitsWord, List.ofFn_succ, List.reverse_cons, List.foldl_append,
      ← natOfBitsWord, natOfBitsWord_toWord (fun i : Fin n => aL i.succ),
      List.foldl_cons, List.foldl_nil, hbit, hsum]
    omega

private def asOpeningToWord {q k : ℕ} (o : ASOpening (ZMod q) k) : ASOpeningWord where
  aL := List.ofFn fun i => (o.aL i).val
  aR := List.ofFn fun i => (o.aR i).val
  sL := List.ofFn fun i => (o.sL i).val
  sR := List.ofFn fun i => (o.sR i).val
  α := o.α.val
  ρ := o.ρ.val

private theorem replicate_zmod_val {q : ℕ} [NeZero q] (len : ℕ) (z : ZMod q) :
    List.replicate len (z.val % q) = List.ofFn fun _ : Fin len => z.val := by
  rw [Nat.mod_eq_of_lt (ZMod.val_lt _), List.ofFn_const]

private theorem openingOfTwoWord_toWord (d : F.Desc) {k : ℕ}
    (y : (ZMod (F.order d))ˣ) (z x₀ x₁ μ₀ μ₁ : ZMod (F.order d)) (hx : x₀ ≠ x₁)
    (w₀ w₁ : IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    openingOfTwoWord (F.order d) (2 ^ k) y.val.val z.val x₀.val x₁.val μ₀.val μ₁.val
        w₀.toWord w₁.toWord =
      asOpeningToWord (openingOfTwo y z x₀ x₁ μ₀ μ₁ w₀ w₁) := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hd : invModNat (F.order d) (subModNat (F.order d) x₁.val x₀.val) = (x₁ - x₀)⁻¹.val := by
    rw [subModNat_cast]
    exact invModNat_zmod_val (F.prime_order d) (sub_ne_zero.mpr hx.symm)
  have hz2 : (z.val * z.val) % F.order d = (z ^ 2).val := by simp [sq, ZMod.val_mul]
  dsimp only [openingOfTwoWord, openingOfTwo, asOpeningToWord, IPAWitness.toWord]
  rw [hd, replicate_zmod_val, hz2, powVecWord_inv_unit (F.prime_order d),
    powVecWord_ofFn, powVecWord_ofFn]
  simp only [ZMod.natCast_zmod_val, Nat.cast_ofNat, vecSubMod_ofFn, vecAddMod_ofFn,
    vecMulMod_ofFn, vecSMulMod_ofFn, subModNat_cast, ← ZMod.val_mul]
  rfl

private theorem discWord_toWord (d : F.Desc) {k : ℕ}
    (o : ASOpening (ZMod (F.order d)) k) (y : (ZMod (F.order d))ˣ)
    (z x μ : ZMod (F.order d)) (w : IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    discWord (F.order d) (2 ^ k) (asOpeningToWord o) y.val.val z.val x.val μ.val w.toWord =
      (disc o y z x μ w).toWord := by
  have hz2 : (z.val * z.val) % F.order d = (z ^ 2).val := by simp [sq, ZMod.val_mul]
  dsimp only [discWord, disc, lVec, rVec, asOpeningToWord, IPAWitness.toWord,
    IPABasisDecomp.toWord]
  rw [replicate_zmod_val, hz2, powVecWord_inv_unit (F.prime_order d),
    powVecWord_ofFn, powVecWord_ofFn]
  simp only [ZMod.natCast_zmod_val, Nat.cast_ofNat, vecSubMod_ofFn, vecAddMod_ofFn,
    vecMulMod_ofFn, vecSMulMod_ofFn, ← ZMod.val_mul, ← ZMod.val_add, subModNat_cast]
  rfl

private theorem vAtWord_toWord (d : F.Desc) {k : ℕ}
    (o : ASOpening (ZMod (F.order d)) k) (y z : (ZMod (F.order d))ˣ) :
    vAtWord (F.order d) (2 ^ k) (asOpeningToWord o) y.val.val z.val.val =
      (((z : ZMod (F.order d)) ^ 2)⁻¹ *
        (t0 o.aL o.aR (y : ZMod (F.order d)) (z : ZMod (F.order d)) -
          delta (2 ^ k) (y : ZMod (F.order d)) (z : ZMod (F.order d)))).val := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hones : List.replicate (2 ^ k) 1 =
      List.ofFn fun _ : Fin (2 ^ k) => (1 : ZMod (F.order d)).val := by
    rw [ZMod.val_one, List.ofFn_const]
  have hz2 : (z.val.val * z.val.val) % F.order d = ((z : ZMod (F.order d)) ^ 2).val := by
    simp [sq, ZMod.val_mul]
  have hz3 : (((z : ZMod (F.order d)) ^ 2).val * z.val.val) % F.order d =
      ((z : ZMod (F.order d)) ^ 3).val := by
    simp [pow_succ, ZMod.val_mul]
  dsimp only [vAtWord, asOpeningToWord]
  rw [replicate_zmod_val, hones, hz2, hz3,
    invModNat_zmod_val (F.prime_order d) (pow_ne_zero 2 z.ne_zero),
    powVecWord_ofFn, powVecWord_ofFn]
  simp only [ZMod.natCast_zmod_val, Nat.cast_ofNat, vecSubMod_ofFn, vecAddMod_ofFn,
    vecMulMod_ofFn, vecSMulMod_ofFn, dotProductNat_ofFn_val, subModNat_cast, ← ZMod.val_mul]
  congr 2
  simp [t0, lVec, rVec, delta, powVec, dotProduct]

private theorem γAtWord_toWord (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (j : Fin (2 ^ k)) (m : Fin 3) :
    γAtWord (F.order d) (t.z j m).val.val (treeZNode (t.toWord F d) j.val m.val) =
      (((t.z j m : ZMod (F.order d)) ^ 2)⁻¹ *
        ∑ s, lagrange (t.x j m) s * (t.leaf j m s).τx).val := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hinv (a b : ZMod (F.order d)) (ha : a ≠ 0) (hb : b ≠ 0) :
      invModNat (F.order d) ((a.val * b.val) % F.order d) = (a * b)⁻¹.val := by
    rw [← ZMod.val_mul]
    exact invModNat_zmod_val (F.prime_order d) (mul_ne_zero ha hb)
  have hxs (s : Fin 3) (n : ℕ) (hn : n = s.val) :
      (treeZNode (t.toWord F d) j.val m.val).xs.getD n 0 = (t.x j m s).val := by
    subst hn
    simp only [treeZNode, treeYNode, Tree.toWord, List.getD_ofFn]
  have hτs (s : Fin 3) (n : ℕ) (hn : n = s.val) :
      ((treeZNode (t.toWord F d) j.val m.val).leaves.getD n defLeaf).τx =
        (t.leaf j m s).τx.val := by
    subst hn
    simp only [treeZNode, treeYNode, Tree.toWord, List.getD_ofFn]
  have hne (a b : Fin 3) (hab : a ≠ b) : t.x j m a - t.x j m b ≠ 0 :=
    sub_ne_zero.mpr ((t.x_injective j m).ne hab)
  dsimp only [γAtWord]
  rw [hxs 0 0 rfl, hxs 1 1 rfl, hxs 2 2 rfl, hτs 0 0 rfl, hτs 1 1 rfl, hτs 2 2 rfl,
    subModNat_cast, subModNat_cast, subModNat_cast, subModNat_cast, subModNat_cast, subModNat_cast,
    hinv _ _ (hne 0 1 (by decide)) (hne 0 2 (by decide)),
    hinv _ _ (hne 1 0 (by decide)) (hne 1 2 (by decide)),
    hinv _ _ (hne 2 0 (by decide)) (hne 2 1 (by decide)),
    hinv (t.z j m) (t.z j m) (t.z j m).ne_zero (t.z j m).ne_zero]
  simp only [Fin.sum_univ_three, lagrange, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, div_eq_mul_inv, sq,
    ZMod.val_mul, ZMod.val_add, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem mem_indexPairs {len : ℕ} {p : ℕ × ℕ} :
    p ∈ indexPairs len ↔ p.1 < len ∧ p.2 < 3 := by
  rcases p with ⟨j, m⟩
  simp only [indexPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  exact ⟨fun ⟨_, hj, _, hm, h⟩ => by rcases hm with rfl | rfl | rfl <;> cases h <;> omega,
    fun ⟨hj, hm⟩ => ⟨j, hj, m, by omega, rfl⟩⟩

private theorem mem_indexTriples {len : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ indexTriples len ↔ p.1 < len ∧ p.2.1 < 3 ∧ p.2.2 < 3 := by
  rcases p with ⟨j, m, s⟩
  simp only [indexTriples, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  exact ⟨fun ⟨_, hj, _, hm, _, hs, h⟩ => by
      rcases hm with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> cases h <;> omega,
    fun ⟨hj, hm, hs⟩ => ⟨j, hj, m, by omega, s, by omega, rfl⟩⟩

private theorem indexTriples_getD_01 {α : Type*} {n : ℕ} (hn : 0 < n) (f : ℕ × ℕ × ℕ → α) (d : α) :
    ((indexTriples n).map f).getD 0 d = f (0, (0, 0)) ∧
    ((indexTriples n).map f).getD 1 d = f (0, (0, 1)) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m => simp [indexTriples, List.range_succ_eq_map]

private theorem indexPairs_getD_0 {α : Type*} {n : ℕ} (hn : 0 < n) (f : ℕ × ℕ → α) (d : α) :
    ((indexPairs n).map f).getD 0 d = f (0, 0) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m => simp [indexPairs, List.range_succ_eq_map]

private theorem treeLeaf_toWord (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (j : Fin (2 ^ k)) (m s : Fin 3) :
    treeLeaf (t.toWord F d) j.val m.val s.val =
      ⟨(t.leaf j m s).τx.val, (t.leaf j m s).μ.val, (t.leaf j m s).tHat.val,
        ((t.leaf j m s).vec.w 0).val.val, ((t.leaf j m s).vec.w 1).val.val,
        ((t.leaf j m s).vec.tree 0).toWord F d, ((t.leaf j m s).vec.tree 1).toWord F d⟩ := by
  simp only [treeLeaf, treeZNode, treeYNode, Tree.toWord, List.getD_ofFn]

private theorem asOpening_toWord (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    {wits : List IPAWitnessWord}
    (hwits : wits = (indexTriples (2 ^ k)).map fun p =>
      if h : p.1 < 2 ^ k ∧ p.2.1 < 3 ∧ p.2.2 < 3 then
        (vec ⟨p.1, h.1⟩ ⟨p.2.1, h.2.1⟩ ⟨p.2.2, h.2.2⟩).toWord
      else ⟨[], []⟩) :
    openingOfTwoWord (F.order d) (2 ^ k) ((t.toWord F d).ys.getD 0 0)
        ((treeYNode (t.toWord F d) 0).zs.getD 0 0) ((treeZNode (t.toWord F d) 0 0).xs.getD 0 0)
        ((treeZNode (t.toWord F d) 0 0).xs.getD 1 0) (treeLeaf (t.toWord F d) 0 0 0).μ
        (treeLeaf (t.toWord F d) 0 0 1).μ (wits.getD 0 ⟨[], []⟩) (wits.getD 1 ⟨[], []⟩) =
      asOpeningToWord
        (({ t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } } :
          Tree (ZMod (F.order d)) (F.Carrier d) k _).asOpening) := by
  let j0 : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩
  obtain ⟨hw0, hw1⟩ := indexTriples_getD_01 (Nat.two_pow_pos k) (fun p =>
    if h : p.1 < 2 ^ k ∧ p.2.1 < 3 ∧ p.2.2 < 3 then
      (vec ⟨p.1, h.1⟩ ⟨p.2.1, h.2.1⟩ ⟨p.2.2, h.2.2⟩).toWord else ⟨[], []⟩) ⟨[], []⟩
  rw [hwits, hw0, hw1, dite_eq_left_of_eq_true (eq_true ⟨j0.isLt, by decide, by decide⟩),
    dite_eq_left_of_eq_true (eq_true ⟨j0.isLt, by decide, by decide⟩)]
  simp only [treeLeaf, treeZNode, treeYNode, Tree.toWord,
    List.getD_ofFn_of_lt _ (Nat.two_pow_pos k), List.getD_ofFn_of_lt _ (by decide : 0 < 3),
    List.getD_ofFn_of_lt _ (by decide : 1 < 3)]
  exact F.openingOfTwoWord_toWord d (t.y j0) (t.z j0 0) (t.x j0 0 0) (t.x j0 0 1)
    (t.leaf j0 0 0).μ (t.leaf j0 0 1).μ ((t.x_injective j0 0).ne (by decide)) _ _

private theorem discAt_map_toWord (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    {wits : List IPAWitnessWord}
    (hwits : wits = (indexTriples (2 ^ k)).map fun p =>
      if h : p.1 < 2 ^ k ∧ p.2.1 < 3 ∧ p.2.2 < 3 then
        (vec ⟨p.1, h.1⟩ ⟨p.2.1, h.2.1⟩ ⟨p.2.2, h.2.2⟩).toWord
      else ⟨[], []⟩) :
    let tC : Tree (ZMod (F.order d)) (F.Carrier d) k (IPAWitness (ZMod (F.order d)) (2 ^ k)) :=
      { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
    (((indexTriples (2 ^ k)).zip wits).map fun p =>
      discWord (F.order d) (2 ^ k) (asOpeningToWord tC.asOpening) ((t.toWord F d).ys.getD p.1.1 0)
        ((treeYNode (t.toWord F d) p.1.1).zs.getD p.1.2.1 0)
        ((treeZNode (t.toWord F d) p.1.1 p.1.2.1).xs.getD p.1.2.2 0)
        (treeLeaf (t.toWord F d) p.1.1 p.1.2.1 p.1.2.2).μ p.2) =
      (indexTriples (2 ^ k)).map fun p =>
        if h : p.1 < 2 ^ k ∧ p.2.1 < 3 ∧ p.2.2 < 3 then
          (tC.discAt ⟨p.1, h.1⟩ ⟨p.2.1, h.2.1⟩ ⟨p.2.2, h.2.2⟩).toWord
        else ⟨[], [], 0⟩ := by
  intro tC
  rw [hwits]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_map, List.length_zip, min_self] at hi
  have hp := mem_indexTriples.mp (List.getElem_mem hi)
  simp only [List.getElem_map, List.getElem_zip, dite_eq_left_of_eq_true (eq_true hp),
    treeLeaf, treeZNode, treeYNode, Tree.toWord, List.getD_ofFn_of_lt _ hp.1,
    List.getD_ofFn_of_lt _ hp.2.1, List.getD_ofFn_of_lt _ hp.2.2]
  exact F.discWord_toWord d tC.asOpening (t.y _) (t.z _ _) (t.x _ _ _) (t.leaf _ _ _).μ (vec _ _ _)

private theorem opens_map_toWord (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    let tC : Tree (ZMod (F.order d)) (F.Carrier d) k (IPAWitness (ZMod (F.order d)) (2 ^ k)) :=
      { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
    ((indexPairs (2 ^ k)).map fun p =>
      (vAtWord (F.order d) (2 ^ k) (asOpeningToWord tC.asOpening) ((t.toWord F d).ys.getD p.1 0)
          ((treeYNode (t.toWord F d) p.1).zs.getD p.2 0),
       γAtWord (F.order d) ((treeYNode (t.toWord F d) p.1).zs.getD p.2 0)
          (treeZNode (t.toWord F d) p.1 p.2))) =
      (indexPairs (2 ^ k)).map fun p =>
        if h : p.1 < 2 ^ k ∧ p.2 < 3 then
          ((tC.vAt ⟨p.1, h.1⟩ ⟨p.2, h.2⟩).val, (tC.γAt ⟨p.1, h.1⟩ ⟨p.2, h.2⟩).val)
        else (0, 0) :=
  List.map_congr_left fun p hpMem => by
    have hp := mem_indexPairs.mp hpMem
    simp only [dite_eq_left_of_eq_true (eq_true hp),
      List.getD_ofFn_of_lt _ hp.1, treeYNode, Tree.toWord, List.getD_ofFn_of_lt _ hp.2]
    exact Prod.ext (F.vAtWord_toWord d _ (t.y _) (t.z _ _))
      (F.γAtWord_toWord d t ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩)

private theorem rangeExtractClearWord_spec (d : F.Desc) {k : ℕ}
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) (V : F.Carrier d)
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hclear : ({ t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } } :
        Tree (ZMod (F.order d)) (F.Carrier d) k _).Accepts
      (F.rangeParamsOfVec d k gens) V (F.rangeParamsOfVec d k gens).OpensVec)
    (wits : List IPAWitnessWord)
    (hwits : wits = (indexTriples (2 ^ k)).map fun p =>
      if h : p.1 < 2 ^ k ∧ p.2.1 < 3 ∧ p.2.2 < 3 then
        (vec ⟨p.1, h.1⟩ ⟨p.2.1, h.2.1⟩ ⟨p.2.2, h.2.2⟩).toWord
      else ⟨[], []⟩) :
    match F.rangeExtractClearWord d (2 ^ k) (t.toWord F d) wits with
    | .opening v γ =>
      v < 2 ^ 2 ^ k ∧ γ < F.order d ∧
        V = (v : ZMod (F.order d)) • (F.rangeParamsOfVec d k gens).g +
          (γ : ZMod (F.order d)) • (F.rangeParamsOfVec d k gens).h
    | .relation relWord => F.IsVectorRelation d gens relWord := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  set tC : Tree (ZMod (F.order d)) (F.Carrier d) k (IPAWitness (ZMod (F.order d)) (2 ^ k)) :=
    { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
  set j0 : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩
  set discF : ℕ × ℕ × ℕ → IPABasisDecompWord := fun p =>
    if h : p.1 < 2 ^ k ∧ p.2.1 < 3 ∧ p.2.2 < 3 then
      (tC.discAt ⟨p.1, h.1⟩ ⟨p.2.1, h.2.1⟩ ⟨p.2.2, h.2.2⟩).toWord else ⟨[], [], 0⟩
  dsimp only [rangeExtractClearWord]
  rw [F.asOpening_toWord d t vec hwits, F.discAt_map_toWord d t vec hwits]
  cases hbd : ((indexTriples (2 ^ k)).map discF).find? (decompIsNonzeroWord (F.order d)) with
  | some δ =>
    obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hbd)
    have hp := mem_indexTriples.mp hpMem
    have hsat := List.find?_some hbd
    simp only [discF, dite_eq_left_of_eq_true (eq_true hp), decompIsNonzeroWord_toWord] at hsat
    have hne : tC.discAt ⟨p.1, hp.1⟩ ⟨p.2.1, hp.2.1⟩ ⟨p.2.2, hp.2.2⟩ ≠ ⟨0, 0, 0⟩ := fun h0 => by
      simpa [h0] using of_decide_eq_true hsat
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, discF,
      dite_eq_left_of_eq_true (eq_true hp), IPABasisDecomp.toWord,
      Nat.mod_eq_of_lt (ZMod.val_lt _)]
    simpa only [IPABasisDecomp.toWord, Bool.false_eq_true, ↓reduceIte] using
      F.isVectorRelation_of_blindOrBase d gens false hne (tC.ipaBasisCommit_discAt hclear _ _ _)
  | none =>
    have hdisc0 (j : Fin (2 ^ k)) (m s : Fin 3) : tC.discAt j m s = ⟨0, 0, 0⟩ := by
      have hfalse := List.find?_eq_none.mp hbd _ (List.mem_map.mpr ⟨(j.val, (m.val, s.val)),
        mem_indexTriples.mpr ⟨j.isLt, m.isLt, s.isLt⟩, rfl⟩)
      have hjm := And.intro j.isLt (And.intro m.isLt s.isLt)
      simp only [discF, dite_eq_left_of_eq_true (eq_true hjm), Fin.eta,
        decompIsNonzeroWord_toWord, decide_eq_true_eq, not_or, not_not] at hfalse
      exact IPABasisDecomp.ext hfalse.1 hfalse.2.1 hfalse.2.2
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [F.opens_map_toWord d t vec, indexPairs_getD_0 (Nat.two_pow_pos k)]
    simp only [dite_eq_left_of_eq_true
      (eq_true (And.intro (Nat.two_pow_pos k) (by decide : 0 < 3)))]
    split_ifs with hbo
    · obtain ⟨op1, hop1⟩ := Option.isSome_iff_exists.mp hbo
      obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hop1)
      have hp := mem_indexPairs.mp hpMem
      have hsat := List.find?_some hop1
      simp only [dite_eq_left_of_eq_true (eq_true hp)] at hsat
      have hne : (tC.vAt ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩, tC.γAt ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩) ≠
          (tC.vAt j0 0, tC.γAt j0 0) := fun h => of_decide_eq_true hsat
        (Prod.ext (congrArg (ZMod.val ∘ Prod.fst) h) (congrArg (ZMod.val ∘ Prod.snd) h))
      rw [hop1]
      simp only [Option.getD_some, dite_eq_left_of_eq_true (eq_true hp), subModNat_cast]
      exact F.isVectorRelation_of_collision d gens hne
        (tC.eq_vAt_γAt hclear (hdisc0 _ _)) (tC.eq_vAt_γAt hclear (hdisc0 j0 0))
    · have hnone := not_not.mp (mt Option.isSome_iff_ne_none.mpr hbo)
      have hconst (j : Fin (2 ^ k)) (m : Fin 3) : tC.vAt j m = tC.vAt j0 0 := by
        have hfalse := List.find?_eq_none.mp hnone _ (List.mem_map.mpr
          ⟨(j.val, m.val), mem_indexPairs.mpr ⟨j.isLt, m.isLt⟩, rfl⟩)
        simp only [dite_eq_left_of_eq_true (eq_true (And.intro j.isLt m.isLt)), Fin.eta,
          decide_eq_true_eq, not_not, Prod.mk.injEq] at hfalse
        exact ZMod.val_injective _ hfalse.1
      have hspec := natOfBits_spec (tC.isBitDecomp_vAt hconst)
      simp only [asOpeningToWord, natOfBitsWord_toWord]
      exact ⟨hspec.1, ZMod.val_lt _,
        hspec.2.symm ▸ (ZMod.natCast_zmod_val (tC.γAt j0 0)).symm ▸
          tC.eq_vAt_γAt hclear (hdisc0 j0 0)⟩

private theorem leafAtTriple_spec (d : F.Desc) {k : ℕ}
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) (V : F.Carrier d)
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (ht : t.Accepts (F.rangeParamsOfVec d k gens) V
      (F.rangeParamsOfVec d k gens).IPALeafAccepts) (j : Fin (2 ^ k)) (m s : Fin 3) :
    match F.leafAtTriple d (2 ^ k) (t.toWord F d) (j.val, m.val, s.val) with
    | .inl wWord => ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ k), w.toWord = wWord ∧
        (F.rangeParamsOfVec d k gens).OpensVec ((F.rangeParamsOfVec d k gens).pVec t.A t.S
          (t.leaf j m s).μ (t.y j) (t.z j m) (t.x j m s)) (t.y j) (t.leaf j m s).tHat w
    | .inr relWord => F.IsVectorRelation d gens relWord := by
  dsimp only [leafAtTriple]
  rw [F.treeLeaf_toWord d t j m s, Tree.toWord, List.getD_ofFn]
  exact F.rangeExtractLeafWord_spec d gens (t.leaf j m s).vec (ht j m s).2

private theorem rangeExtractIPAWord_spec (d : F.Desc) {k : ℕ}
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) (V : F.Carrier d)
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (ht : t.Accepts (F.rangeParamsOfVec d k gens) V
      (F.rangeParamsOfVec d k gens).IPALeafAccepts) :
    match F.rangeExtractIPAWord d (t.toWord F d) with
    | .opening v γ =>
      v < 2 ^ 2 ^ k ∧ γ < F.order d ∧
        V = (v : ZMod (F.order d)) • (F.rangeParamsOfVec d k gens).g +
          (γ : ZMod (F.order d)) • (F.rangeParamsOfVec d k gens).h
    | .relation relWord => F.IsVectorRelation d gens relWord := by
  have hlen : (t.toWord F d).ys.length = 2 ^ k := by simp [Tree.toWord]
  dsimp only [rangeExtractIPAWord]
  rw [hlen]
  split_ifs with hbf
  · obtain ⟨res, hresOpt⟩ := Option.isSome_iff_exists.mp hbf
    obtain ⟨⟨j, m, s⟩, hpMem, hres⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hresOpt)
    obtain ⟨hj, hm, hs⟩ := mem_indexTriples.mp hpMem
    have hsp := F.leafAtTriple_spec d gens V t ht ⟨j, hj⟩ ⟨m, hm⟩ ⟨s, hs⟩
    rw [hres] at hsp
    cases res with
    | inl _ => exact absurd (List.find?_some hresOpt) (by simp)
    | inr _ =>
      rw [hresOpt]
      simpa only [Option.getD_some, Sum.getRight?_inr]
  · have hnone := not_not.mp (mt Option.isSome_iff_ne_none.mpr hbf)
    have hallInl (j : Fin (2 ^ k)) (m s : Fin 3) : ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ k),
        F.leafAtTriple d (2 ^ k) (t.toWord F d) (j.val, m.val, s.val) = .inl w.toWord ∧
          (F.rangeParamsOfVec d k gens).OpensVec ((F.rangeParamsOfVec d k gens).pVec t.A t.S
            (t.leaf j m s).μ (t.y j) (t.z j m) (t.x j m s)) (t.y j) (t.leaf j m s).tHat w := by
      have hfalse := List.find?_eq_none.mp hnone _ (List.mem_map_of_mem
        ((mem_indexTriples (p := (j.val, m.val, s.val))).mpr ⟨j.isLt, m.isLt, s.isLt⟩))
      have hsp := F.leafAtTriple_spec d gens V t ht j m s
      cases hval : F.leafAtTriple d (2 ^ k) (t.toWord F d) (j.val, m.val, s.val) with
      | inr _ => simp [hval] at hfalse
      | inl _ =>
        rw [hval] at hsp
        obtain ⟨w, rfl, hw⟩ := hsp
        exact ⟨w, rfl, hw⟩
    choose vec hvecEq hvecOpen using hallInl
    refine F.rangeExtractClearWord_spec d gens V t vec
      (fun j m s => ⟨(ht j m s).1, hvecOpen j m s⟩) _ ?_
    rw [List.map_map]
    refine List.map_congr_left fun ⟨j, m, s⟩ hpMem => ?_
    have hp := mem_indexTriples.mp hpMem
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    simp only [Function.comp_apply, hvecEq ⟨j, hp.1⟩ ⟨m, hp.2.1⟩ ⟨s, hp.2.2⟩, Sum.getLeft?_inl,
      Option.getD_some]

/-- When `rangeExtractIPAWord` returns `.opening v γ` on an accepting range-proof transcript tree,
`v < 2 ^ 2 ^ k`, `γ < F.order d`, and `(v, γ)` opens `V` under `(pp.g, pp.h)`. -/
theorem rangeExtractIPAWord_opening_spec (d : F.Desc) {k : ℕ}
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) (V : F.Carrier d)
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (ht : t.Accepts (F.rangeParamsOfVec d k gens) V
      (F.rangeParamsOfVec d k gens).IPALeafAccepts)
    {v γ : ℕ} (hext : F.rangeExtractIPAWord d (t.toWord F d) = .opening v γ) :
    v < 2 ^ 2 ^ k ∧ γ < F.order d ∧
      V = (v : ZMod (F.order d)) • (F.rangeParamsOfVec d k gens).g +
        (γ : ZMod (F.order d)) • (F.rangeParamsOfVec d k gens).h := by
  have hs := F.rangeExtractIPAWord_spec d gens V t ht
  rwa [hext] at hs

/-- When `rangeExtractIPAWord` returns `.relation relWord` on an accepting range-proof transcript
tree (covering `.baseRelation`, `.blindRelation`, and `.collision`), `relWord` satisfies
`IsVectorRelation d gens relWord`. -/
theorem rangeExtractIPAWord_relation_spec (d : F.Desc) {k : ℕ}
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) (V : F.Carrier d)
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (ht : t.Accepts (F.rangeParamsOfVec d k gens) V
      (F.rangeParamsOfVec d k gens).IPALeafAccepts)
    {relWord : VectorRelWord}
    (hext : F.rangeExtractIPAWord d (t.toWord F d) = .relation relWord) :
    F.IsVectorRelation d gens relWord := by
  have hs := F.rangeExtractIPAWord_spec d gens V t ht
  rwa [hext] at hs

private lemma rangeExtractIPAWord_eq_clearWord_of_all_inl (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hleaf : ∀ (j : Fin (2 ^ k)) (m s : Fin 3),
      F.leafAtTriple d (2 ^ k) (t.toWord F d) (j.val, m.val, s.val) = .inl (vec j m s).toWord) :
    F.rangeExtractIPAWord d (t.toWord F d) = F.rangeExtractClearWord d (2 ^ k) (t.toWord F d)
      ((indexTriples (2 ^ k)).map fun p =>
        if h : p.1 < 2 ^ k ∧ p.2.1 < 3 ∧ p.2.2 < 3 then
          (vec ⟨p.1, h.1⟩ ⟨p.2.1, h.2.1⟩ ⟨p.2.2, h.2.2⟩).toWord
        else ⟨[], []⟩) := by
  have hlen : (t.toWord F d).ys.length = 2 ^ k := by simp [Tree.toWord]
  dsimp only [rangeExtractIPAWord]
  rw [hlen]
  have hnone : (((indexTriples (2 ^ k)).map fun p =>
      F.leafAtTriple d (2 ^ k) (t.toWord F d) p).find? fun r => r.getRight?.isSome) = none := by
    rw [List.find?_eq_none]
    rintro r hr
    obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hj, hm, hs⟩ := mem_indexTriples.mp hpMem
    rw [hleaf ⟨p.1, hj⟩ ⟨p.2.1, hm⟩ ⟨p.2.2, hs⟩]
    simp [Sum.getRight?]
  rw [hnone]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.map_map]
  congr 1
  refine List.map_congr_left fun p hpMem => ?_
  obtain ⟨hj, hm, hs⟩ := mem_indexTriples.mp hpMem
  rw [dite_eq_left_of_eq_true (eq_true ⟨hj, hm, hs⟩)]
  simp only [Function.comp_apply, hleaf ⟨p.1, hj⟩ ⟨p.2.1, hm⟩ ⟨p.2.2, hs⟩, Sum.getLeft?_inl,
    Option.getD_some]

private lemma rangeExtractIPAWord_eq_clearWord_with_opens (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hleaf : ∀ (j : Fin (2 ^ k)) (m s : Fin 3),
      F.rangeExtractLeafWord d (2 ^ k) (t.y j).val.val
        ⟨(t.leaf j m s).τx.val, (t.leaf j m s).μ.val, (t.leaf j m s).tHat.val,
          ((t.leaf j m s).vec.w 0).val.val, ((t.leaf j m s).vec.w 1).val.val,
          ((t.leaf j m s).vec.tree 0).toWord F d, ((t.leaf j m s).vec.tree 1).toWord F d⟩ =
        .inl (vec j m s).toWord) :
    let tC : Tree (ZMod (F.order d)) (F.Carrier d) k _ :=
      { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
    let opens := (indexPairs (2 ^ k)).map fun p =>
      if h : p.1 < 2 ^ k ∧ p.2 < 3 then
        ((tC.vAt ⟨p.1, h.1⟩ ⟨p.2, h.2⟩).val, (tC.γAt ⟨p.1, h.1⟩ ⟨p.2, h.2⟩).val)
      else (0, 0)
    let open0 := ((tC.vAt ⟨0, Nat.two_pow_pos k⟩ 0).val, (tC.γAt ⟨0, Nat.two_pow_pos k⟩ 0).val)
    let badDisc? := ((indexTriples (2 ^ k)).map fun p =>
        if h : p.1 < 2 ^ k ∧ p.2.1 < 3 ∧ p.2.2 < 3 then
          (tC.discAt ⟨p.1, h.1⟩ ⟨p.2.1, h.2.1⟩ ⟨p.2.2, h.2.2⟩).toWord
        else ⟨[], [], 0⟩).find? (decompIsNonzeroWord (F.order d))
    let badOpen? := opens.find? fun op => decide (op ≠ open0)
    F.rangeExtractIPAWord d (t.toWord F d) =
      if badDisc?.isSome then
        let δ := badDisc?.getD ⟨[], [], 0⟩
        .relation ⟨0, δ.a ++ δ.b ++ [δ.z % F.order d, 0]⟩
      else if badOpen?.isSome then
        let open1 := badOpen?.getD (0, 0)
        .relation ⟨subModNat (F.order d) open1.1 open0.1,
          List.replicate (2 * 2 ^ k) 0 ++ [subModNat (F.order d) open1.2 open0.2, 0]⟩
      else
        .opening (natOfBitsWord (F.order d) (asOpeningToWord tC.asOpening).aL) open0.2 := by
  have hleaf' (j : Fin (2 ^ k)) (m s : Fin 3) :
      F.leafAtTriple d (2 ^ k) (t.toWord F d) (j.val, m.val, s.val) = .inl (vec j m s).toWord := by
    dsimp only [leafAtTriple]
    rw [F.treeLeaf_toWord d t j m s, Tree.toWord, List.getD_ofFn]
    exact hleaf j m s
  rw [F.rangeExtractIPAWord_eq_clearWord_of_all_inl d t vec hleaf']
  dsimp only [rangeExtractClearWord]
  rw [F.asOpening_toWord d t vec rfl, F.discAt_map_toWord d t vec rfl,
    F.opens_map_toWord d t vec, indexPairs_getD_0 (Nat.two_pow_pos k),
    dite_eq_left_of_eq_true (eq_true (And.intro (Nat.two_pow_pos k) (by decide : 0 < 3)))]
  rfl

private lemma rangeExtractIPAWord_eq_opens_of_clear (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hleaf : ∀ (j : Fin (2 ^ k)) (m s : Fin 3),
      F.rangeExtractLeafWord d (2 ^ k) (t.y j).val.val
        ⟨(t.leaf j m s).τx.val, (t.leaf j m s).μ.val, (t.leaf j m s).tHat.val,
          ((t.leaf j m s).vec.w 0).val.val, ((t.leaf j m s).vec.w 1).val.val,
          ((t.leaf j m s).vec.tree 0).toWord F d, ((t.leaf j m s).vec.tree 1).toWord F d⟩ =
        .inl (vec j m s).toWord)
    (hdisc : ∀ j m s,
      ({ t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } } :
        Tree (ZMod (F.order d)) (F.Carrier d) k _).discAt j m s = ⟨0, 0, 0⟩) :
    let tC : Tree (ZMod (F.order d)) (F.Carrier d) k _ :=
      { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
    let opens := (indexPairs (2 ^ k)).map fun p =>
      if h : p.1 < 2 ^ k ∧ p.2 < 3 then
        ((tC.vAt ⟨p.1, h.1⟩ ⟨p.2, h.2⟩).val, (tC.γAt ⟨p.1, h.1⟩ ⟨p.2, h.2⟩).val)
      else (0, 0)
    let open0 := ((tC.vAt ⟨0, Nat.two_pow_pos k⟩ 0).val, (tC.γAt ⟨0, Nat.two_pow_pos k⟩ 0).val)
    let badOpen? := opens.find? fun op => decide (op ≠ open0)
    F.rangeExtractIPAWord d (t.toWord F d) =
      if badOpen?.isSome then
        let open1 := badOpen?.getD (0, 0)
        .relation ⟨subModNat (F.order d) open1.1 open0.1,
          List.replicate (2 * 2 ^ k) 0 ++ [subModNat (F.order d) open1.2 open0.2, 0]⟩
      else
        .opening (natOfBitsWord (F.order d) (asOpeningToWord tC.asOpening).aL) open0.2 := by
  let tC : Tree (ZMod (F.order d)) (F.Carrier d) k _ :=
    { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
  rw [F.rangeExtractIPAWord_eq_clearWord_with_opens d t vec hleaf]
  have hbd : (((indexTriples (2 ^ k)).map fun p =>
      if h : p.1 < 2 ^ k ∧ p.2.1 < 3 ∧ p.2.2 < 3 then
        (tC.discAt ⟨p.1, h.1⟩ ⟨p.2.1, h.2.1⟩ ⟨p.2.2, h.2.2⟩).toWord else ⟨[], [], 0⟩).find?
      (decompIsNonzeroWord (F.order d))) = none := by
    rw [List.find?_eq_none]
    rintro δ hδ
    obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp hδ
    have hp := mem_indexTriples.mp hpMem
    simp only [dite_eq_left_of_eq_true (eq_true hp), decompIsNonzeroWord_toWord,
      decide_eq_true_eq, not_or, not_not]
    have hd := hdisc ⟨p.1, hp.1⟩ ⟨p.2.1, hp.2.1⟩ ⟨p.2.2, hp.2.2⟩
    exact ⟨congrArg (·.a) hd, congrArg (·.b) hd, congrArg (·.z) hd⟩
  rw [hbd]
  rfl

/-- When every leaf of `t.toWord F d` extracts cleanly to `vec` and two `(y, z)` branches disagree
on `(vAt, γAt)`, `rangeExtractIPAWord` outputs a `.relation` result. -/
theorem rangeExtractIPAWord_eq_relation_of_clear (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hleaf : ∀ (j : Fin (2 ^ k)) (m s : Fin 3),
      F.rangeExtractLeafWord d (2 ^ k) (t.y j).val.val
        ⟨(t.leaf j m s).τx.val, (t.leaf j m s).μ.val, (t.leaf j m s).tHat.val,
          ((t.leaf j m s).vec.w 0).val.val, ((t.leaf j m s).vec.w 1).val.val,
          ((t.leaf j m s).vec.tree 0).toWord F d, ((t.leaf j m s).vec.tree 1).toWord F d⟩ =
        .inl (vec j m s).toWord)
    {j₁ : Fin (2 ^ k)} {m₁ : Fin 3}
    (hne : let tC : Tree (ZMod (F.order d)) (F.Carrier d) k _ :=
        { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
      (tC.vAt j₁ m₁, tC.γAt j₁ m₁) ≠ (tC.vAt ⟨0, Nat.two_pow_pos k⟩ 0,
        tC.γAt ⟨0, Nat.two_pow_pos k⟩ 0)) :
    (F.rangeExtractIPAWord d (t.toWord F d)).relation?.isSome = true := by
  let tC : Tree (ZMod (F.order d)) (F.Carrier d) k _ :=
    { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
  rw [F.rangeExtractIPAWord_eq_clearWord_with_opens d t vec hleaf]
  have hneVal : ((tC.vAt j₁ m₁).val, (tC.γAt j₁ m₁).val) ≠
      ((tC.vAt ⟨0, Nat.two_pow_pos k⟩ 0).val, (tC.γAt ⟨0, Nat.two_pow_pos k⟩ 0).val) := fun h =>
    hne (Prod.ext (ZMod.val_injective _ (Prod.mk.inj h).1)
      (ZMod.val_injective _ (Prod.mk.inj h).2))
  have hsome : ((((indexPairs (2 ^ k)).map fun p => if h : p.1 < 2 ^ k ∧ p.2 < 3 then
      ((tC.vAt ⟨p.1, h.1⟩ ⟨p.2, h.2⟩).val, (tC.γAt ⟨p.1, h.1⟩ ⟨p.2, h.2⟩).val) else (0, 0)).find?
      fun op => decide (op ≠ ((tC.vAt ⟨0, Nat.two_pow_pos k⟩ 0).val,
        (tC.γAt ⟨0, Nat.two_pow_pos k⟩ 0).val))).isSome) = true := by
    by_contra hfalse
    have hnone : (((indexPairs (2 ^ k)).map fun p => if h : p.1 < 2 ^ k ∧ p.2 < 3 then
        ((tC.vAt ⟨p.1, h.1⟩ ⟨p.2, h.2⟩).val, (tC.γAt ⟨p.1, h.1⟩ ⟨p.2, h.2⟩).val) else (0, 0)).find?
        fun op => decide (op ≠ ((tC.vAt ⟨0, Nat.two_pow_pos k⟩ 0).val,
          (tC.γAt ⟨0, Nat.two_pow_pos k⟩ 0).val))) = none := by
      simpa using hfalse
    have hmem := List.find?_eq_none.mp hnone ((tC.vAt j₁ m₁).val, (tC.γAt j₁ m₁).val)
      (List.mem_map.mpr ⟨(j₁.val, m₁.val), mem_indexPairs.mpr (And.intro j₁.isLt m₁.isLt), by
        simp [j₁.isLt, m₁.isLt]⟩)
    exact hneVal (by simpa using hmem)
  dsimp only
  rw [hsome]
  simp only [↓reduceIte]
  split_ifs <;> simp [RangeExtractResultWord.relation?]

/-- When every leaf of `t.toWord F d` extracts cleanly to `vec`, every clear-tree discrepancy
vanishes, and every `(y, z)` branch has the same `(vAt, γAt)` as `(0, 0)`, `rangeExtractIPAWord`
returns `.opening (natOfBits tC.asOpening.aL) (tC.γAt ⟨0, _⟩ 0).val`. -/
theorem rangeExtractIPAWord_eq_opening_of_clear (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hleaf : ∀ (j : Fin (2 ^ k)) (m s : Fin 3),
      F.rangeExtractLeafWord d (2 ^ k) (t.y j).val.val
        ⟨(t.leaf j m s).τx.val, (t.leaf j m s).μ.val, (t.leaf j m s).tHat.val,
          ((t.leaf j m s).vec.w 0).val.val, ((t.leaf j m s).vec.w 1).val.val,
          ((t.leaf j m s).vec.tree 0).toWord F d, ((t.leaf j m s).vec.tree 1).toWord F d⟩ =
        .inl (vec j m s).toWord)
    (hdisc : ∀ j m s,
      ({ t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } } :
        Tree (ZMod (F.order d)) (F.Carrier d) k _).discAt j m s = ⟨0, 0, 0⟩)
    (hconst : ∀ j m, let tC : Tree (ZMod (F.order d)) (F.Carrier d) k _ :=
        { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
      (tC.vAt j m, tC.γAt j m) = (tC.vAt ⟨0, Nat.two_pow_pos k⟩ 0,
        tC.γAt ⟨0, Nat.two_pow_pos k⟩ 0)) :
    let tC : Tree (ZMod (F.order d)) (F.Carrier d) k _ :=
      { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
    F.rangeExtractIPAWord d (t.toWord F d) =
      .opening (natOfBits tC.asOpening.aL) (tC.γAt ⟨0, Nat.two_pow_pos k⟩ 0).val := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let tC : Tree (ZMod (F.order d)) (F.Carrier d) k _ :=
    { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
  rw [F.rangeExtractIPAWord_eq_opens_of_clear d t vec hleaf hdisc]
  have hnone : (((indexPairs (2 ^ k)).map fun p => if h : p.1 < 2 ^ k ∧ p.2 < 3 then
      ((tC.vAt ⟨p.1, h.1⟩ ⟨p.2, h.2⟩).val, (tC.γAt ⟨p.1, h.1⟩ ⟨p.2, h.2⟩).val) else (0, 0)).find?
      fun op => decide (op ≠ ((tC.vAt ⟨0, Nat.two_pow_pos k⟩ 0).val,
        (tC.γAt ⟨0, Nat.two_pow_pos k⟩ 0).val))) = none := by
    rw [List.find?_eq_none]
    rintro op hop
    obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp hop
    have hp := mem_indexPairs.mp hpMem
    have hcm := hconst ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩
    simp only [dite_eq_left_of_eq_true (eq_true hp), decide_eq_true_eq, ne_eq, not_not,
      Prod.mk.injEq]
    exact ⟨congrArg ZMod.val (congrArg Prod.fst hcm), congrArg ZMod.val (congrArg Prod.snd hcm)⟩
  rw [hnone]
  simp [asOpeningToWord, natOfBitsWord_toWord]

/-! ### Inline non-vacuity witnesses -/

/-- Non-vacuity of `rangeExtractIPAWord` and its soundness specifications on an honest `k = 0`
accepting transcript tree for `v = 1 < 2 ^ 2 ^ 0`, together with `ComputableInPolyTime`. -/
private example (F : PrimeOrderGroupFamily) (d : F.Desc)
    (gens : Fin (2 * 2 ^ 0 + 2) → F.Carrier d) (γ : ZMod (F.order d))
    (y : Fin 1 → (ZMod (F.order d))ˣ) (z : Fin 3 → (ZMod (F.order d))ˣ)
    (hz : Function.Injective z) (x : Fin 3 → (ZMod (F.order d))ˣ)
    (hx : Function.Injective x) (w : Fin 2 → (ZMod (F.order d))ˣ) (hw : w 0 ≠ w 1) :
    let pp := F.rangeParamsOfVec d 0 gens
    let V := (1 : ZMod (F.order d)) • pp.g + γ • pp.h
    let c : Coins (ZMod (F.order d)) 0 := ⟨0, 0, 0, 0, 0, 0⟩
    let pf (m s : Fin 3) := prove pp 1 γ c ⟨y 0, (z m : ZMod (F.order d)), x s, w 0, Fin.elim0⟩
    let t : Tree (ZMod (F.order d)) (F.Carrier d) 0
        (IPALeaf (ZMod (F.order d)) (F.Carrier d) 0) :=
      { A := (pf 0 0).A
        S := (pf 0 0).S
        y := y
        y_injective := fun i j _ => Fin.ext (by omega)
        z := fun _ => z
        z_injective := fun _ => hz
        T₁ := fun _ m => (pf m 0).T₁
        T₂ := fun _ m => (pf m 0).T₂
        x := fun _ _ s => (x s : ZMod (F.order d))
        x_injective := fun _ _ _ _ h => hx (Units.ext h)
        leaf := fun _ m s =>
          { τx := (pf m s).τx
            μ := (pf m s).μ
            tHat := (pf m s).tHat
            vec := ⟨w, hw, fun _ => .leaf (pf m s).ipa.finalA (pf m s).ipa.finalB⟩ } }
    t.Accepts pp V pp.IPALeafAccepts ∧
    (match F.rangeExtractIPAWord d (t.toWord F d) with
      | .opening v γ' => v < 2 ^ 2 ^ 0 ∧ γ' < F.order d ∧
          V = (v : ZMod (F.order d)) • pp.g + (γ' : ZMod (F.order d)) • pp.h
      | .relation rel => F.IsVectorRelation d gens rel) ∧
    ComputableInPolyTime (fun p : F.Desc × RangeIPATreeWord => F.rangeExtractIPAWord p.1 p.2)
      (encProd F.encDesc encRangeIPATreeWord) encRangeExtractResultWord := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  intro pp V c pf t
  have hAcc : t.Accepts pp V pp.IPALeafAccepts := fun j m s => by
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    have hv := verifies_prove pp (v := 1) (by decide) γ c
      ⟨y 0, (z m : ZMod (F.order d)), x s, w 0, Fin.elim0⟩
    refine ⟨?_, fun b => ?_⟩
    · simpa [V, t, pf, prove] using hv.1
    · have hvb := (verifies_prove pp (v := 1) (by decide) γ c
        ⟨y 0, (z m : ZMod (F.order d)), x s, w b, Fin.elim0⟩).2
      simpa [t, pf, prove, IPATree.Accepts, IPAVerifies, ipaProve, ipaFinalGens, ipaFinalTarget]
        using hvb
  refine ⟨hAcc, ?_, F.computableInPolyTime_rangeExtractIPAWord (by realize_ppt) (by realize_ppt)⟩
  cases hext : F.rangeExtractIPAWord d (t.toWord F d) with
  | opening v γ' => exact F.rangeExtractIPAWord_opening_spec d gens V t hAcc hext
  | relation rel => exact F.rangeExtractIPAWord_relation_spec d gens V t hAcc hext

end Cslib.Crypto.PrimeOrderGroupFamily
