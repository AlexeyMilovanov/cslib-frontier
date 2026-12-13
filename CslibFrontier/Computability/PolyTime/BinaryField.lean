/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ZModLinAlg
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-time binary-field operations

Trial division and exhaustive irreducible-polynomial search are polynomial in the **unary
search bound**, not in the degree. Coordinate multiplication is polynomial uniformly in its
table. These certificates are shared by affine dispersers, hardness encodings and small-bias
spaces; logarithmic degrees make the search polynomial in the latter constructions' parameters.

## Main results

* `Cslib.BinaryField.computableInPolyTime_leastIrreducibleCode`: bounded modulus search.
* `Cslib.BinaryField.computableInPolyTime_fieldMul`: coordinate multiplication.
* `Cslib.BinaryField.computableInPolyTime_traceVector`: polynomial-time basis trace vector.
* `Cslib.BinaryField.computableInPolyTime_fieldTable`: polynomial-time multiplication table when
  `2 ^ k` is polynomially bounded.
* `Cslib.BinaryField.powerWord_polyTime`: polynomial-time coordinate powering.
* `Cslib.BinaryField.powerWordBinary_polyTime`: coordinate powering polynomial in the binary
  length of the exponent.
* `Cslib.BinaryField.exactOrder_polyTime`: a polynomial-time test with unary width and order.
* `Cslib.BinaryField.computableInPolyTime_findPrimitiveCode`: primitive-modulus search with the
  field cardinality supplied in unary.
* `Cslib.BinaryField.pivotBasisOfWords`: compute a pivot basis from binary coordinate rows.
-/

public section

namespace Cslib.BinaryField

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Binary polynomials -/

/-- Multiplication by `X` modulo a binary polynomial, on coefficient lists. -/
@[fun_prop]
theorem computableInPolyTime_mulXMod :
    ComputableInPolyTime (fun p : List Bool × List Bool => mulXMod p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold mulXMod
  fun_prop

private theorem length_mulXMod_le (g r : List Bool) : (mulXMod g r).length ≤ g.length - 1 :=
  List.length_take_le _ _

/-- Modular multiplication scans the multiplier's bits with a bounded shift register
and a degree-width partial product. The first operand may be supplied at the modulus width. -/
@[fun_prop]
theorem computableInPolyTime_modMulBits :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => modMulBits p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) encBits := by
  have hstep : ComputableInPolyTime
      (fun q : (List Bool × (List Bool × List Bool)) × Bool => modStep q.1.1 q.1.2 q.2)
      (encProd (encProd encBits (encProd encBits encBits)) encBool)
      (encProd encBits encBits) := by
    unfold modStep
    fun_prop
  have hinit : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      (p.2.1, List.replicate (p.1.length - 1) false))
      (encProd encBits (encProd encBits encBits)) (encProd encBits encBits) := by
    fun_prop
  have h := (foldlWith_spec (encA := encBool) (encL := encBits) (par := Prod.fst)
    (list := fun p => p.2.2) (step := modStep) (by polytime) (by polytime) hinit hstep
    (fun p _ state => state.1.length ≤ max p.1.length p.2.1.length ∧
      state.2.length ≤ p.1.length - 1)
    (fun p => by simp) (fun p _ state value _ h => by
      refine ⟨(length_mulXMod_le _ _).trans (by omega), ?_⟩
      simp only [modStep]
      split_ifs
      · simp only [List.length_zipWith]
        omega
      · exact h.2)
    (size := fun p => 3 * (p.1.length + p.2.1.length) + 1)
    (.of_forall_le 3 1 fun p => by simp; omega)
    (fun p _ state _ h => by simp [encProd_apply]; omega)).1
  exact (snd encBits encBits).comp h

/-- Reduction is the same scan starting with the degree-width representative of one. -/
@[fun_prop]
theorem computableInPolyTime_modBits :
    ComputableInPolyTime (fun p : List Bool × List Bool => modBits p.1 p.2)
      (encProd encBits encBits) encBits :=
  computableInPolyTime_modMulBits.comp
    (show ComputableInPolyTime (fun p : List Bool × List Bool =>
      (p.1, (true :: List.replicate (p.1.length - 2) false).take (p.1.length - 1), p.2))
      (encProd encBits encBits) (encProd encBits (encProd encBits encBits)) from by fun_prop)

/-- The binary digits of a unary natural. -/
theorem computableInPolyTime_bits_unary :
    ComputableInPolyTime Nat.bits encUnary encBits :=
  (of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits) fun _ => rfl).comp
    unary_to_binary

/-- The irreducibility test by trial division, on a unary code. -/
@[fun_prop]
theorem computableInPolyTime_isIrreducibleCode :
    ComputableInPolyTime isIrreducibleCode encUnary encBool := by
  unfold isIrreducibleCode divisorPasses
  have := computableInPolyTime_bits_unary
  fun_prop

/-- The exhaustive search for the least irreducible code below a unary bound. -/
@[fun_prop]
theorem computableInPolyTime_leastIrreducibleCode :
    ComputableInPolyTime (fun q : ℕ × ℕ => leastIrreducibleCode q.1 q.2)
      (encProd encUnary encUnary) encUnary := by
  unfold leastIrreducibleCode
  fun_prop

/-- The remainders of the powers of `X`. -/
@[fun_prop]
theorem computableInPolyTime_powerTable :
    ComputableInPolyTime powerTable encBits (encList encBits) := by
  unfold powerTable
  fun_prop


/-- A multiplication table, as a list of rows of coordinate words. -/
abbrev encTable : List (List (List Bool)) ↪ List Bool :=
  encList (encList encBits)

/-- An entry of a computed multiplication table. -/
@[fun_prop]
theorem computableInPolyTime_tableEntry {α : Type} {input : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {u w : α → ℕ}
    (htab : ComputableInPolyTime tab input encTable)
    (hu : ComputableInPolyTime u input encUnary)
    (hw : ComputableInPolyTime w input encUnary) :
    ComputableInPolyTime (fun a => tableEntry (tab a) (u a) (w a)) input encBits :=
  ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.listGetDWithInput htab hu []) hw []

/-- **Multiplication in coordinates**, uniformly in the multiplication table: the sum of at most
`n ^ 2` table entries, `n` the number of rows. -/
@[fun_prop]
theorem computableInPolyTime_fieldMul : ComputableInPolyTime
    (fun p : List (List (List Bool)) × List Bool × List Bool => fieldMul p.1 p.2.1 p.2.2)
    (encProd encTable (encProd encBits encBits)) encBits := by
  unfold fieldMul
  fun_prop

/-- Multiplication in coordinates, as a composition rule. -/
@[fun_prop]
theorem computableInPolyTime_fieldMul' {α : Type} {input : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {a b : α → List Bool}
    (htab : ComputableInPolyTime tab input encTable)
    (ha : ComputableInPolyTime a input encBits)
    (hb : ComputableInPolyTime b input encBits) :
    ComputableInPolyTime (fun x => fieldMul (tab x) (a x) (b x)) input encBits := by
  polytime

/-- The multiplication table of the power basis, from the coefficient list of the modulus. -/
@[fun_prop]
theorem computableInPolyTime_powerMulTable :
    ComputableInPolyTime powerMulTable encBits encTable := by
  unfold powerMulTable
  fun_prop

/-- The traces of the basis elements can be extracted in polynomial time from the
coordinate multiplication table. -/
@[fun_prop]
theorem computableInPolyTime_traceVector {α : Type} {input : α ↪ List Bool}
    {tab : α → List (List (List Bool))}
    (htab : ComputableInPolyTime tab input encTable) :
    ComputableInPolyTime (fun a => traceVector (tab a)) input encBits := by
  unfold traceVector
  fun_prop

/-- Construct the binary-field multiplication table when the number of field elements
is polynomially bounded in the encoded input length. -/
theorem computableInPolyTime_fieldTable {α : Type} {input : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary)
    (hsize : PolyBounded (fun a => (input a).length) (fun a => 2 ^ k a)) :
    ComputableInPolyTime (fun a => fieldTable (k a)) input encTable := by
  have _ : ComputableInPolyTime (fun a => 2 ^ k a) input encUnary := by
    simpa only [Function.comp_def, BitString.length_enumList] using
      (length_list encBits).comp (bitsEnumList_of_polyBounded hk hsize)
  have _ : ComputableInPolyTime (fun a => 2 ^ (k a + 1)) input encUnary := by
    simp only [pow_succ]
    polytime
  have _ := computableInPolyTime_bits_unary
  polytime [fieldTable, modulusBits]

/-- Coordinate powering is polynomial-time in the unary exponent, input word and table. -/
@[fun_prop]
theorem powerWord_polyTime {α : Type} {encIn : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {x : α → List Bool} {i : α → ℕ}
    (htab : ComputableInPolyTime tab encIn encTable)
    (hx : ComputableInPolyTime x encIn encBits)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun a => powerWord (tab a) (x a) (i a)) encIn encBits := by
  unfold powerWord
  refine iterateWithInput_of_bounded_growth hi (const [true]) (by polytime)
    ⟨((length_list (encList encBits)).comp htab).polyBounded, fun a z => by simp⟩

/-- Square-and-multiply is polynomial time in the table, coordinate word, and binary exponent.
The storage bound holds for arbitrary supplied tables and words. -/
@[fun_prop]
theorem powerWordBinary_polyTime {α : Type} {encIn : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {x : α → List Bool} {i : α → ℕ}
    (htab : ComputableInPolyTime tab encIn encTable)
    (hx : ComputableInPolyTime x encIn encBits)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun a => powerWordBinary (tab a) (x a) (i a)) encIn encBits := by
  let encState := encProd encBits encBits
  have hstep : ComputableInPolyTime
      (fun p => BitString.powStep (fieldMul p.1.1) p.1.2 p.2)
      (encProd (encProd encTable encState) encBool) encState := by
    polytime [BitString.powStep]
  have hrows := ((length_list (encList encBits)).comp htab).polyBounded
  have hfold := foldlWith_of_bounded_growth (step := fun t => BitString.powStep (fieldMul t))
    htab (natBits.comp hi) (hx.prod (const [true])) hstep
    (((PolyBounded.const 3).mul hrows).add (.const 1)) (fun a state bit _ => by
      cases bit <;> simp only [BitString.powStep, Bool.false_eq_true, ite_false, ite_true,
        length_encProd, encBits_apply, length_fieldMul, Function.comp_apply] <;> omega)
  exact hfold.snd'

private theorem wordIsOne_polyTime {I : Type} {enc : I ↪ List Bool} {n : I → ℕ}
    {w : I → List Bool} (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun i => wordIsOne (n i) (w i)) enc encBool := by
  unfold wordIsOne
  fun_prop

attribute [local fun_prop] wordIsOne_polyTime

/-- The order test is polynomial in the input lengths for a supplied multiplication table,
coordinate word, and unary width and order. -/
@[fun_prop]
theorem exactOrder_polyTime {I : Type} {enc : I ↪ List Bool} {n d : I → ℕ}
    {tab : I → List (List (List Bool))} {w : I → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (htab : ComputableInPolyTime tab enc encTable)
    (hd : ComputableInPolyTime d enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun i => exactOrder (n i) (tab i) (d i) (w i)) enc encBool := by
  unfold exactOrder
  fun_prop

attribute [local fun_prop] computableInPolyTime_bits_unary in
/-- Finding a primitive modulus is polynomial in the unary cardinality. The result is an optional
unary code, bounded by twice the cardinality. -/
@[fun_prop]
theorem computableInPolyTime_findPrimitiveCode :
    ComputableInPolyTime findPrimitiveCode encUnary (encOption encUnary) := by
  unfold findPrimitiveCode
  fun_prop

/-! ### Pivot bases from coordinate words -/

open Cslib.Complexity.ZModLinAlg

/-- View a raw bit word as a framed vector of binary naturals, in the same coordinate order. -/
@[fun_prop]
theorem computableInPolyTime_boolToNatVector :
    ComputableInPolyTime (List.map Bool.toNat) encBits encZModVec :=
  (map (of_finite Bool.toNat)).comp (bits_encList_polyTime encBool).1

/-- Interpreting the bits of a basis word as binary naturals gives the original coordinates. -/
theorem toZModVec_basisEquivBits {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    {n : ℕ} (B : Module.Basis (Fin n) (ZMod 2) M) (x : M) :
    toZModVec 2 n ((List.ofFn (basisEquivBits B x)).map Bool.toNat) = B.equivFun x := by
  funext i
  rw [toZModVec_apply]
  change (((List.ofFn (basisEquivBits B x)).map Bool.toNat).getD i (false.toNat) : ZMod 2) = _
  rw [List.getD_map, List.getD_ofFn]
  exact BitString.bitEquiv.symm_apply_apply _

/-- A pivot basis for a subspace in ambient coordinates tests membership of its encoded words. -/
theorem inSpanBool_basisEquivBits_iff {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {n : ℕ} (B : Module.Basis (Fin n) (ZMod 2) M) {L : Submodule (ZMod 2) M}
    {pivots : PivotBasis} (hpivots : IsPivotBasis 2 n pivots)
    (hspan : spanOfBasis 2 n pivots = L.map B.equivFun.toLinearMap) (x : M) :
    inSpanBool 2 pivots ((List.ofFn (basisEquivBits B x)).map Bool.toNat) = true ↔ x ∈ L := by
  have hlen : ((List.ofFn (basisEquivBits B x)).map Bool.toNat).length = n := by simp
  rw [inSpanBool_eq_true_iff (by decide) hpivots hlen, toZModVec_basisEquivBits, hspan,
    Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

/-- Insert fixed-width binary coordinate words into an initially empty pivot basis. -/
@[expose] def pivotBasisOfWords (words : List (List Bool)) : PivotBasis :=
  vecListInsert 2 [] (words.map (List.map Bool.toNat))

/-- Converting a framed list of raw binary coordinate words to a pivot basis is polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_pivotBasisOfWords :
    ComputableInPolyTime pivotBasisOfWords (encList encBits) encPivotBasis :=
  computableInPolyTime_vecListInsert.comp
    ((const (2, [])).prod (map computableInPolyTime_boolToNatVector))

/-- On the encoded vectors of a subspace basis, pivot reduction preserves their span
in the ambient basis coordinates and produces a valid binary pivot basis. -/
theorem pivotBasisOfWords_of_basis {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {n k : ℕ} (B : Module.Basis (Fin n) (ZMod 2) M) {L : Submodule (ZMod 2) M}
    (b : Module.Basis (Fin k) (ZMod 2) L) :
    let words := List.ofFn fun i => List.ofFn (basisEquivBits B (b i).val)
    let pivots := pivotBasisOfWords words
    IsPivotBasis 2 n pivots ∧ spanOfBasis 2 n pivots = L.map B.equivFun.toLinearMap := by
  let words := List.ofFn fun i => List.ofFn (basisEquivBits B (b i).val)
  have hlength : ∀ v ∈ words.map (List.map Bool.toNat), v.length = n := by
    intro v hv
    obtain ⟨_, hword, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hword
    simp
  have hempty : IsPivotBasis 2 n [] := by simp [IsPivotBasis]
  change IsPivotBasis 2 n (pivotBasisOfWords words) ∧ _
  refine ⟨isPivotBasis_vecListInsert Nat.prime_two hempty hlength, ?_⟩
  change spanOfBasis 2 n (vecListInsert 2 [] (words.map (List.map Bool.toNat))) = _
  rw [spanOfBasis_vecListInsert Nat.prime_two hempty hlength, spanOfBasis_nil, bot_sup_eq]
  have hset : {v | ∃ w ∈ words.map (List.map Bool.toNat), v = toZModVec 2 n w} =
      (B.equivFun.toLinearMap.comp L.subtype) '' Set.range b := by
    rw [← Set.range_comp]
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨_, hword, rfl⟩ := List.mem_map.mp hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hword
      exact ⟨i, (toZModVec_basisEquivBits B (b i).val).symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨_, List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩, ?_⟩
      exact (toZModVec_basisEquivBits B (b i).val).symm
  rw [hset, ← Submodule.map_span, b.span_eq, Submodule.map_top, LinearMap.range_comp,
    Submodule.range_subtype]

end Cslib.BinaryField
