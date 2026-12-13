/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Power
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
public import CslibFrontier.Foundations.FieldTheory.Finite.Coordinates
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Multiplication tables of explicit binary fields

The modulus is found by trial division. Remainders of powers of `X` give the multiplication
table of the power basis, shared by hardness encodings and the powering small-bias construction.

## Main definitions

* `Cslib.BinaryField.powerMulTable`: the power-basis multiplication table for a supplied modulus.
* `Cslib.BinaryField.modulusBasis`: the ordered power basis for a supplied monic binary modulus.
* `Cslib.BinaryField.fieldTable`: the multiplication table in degree `w`.
* `Cslib.BinaryField.powerWord`: coordinate powering by repeated multiplication against a table.
* `Cslib.BinaryField.powerWordBinary`: square-and-multiply on the exponent's binary digits.
* `Cslib.BinaryField.exactOrder`: test a proposed positive multiplicative order from coordinates.
* `Cslib.BinaryField.findPrimitiveCode`: search for a primitive modulus at a given cardinality.

## Main results

* `Cslib.BinaryField.fieldOfBits_modulusBasis`: decoding uses the modulus-degree prefix.
* `Cslib.BinaryField.map_fieldOfBits_of_canonical_modulus`: the two power-basis decoders agree
  under the quotient equivalence when the supplied modulus is canonical.
* `Cslib.BinaryField.isMulTable_modulusBasis`: the computed table multiplies in this basis.
* `Cslib.BinaryField.isMulTable_powerMulTable`: correctness for any power basis and monic modulus
  vanishing at its generator.
* `Cslib.BinaryField.isMulTable_fieldTable`: correctness of the table for every nonzero degree.
* `Cslib.BinaryField.fieldOfBits_powerWord`: coordinate powering evaluates to exponentiation in
  `BinaryField w`.
* `Cslib.BinaryField.exactOrder_iff`: correctness of the order test for a supplied multiplication
  table in a basis whose first coordinate represents one.
* `Cslib.BinaryField.exists_findPrimitiveCode`: the search returns a correct modulus code at
  every positive degree.
-/

@[expose] public section

namespace Cslib.BinaryField

open Finset Polynomial BitString

/-- The multiplication table of the power basis modulo the binary polynomial with coefficient
list `g`: entry `(u, v)` lists the coefficients of the remainder of `X ^ (u + v)`. -/
def powerMulTable (g : List Bool) : List (List (List Bool)) :=
  (List.range (g.length - 1)).map fun u => (List.range (g.length - 1)).map fun v =>
    (powerTable g).getD (u + v) []

/-- Remainders of powers give a multiplication table for any power basis whose generator
is a root of the supplied monic binary polynomial. -/
theorem isMulTable_powerMulTable {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {l : List Bool} {q : ℕ} (hlen : l.length = q) (α : F)
    (hα : (polyOfBits (l ++ [true])).aeval α = 0)
    (b : Module.Basis (Fin q) (ZMod 2) F) (hb : ∀ i : Fin q, b i = α ^ i.val) :
    IsMulTable b (powerMulTable (l ++ [true])) := by
  have hglen : (l ++ [true]).length - 1 = q := by simp [hlen]
  refine ⟨by simp [powerMulTable, hlen], fun u v => ?_⟩
  have hentry : tableEntry (powerMulTable (l ++ [true])) u v =
      (powerTable (l ++ [true])).getD (u + v) [] := by
    simp only [tableEntry, powerMulTable, hglen]
    rw [List.getD_map_range _ [] u.isLt, List.getD_map_range _ [] v.isLt]
  have huv : (u : ℕ) + v < 2 * l.length := by omega
  rw [hb u, hb v, ← pow_add, pow_eq_sum_powerTable l hα huv,
    fieldOfBits, ofBits, hentry, hlen, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [hb i]

/-- The coefficient list of the modulus of the explicit binary field of degree `w`. -/
def modulusBits (w : ℕ) : List Bool := (leastIrreducibleCode (2 ^ (w + 1)) w).bits

/-- The multiplication table of the explicit binary field of degree `w`. -/
def fieldTable (w : ℕ) : List (List (List Bool)) := powerMulTable (modulusBits w)

/-- The coefficient list of the modulus is the coefficient list of `leastIrreducible w`. -/
theorem polyOfBits_modulusBits {w : ℕ} (hw : w ≠ 0) :
    polyOfBits (modulusBits w) = leastIrreducible w := by
  rw [modulusBits, polyOfBits_bits, polyOfCode_leastIrreducibleCode hw le_rfl]

/-- The coefficient list of the modulus has length `w + 1` and ends with a one. -/
theorem exists_modulusBits_eq {w : ℕ} (hw : w ≠ 0) :
    ∃ l : List Bool, modulusBits w = l ++ [true] ∧ l.length = w := by
  have hne : leastIrreducibleCode (2 ^ (w + 1)) w ≠ 0 := by
    intro h
    have := polyOfCode_leastIrreducibleCode hw (le_refl (2 ^ (w + 1)))
    rw [h, polyOfCode_zero] at this
    exact (irreducible_leastIrreducible w).ne_zero this.symm
  obtain ⟨hl, _, hlen⟩ := bits_dropLast_polyOfCode_spec hne
  refine ⟨_, hl, hlen.trans ?_⟩
  rw [polyOfCode_leastIrreducibleCode hw le_rfl, natDegree_leastIrreducible hw]

/-- The binary modulus word includes the monic coefficient at index `w`. -/
theorem length_modulusBits {w : ℕ} (hw : w ≠ 0) : (modulusBits w).length = w + 1 := by
  obtain ⟨l, hl, hlen⟩ := exists_modulusBits_eq hw
  rw [hl, List.length_append, List.length_singleton, hlen]

/-- The basis of the explicit binary field used by the program. -/
local notation "𝔅" => BinaryField.basis

/-- **The table multiplies**: `fieldTable w` is a multiplication table of the power basis of the
explicit binary field of degree `w`. -/
theorem isMulTable_fieldTable {w : ℕ} (hw : w ≠ 0) : IsMulTable (𝔅 hw) (fieldTable w) := by
  obtain ⟨l, hl, hlen⟩ := exists_modulusBits_eq hw
  subst hlen
  have hα : aeval (AdjoinRoot.root (leastIrreducible l.length))
      (polyOfBits (l ++ [true])) = 0 := by
    rw [← hl, polyOfBits_modulusBits hw, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [fieldTable, hl]
  exact isMulTable_powerMulTable rfl _ hα (𝔅 hw) (BinaryField.basis_apply hw)

variable {w : ℕ}

/-- The element with given coordinates in the power basis is the element with these bits. -/
theorem fieldOfBits_basis (hw : w ≠ 0) (a : List Bool) :
    fieldOfBits (BinaryField.basis hw) a =
      (BinaryField.equivBits hw).symm fun j => a.getD j false := by
  rw [fieldOfBits, ofBits, BinaryField.equivBits_symm_apply]

/-- The element with the bits of `v` as coordinates. -/
theorem fieldOfBits_ofFn (hw : w ≠ 0) (v : BitString w) :
    fieldOfBits (BinaryField.basis hw) (List.ofFn v) = (equivBits hw).symm v :=
  fieldOfBits_ofFn_eq_basisEquivBits_symm (BinaryField.basis hw) v

/-- The bits of the element with given coordinates. -/
theorem equivBits_fieldOfBits (hw : w ≠ 0) (a : List Bool) (j : Fin w) :
    BinaryField.equivBits hw (fieldOfBits (BinaryField.basis hw) a) j = a.getD j false := by
  rw [BinaryField.equivBits_apply, repr_fieldOfBits, RingEquiv.apply_symm_apply]

/-- Evaluating a degree-width coefficient word in the generator gives its power-basis decoding. -/
theorem fieldOfBits_eq_aeval_of_powers {A : Type*} [CommSemiring A] [Algebra (ZMod 2) A]
    {n : ℕ} (α : A) (b : Module.Basis (Fin n) (ZMod 2) A)
    (hb : ∀ i, b i = α ^ i.val) {a : List Bool} (ha : a.length = n) :
    fieldOfBits b a = aeval α (polyOfBits a) := by
  simp only [fieldOfBits, ofBits, aeval_polyOfBits, ha, Finset.sum_range, hb]

/-- Power-basis decoding evaluates the fixed-width view of an arbitrary coefficient word. -/
theorem fieldOfBits_eq_aeval_listRow_of_powers {A : Type*}
    [CommSemiring A] [Algebra (ZMod 2) A] {n : ℕ}
    (α : A) (b : Module.Basis (Fin n) (ZMod 2) A) (hb : ∀ i, b i = α ^ i.val)
    (word : List Bool) :
    fieldOfBits b word = aeval α (polyOfBits (listRow n 0 word)) := by
  rw [← fieldOfBits_eq_aeval_of_powers _ _ hb (length_listRow _ _ _), listRow_zero,
    fieldOfBits_ofFn_eq_basisEquivBits_symm, basisEquivBits_symm_apply]
  rfl

/-- The power basis for the quotient by the binary modulus with lower coefficients `l`
and leading coefficient one. -/
noncomputable def modulusBasis (l : List Bool) :
    Module.Basis (Fin l.length) (ZMod 2) (AdjoinRoot (polyOfBits (l ++ [true]))) :=
  (AdjoinRoot.powerBasis' (monic_polyOfBits_append_true l)).basis.reindex
    (finCongr (natDegree_polyOfBits_append_true l))

/-- Basis vector `i` is the `i`-th power of the quotient generator. -/
theorem modulusBasis_apply (l : List Bool) (i : Fin l.length) :
    modulusBasis l i = AdjoinRoot.root (polyOfBits (l ++ [true])) ^ i.val := by
  rw [modulusBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- Decoding a word takes the modulus-degree prefix and evaluates it in the quotient.
Missing coefficients are zero. -/
theorem fieldOfBits_modulusBasis (l word : List Bool) :
    fieldOfBits (modulusBasis l) word =
      AdjoinRoot.mk (polyOfBits (l ++ [true])) (polyOfBits (word.take l.length)) := by
  rw [fieldOfBits_eq_aeval_listRow_of_powers _ _ (modulusBasis_apply l), AdjoinRoot.aeval_eq]
  simp only [listRow, Nat.zero_mul, List.drop_zero, List.take_append, List.take_replicate,
    polyOfBits_append, polyOfBits_replicate_false, mul_zero, add_zero]

/-- The constant coordinate word represents one in the binary quotient. The empty modulus
tail gives the zero ring, where the empty prefix also represents one. -/
theorem fieldOfBits_modulusBasis_one (l : List Bool) :
    fieldOfBits (modulusBasis l) [true] = 1 := by
  rw [fieldOfBits_modulusBasis]
  exact mk_polyOfBits_take_one l

/-- A word within the modulus width decodes to its full polynomial residue. -/
theorem fieldOfBits_modulusBasis_of_length_le (l word : List Bool)
    (h : word.length ≤ l.length) :
    fieldOfBits (modulusBasis l) word = AdjoinRoot.mk (polyOfBits (l ++ [true]))
      (polyOfBits word) := by
  rw [fieldOfBits_modulusBasis, List.take_of_length_le h]

/-- For a supplied modulus equal to the canonical one, the quotient equivalence preserves the
decoding of every word, including short and overlong words. -/
theorem map_fieldOfBits_of_canonical_modulus {l : List Bool} (hl : l.length ≠ 0)
    (hmod : polyOfBits (l ++ [true]) = leastIrreducible l.length) (word : List Bool) :
    let e := AdjoinRoot.algEquivOfEq (ZMod 2) _ _ hmod
    e (fieldOfBits (modulusBasis l) word) = fieldOfBits (basis hl) word := by
  intro e
  rw [fieldOfBits_eq_aeval_listRow_of_powers _ _ (modulusBasis_apply l),
    fieldOfBits_eq_aeval_listRow_of_powers _ _ (basis_apply hl)]
  have he := DFunLike.congr_fun (aeval_algEquiv e (AdjoinRoot.root (polyOfBits (l ++ [true]))))
    (polyOfBits (listRow l.length 0 word))
  simpa only [e, AdjoinRoot.algEquivOfEq_root, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    using he.symm

/-- The coordinates `[true]` are those of `1`. -/
theorem fieldOfBits_one (hw : w ≠ 0) : fieldOfBits (BinaryField.basis hw) [true] = 1 := by
  obtain ⟨tail, hbits, rfl⟩ := exists_modulusBits_eq hw
  have hmod : polyOfBits (tail ++ [true]) = leastIrreducible tail.length :=
    hbits ▸ polyOfBits_modulusBits hw
  simpa only [fieldOfBits_modulusBasis_one, map_one] using
    (map_fieldOfBits_of_canonical_modulus hw hmod [true]).symm

/-- The executable table multiplies in the supplied modulus's basis when the modulus is
irreducible. -/
theorem isMulTable_modulusBasis (l : List Bool)
    [Fact (Irreducible (polyOfBits (l ++ [true])))] :
    IsMulTable (modulusBasis l) (powerMulTable (l ++ [true])) :=
  isMulTable_powerMulTable rfl _ (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) _
    (modulusBasis_apply l)

/-- Coordinate multiplication produces a word of length equal to the number of rows in the
multiplication table. -/
@[simp] theorem length_fieldMul (tab : List (List (List Bool))) (a b : List Bool) :
    (fieldMul tab a b).length = tab.length := by
  simp [fieldMul]

/-- A power in coordinates, starting at the unit and multiplying `i` times by `x`. -/
def powerWord (tab : List (List (List Bool))) (x : List Bool) (i : ℕ) : List Bool :=
  (fun z => fieldMul tab z x)^[i] [true]

/-- A power in coordinates, using the little-endian binary digits of the exponent.
The accumulator starts at the unit word `[true]`. -/
def powerWordBinary (tab : List (List (List Bool))) (x : List Bool) (i : ℕ) :
    List Bool :=
  (i.bits.foldl (BitString.powStep (fieldMul tab)) (x, [true])).2

/-- Binary coordinate powering evaluates to exponentiation when the table multiplies in the
basis and `[true]` represents one. -/
theorem fieldOfBits_powerWordBinary_of_isMulTable {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {n : ℕ} {B : Module.Basis (Fin n) (ZMod 2) F} {tab : List (List (List Bool))}
    (htable : IsMulTable B tab) (hone : fieldOfBits B [true] = 1) (x : List Bool) (i : ℕ) :
    fieldOfBits B (powerWordBinary tab x i) = fieldOfBits B x ^ i := by
  rw [powerWordBinary, BitString.map_foldl_powStep_snd (fieldOfBits B)
    (fieldOfBits_fieldMul htable), BitString.lsbValue_bits, hone, one_mul]

/-- Coordinate powering evaluates to exponentiation for a multiplication table whose unit is
represented by the word `[true]`. -/
theorem fieldOfBits_powerWord_of_isMulTable {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    {B : Module.Basis (Fin n) (ZMod 2) F} {tab : List (List (List Bool))}
    (htable : IsMulTable B tab) (hone : fieldOfBits B [true] = 1) (x : List Bool) (i : ℕ) :
    fieldOfBits B (powerWord tab x i) = fieldOfBits B x ^ i := by
  induction i with
  | zero => simpa only [powerWord, Function.iterate_zero, id_eq, pow_zero] using hone
  | succ i ih =>
    rw [powerWord, Function.iterate_succ_apply', ← powerWord, fieldOfBits_fieldMul htable,
      ih, pow_succ]

/-- Coordinate powering evaluates to exponentiation in the canonical binary field. -/
theorem fieldOfBits_powerWord {w : ℕ} (hw : w ≠ 0) (x : List Bool) (i : ℕ) :
    fieldOfBits (basis hw) (powerWord (fieldTable w) x i) =
      fieldOfBits (basis hw) x ^ i :=
  fieldOfBits_powerWord_of_isMulTable (isMulTable_fieldTable hw) (fieldOfBits_one hw) x i

/-- Compare a coordinate word with the unit in the supplied width, padding missing bits by
zero and discarding excess bits. -/
def wordIsOne (n : ℕ) (w : List Bool) : Bool :=
  (List.range n).all fun i => w.getD i false == [true].getD i false

private theorem wordIsOne_iff {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    {B : Module.Basis (Fin n) (ZMod 2) F} (hone : fieldOfBits B [true] = 1) (w : List Bool) :
    wordIsOne n w = true ↔ fieldOfBits B w = 1 := by
  simp only [wordIsOne, List.all_eq_true, List.mem_range, beq_iff_eq]
  rw [← hone, ← B.repr.injective.eq_iff, Finsupp.ext_iff, Fin.forall_iff]
  simp only [repr_fieldOfBits, bitEquiv.symm.injective.eq_iff]

/-- Test a proposed positive order `d` by checking the `d`th power against the unit word and
checking that every smaller positive power differs from it. At `d = 0` the test is vacuous. -/
def exactOrder (n : ℕ) (tab : List (List (List Bool))) (d : ℕ) (w : List Bool) : Bool :=
  wordIsOne n (powerWord tab w d) &&
    (List.range d).all fun i => i == 0 || !wordIsOne n (powerWord tab w i)

/-- The positive order test is sound and complete for any valid multiplication table when
`[true]` represents the field unit. -/
theorem exactOrder_iff {F : Type*} [Field F] [Algebra (ZMod 2) F] {n d : ℕ}
    {B : Module.Basis (Fin n) (ZMod 2) F} {tab : List (List (List Bool))}
    (htable : IsMulTable B tab) (hone : fieldOfBits B [true] = 1) (hd : 0 < d) (w : List Bool) :
    exactOrder n tab d w = true ↔ orderOf (fieldOfBits B w) = d := by
  simp only [exactOrder, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true, wordIsOne_iff hone,
    fieldOfBits_powerWord_of_isMulTable htable hone, orderOf_eq_iff hd]
  grind

private theorem exactOrder_root_iff {l : List Bool}
    (hirr : Irreducible (polyOfBits (l ++ [true]))) {d : ℕ} (hd : 0 < d) :
    exactOrder l.length (powerMulTable (l ++ [true])) d
        (modBits (l ++ [true]) [false, true]) = true ↔
      orderOf (AdjoinRoot.root (polyOfBits (l ++ [true]))) = d := by
  let p := polyOfBits (l ++ [true])
  let : Fact (Irreducible p) := ⟨hirr⟩
  rw [exactOrder_iff (isMulTable_modulusBasis l) (fieldOfBits_modulusBasis_one l) hd,
    fieldOfBits_modulusBasis,
    List.take_of_length_le (length_modBits l _).le, mk_polyOfBits_modBits]
  rw [show polyOfBits [false, true] = X from (polyOfBits_bits 2).trans polyOfCode_two,
    AdjoinRoot.mk_X]

/-- Find the first binary polynomial code below `2 * q` of degree `⌊log₂ q⌋` with an
irreducible modulus whose root has order `q - 1`. The intended cardinalities are `q = 2 ^ s`
with `s > 0`. -/
def findPrimitiveCode (q : ℕ) : Option ℕ :=
  (List.range (2 * q)).find? fun m =>
    Nat.log 2 m == Nat.log 2 q && isIrreducibleCode m &&
      exactOrder (Nat.log 2 q) (powerMulTable m.bits) (q - 1) (modBits m.bits [false, true])

private theorem findPrimitiveCode_test {s m : ℕ} (hs : s ≠ 0) :
    (Nat.log 2 m == Nat.log 2 (2 ^ s) && isIrreducibleCode m &&
      exactOrder (Nat.log 2 (2 ^ s)) (powerMulTable m.bits) (2 ^ s - 1)
        (modBits m.bits [false, true])) = true ↔
      Irreducible (polyOfCode m) ∧ (polyOfCode m).natDegree = s ∧
        orderOf (AdjoinRoot.root (polyOfCode m)) + 1 = 2 ^ s := by
  have hs' : 1 < 2 ^ s := one_lt_pow₀ one_lt_two hs
  simp only [Nat.log_pow one_lt_two, Bool.and_eq_true, beq_iff_eq, isIrreducibleCode_iff]
  rcases em (Irreducible (polyOfCode m)) with hirr | hirr
  · have hm : m ≠ 0 := fun h => hirr.ne_zero (h ▸ polyOfCode_zero)
    let l := m.bits.dropLast
    obtain ⟨hl, hp, hdegree⟩ := bits_dropLast_polyOfCode_spec hm
    have hlen : l.length = Nat.log 2 m := hdegree.trans (natDegree_polyOfCode hm)
    simp only [hirr, true_and, and_true, natDegree_polyOfCode hm]
    refine and_congr_right fun h => ?_
    have hd : 0 < 2 ^ s - 1 := by omega
    have htest := exactOrder_root_iff (show Irreducible (polyOfBits (l ++ [true])) by rwa [hp]) hd
    rw [hlen.trans h] at htest
    rw [hl, htest, hp]
    omega
  · simp [hirr]

/-- At cardinality `2 ^ s` for `s > 0`, the search returns a code of an irreducible
degree-`s` polynomial whose quotient root has multiplicative order `2 ^ s - 1`. -/
theorem exists_findPrimitiveCode {s : ℕ} (hs : s ≠ 0) :
    ∃ m < 2 ^ (s + 1), findPrimitiveCode (2 ^ s) = some m ∧
      Irreducible (polyOfCode m) ∧ (polyOfCode m).natDegree = s ∧
        orderOf (AdjoinRoot.root (polyOfCode m)) + 1 = 2 ^ s := by
  obtain ⟨p, _, hp, hdeg, g, hg, horder⟩ := exists_primitive_binary_modulus hs
  rw [← orderOf_units, hg] at horder
  obtain ⟨m, rfl⟩ := polyOfCode_surjective p
  have hm : m ≠ 0 := fun h => hp.ne_zero (h ▸ polyOfCode_zero)
  have hlt : m < 2 ^ (s + 1) := by
    rw [← hdeg, natDegree_polyOfCode hm]
    exact Nat.lt_pow_succ_log_self one_lt_two m
  unfold findPrimitiveCode
  rw [← pow_succ']
  generalize hfind : (List.range (2 ^ (s + 1))).find? _ = result
  cases result with
  | some j =>
    have htest := List.find?_some hfind
    exact ⟨j, List.mem_range.mp (List.mem_of_find?_eq_some hfind), rfl,
      (findPrimitiveCode_test hs).1 htest⟩
  | none =>
    exact ((List.find?_eq_none.1 hfind) m (List.mem_range.mpr hlt)
      ((findPrimitiveCode_test hs).2 ⟨hp, hdeg, horder⟩)).elim

end Cslib.BinaryField
