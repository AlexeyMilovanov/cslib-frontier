/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.Finite.Basic

/-!
# Affine representation of wrapped de Bruijn neighbors

Represent a vertex by a binary payload and a cyclic layer. Pack the layer into the low
coefficients of a polynomial and the payload into the high coefficients. For a primitive
binary polynomial of degree `s`, there are `2^s - 1` nonzero powers of its root. Inserting
zero completes the `2^s` layers. The two transitions involving zero can be represented by
an extra constant term in the affine shifts. The clock constructor rounds the requested layer
count up to a power of two, with at least two layers, and finds the primitive modulus by search.

The resulting injective representation sends both wrapped de Bruijn neighbors into a
family of at most sixteen affine shifts in a larger polynomial quotient. This is the
algebraic step toward the short PCP construction in [BenSassonSudan2008], §5.2.
The source's count of distinct nonzero clock powers is off by one. Inserting zero
uses sixteen shifts in place of eight. The remaining construction is tracked in #8457.
The vertex encoding computes the layer coefficients by polynomial reduction and appends the
payload. The affine shift words represent the four correction coefficients in the same order
as the algebraic shift. The correction bits are read from the layer index, the highest layer
coefficient, and the last payload bit. Shifting the packed word by one position and adding
this correction computes the packed successor directly.
The target modulus search chooses a field with room for one additional coefficient beyond the
packed word when the packed vertex count is a power of two.
The verifier modulus search uses the query count and constraint degree bound to give the
larger field size required for the algebraic consistency check.

Unpacked, a vertex is a word of width `k + 1` with a cyclic layer, and each edge bit gives one
successor in the next layer. This is the wrapped de Bruijn graph of [BenSassonSudan2008],
§5.2, Definition 5.5, following [PolishchukSpielman1994]. Its routing rests on the de Bruijn
property: from any word, the `k + 1` edge bits of a walk determine its endpoint, and every
endpoint is reached by exactly one bit sequence.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnClockCode`: the binary polynomial code for the selected clock.
* `Cslib.PCP.wrappedDeBruijnClockTail`: its coefficient word without the leading one.
* `Cslib.PCP.wrappedDeBruijnClockOrder`: the multiplicative order of its root.
* `Cslib.PCP.wrappedDeBruijnTargetCode`: the binary polynomial code for the ambient field.
* `Cslib.PCP.wrappedDeBruijnVerifierFieldCode`: the modulus code for the verifier's ambient field.
* `Cslib.PCP.wrappedDeBruijnVerifierModulusTail`: the same modulus as a coefficient word with an
  implicit leading one.
* `Cslib.PCP.wrappedDeBruijnVertexWord`: the packed coefficients of a vertex.
* `Cslib.PCP.wrappedDeBruijnLayerIndex?`: recover the layer from the packed prefix.
* `Cslib.PCP.wrappedDeBruijnShiftWord`: the coefficients of an affine shift.
* `Cslib.PCP.wrappedDeBruijnCorrectionBits`: select the shift from a packed vertex and edge bit.
* `Cslib.PCP.wrappedDeBruijnNeighborWord`: compute the packed word of the successor.
* `Cslib.PCP.WrappedDeBruijnVertex`: words of width `k + 1` paired with `m + 1` cyclic layers.
* `Cslib.PCP.wrappedDeBruijnSuccessor`: the successor of a vertex along an edge bit.
* `Cslib.PCP.wrappedDeBruijnWalk`: the endpoint of the walk following a sequence of edge bits.

## Main results

* `Cslib.PCP.wrappedDeBruijnClockCode_spec`: the selected modulus supplies a full clock with at
  least `max layers 2` layers and fewer than twice that many.
* `Cslib.PCP.wrappedDeBruijnClockTail_spec`: the omitted-leading-bit encoding preserves the
  clock and its layer bounds, and the computed order is exact.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnClockCode`: the clock code can be computed in
  polynomial time from a unary layer request, with the result in unary.
* `Cslib.PCP.wrappedDeBruijnTargetCode_spec`: the selected target has more elements than the
  vertex count and at most twice as many.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnTargetCode`: the target code is polynomial-time
  in the unary vertex count.
* `Cslib.PCP.wrappedDeBruijnVerifierFieldCode_spec`: the field size lies in the consistency
  check's interval and strictly exceeds the evaluation-domain size.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnVerifierFieldCode`: the verifier code is
  polynomial-time in its unary parameters.
* `Cslib.PCP.wrappedDeBruijnVerifierModulusTail_spec`: appending the leading one gives the selected
  modulus polynomial. Its field has strictly more elements than the domain.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnVerifierModulusTail`: writing the tail takes
  polynomial time in the unary field parameters.
* `Cslib.PCP.polyOfBits_wrappedDeBruijnVertexWord`: interpreting the packed word gives the
  wrapped vertex polynomial.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnVertexWord`: the packing is polynomial-time
  in the modulus and payload words and the unary layer index.
* `Cslib.PCP.wrappedDeBruijnLayerIndex?_vertexWord`: the lookup inverts the layer packing.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnLayerIndex`: the lookup is polynomial-time
  in the word lengths and unary clock order.
* `Cslib.PCP.mk_polyOfBits_wrappedDeBruijnShiftWord`: the decoded word gives the affine shift.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnShiftWord`: computing the shift is polynomial
  in the word lengths and unary payload-width parameter.
* `Cslib.PCP.wrappedDeBruijnCorrectionBits_eq`: the four extracted bits encode the algebraic
  shift index.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCorrectionBits`: reading the correction bits
  is polynomial-time with unary clock parameters and a raw packed word.
* `Cslib.PCP.wrappedDeBruijnNeighborWord_eq`: the encoded affine step gives the packed word
  of the existing wrapped de Bruijn successor.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnNeighborWord`: the encoded step is polynomial
  in the input word lengths and unary order and layer.
* `Cslib.PCP.wrappedDeBruijnEmbedding_injective`: injectivity of the packed vertices.
* `Cslib.PCP.wrappedDeBruijnEmbedding_step`: the two neighbors use explicitly indexed shifts.
* `Cslib.PCP.wrappedDeBruijnEmbedding_evaluationDomain`: the packed vertices and their disjoint
  translate form the subspace of one wider coefficient block in the target quotient.
* `Cslib.PCP.wrappedDeBruijnEmbedding_evaluationDomain_enumList`: the fixed-width coefficient
  words enumerate the evaluation domain without duplicate residues.
* `Cslib.PCP.val_wrappedDeBruijnWalk_layer`: a walk of length `t` advances the layer by `t`.
* `Cslib.PCP.wrappedDeBruijnWalk_word`: after `k + 1` steps the word is the starting word plus
  the reversed bits.
* `Cslib.PCP.existsUnique_wrappedDeBruijnWalk`: between two vertices `k + 1` layers apart there
  is exactly one walk of length `k + 1`.
-/

public section

namespace Cslib.PCP

/-- Select a primitive binary modulus for a clock with the least power-of-two layer count at
least `max layers 2`. The result encodes the coefficients from the constant term upward. -/
@[expose]
def wrappedDeBruijnClockCode (layers : ℕ) : ℕ :=
  (BinaryField.findPrimitiveCode (2 ^ Nat.clog 2 (max layers 2))).getD 0

/-- The chosen polynomial is irreducible, and its quotient root gives a full clock with enough
layers. The clock size is less than twice the request after raising it to at least two. -/
theorem wrappedDeBruijnClockCode_spec (layers : ℕ) :
    let p := polyOfCode (wrappedDeBruijnClockCode layers)
    Irreducible p ∧ p.natDegree = Nat.clog 2 (max layers 2) ∧
      ∃ g : (AdjoinRoot p)ˣ, (g : AdjoinRoot p) = AdjoinRoot.root p ∧
        orderOf g + 1 = 2 ^ p.natDegree ∧
        max layers 2 ≤ orderOf g + 1 ∧ orderOf g + 1 < 2 * max layers 2 := by
  let s := Nat.clog 2 (max layers 2)
  have hmin : 1 < max layers 2 := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hs : 0 < s := Nat.clog_pos one_lt_two hmin
  obtain ⟨m, _, hfind, hirr, hdegree, horder⟩ := BinaryField.exists_findPrimitiveCode hs.ne'
  have hcode : wrappedDeBruijnClockCode layers = m := by
    rw [wrappedDeBruijnClockCode, show Nat.clog 2 (max layers 2) = s from rfl, hfind,
      Option.getD_some]
  dsimp only
  rw [hcode]
  let : Fact (Irreducible (polyOfCode m)) := ⟨hirr⟩
  have hroot : AdjoinRoot.root (polyOfCode m) ≠ 0 := by
    intro hzero
    rw [hzero, orderOf_zero] at horder
    exact (one_lt_pow₀ one_lt_two hs.ne').ne horder
  let g := Units.mk0 (AdjoinRoot.root (polyOfCode m)) hroot
  have hg : orderOf g + 1 = 2 ^ s := by
    rw [← orderOf_units, Units.val_mk0, horder]
  refine ⟨hirr, hdegree, g, rfl, hdegree ▸ hg, ?_, ?_⟩
  · rw [hg]
    exact Nat.le_pow_clog one_lt_two _
  · have hbelow : 2 ^ (s - 1) < max layers 2 := Nat.pow_pred_clog_lt_self 2 hmin
    rw [hg, show s = s - 1 + 1 by omega, pow_succ]
    omega

/-- The selected clock modulus code is polynomial-time in the unary layer request.
The result is a unary polynomial code. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnClockCode :
    Turing.MultiTapeTM.ComputableInPolyTime wrappedDeBruijnClockCode
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  unfold wrappedDeBruijnClockCode
  fun_prop

/-- Select the clock's little-endian coefficient word with the leading one omitted. -/
@[expose]
def wrappedDeBruijnClockTail (layers : ℕ) : List Bool :=
  (wrappedDeBruijnClockCode layers).bits.dropLast

/-- The multiplicative order of the selected clock root. There is one additional layer for
the zero field element. -/
@[expose]
def wrappedDeBruijnClockOrder (layers : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (max layers 2) - 1

/-- The executable clock word represents the same irreducible modulus polynomial as
`wrappedDeBruijnClockCode layers`, whose root has the selected order. The requested layers fit in
the clock, which uses fewer than twice as many layers as the request raised to at least two. -/
theorem wrappedDeBruijnClockTail_spec (layers : ℕ) :
    let tail := wrappedDeBruijnClockTail layers
    let p := polyOfBits (tail ++ [true])
    tail.length = Nat.clog 2 (max layers 2) ∧ Irreducible p ∧
      ∃ g : (AdjoinRoot p)ˣ, (g : AdjoinRoot p) = AdjoinRoot.root p ∧
        orderOf g + 1 = 2 ^ tail.length ∧ orderOf g = wrappedDeBruijnClockOrder layers ∧
        max layers 2 ≤ orderOf g + 1 ∧ orderOf g + 1 < 2 * max layers 2 ∧
        p = polyOfCode (wrappedDeBruijnClockCode layers) := by
  intro tail p
  obtain ⟨hirr, hdegree, g, hg, hfull, hlo, hhi⟩ := wrappedDeBruijnClockCode_spec layers
  have hcode : wrappedDeBruijnClockCode layers ≠ 0 := by
    intro h
    exact hirr.ne_zero (h.symm ▸ polyOfCode_zero)
  obtain ⟨_, hpoly, hlen⟩ := bits_dropLast_polyOfCode_spec hcode
  have hp : p = polyOfCode (wrappedDeBruijnClockCode layers) := hpoly
  refine ⟨hlen.trans hdegree, ?_⟩
  rw [hp]
  have horder : orderOf g = wrappedDeBruijnClockOrder layers := by
    rw [wrappedDeBruijnClockOrder, ← hdegree, ← hfull]
    omega
  exact ⟨hirr, g, hg, hlen.symm ▸ hfull, horder, hlo, hhi, rfl⟩

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The selected clock coefficient word can be computed in polynomial time in the unary
layer request. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnClockTail :
    ComputableInPolyTime wrappedDeBruijnClockTail encUnary encBits :=
  ComputableInDegree.bitsDropLast.computableInPolyTime.comp
    (BinaryField.computableInPolyTime_bits_unary.comp
      computableInPolyTime_wrappedDeBruijnClockCode)

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The selected clock order has a polynomial-time unary output from the unary layer request. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnClockOrder :
    ComputableInPolyTime wrappedDeBruijnClockOrder encUnary encUnary := by
  unfold wrappedDeBruijnClockOrder
  have hmax : ComputableInPolyTime (fun n : ℕ => max n 2) encUnary encUnary := by polytime
  have hpow := unary_pow_clog_const hmax 2 2
  polytime

/-- Choose the least-code irreducible modulus for the smallest binary field with strictly more
elements than the positive vertex count. A zero count returns the code zero. -/
@[expose]
def wrappedDeBruijnTargetCode (vertices : ℕ) : ℕ :=
  leastIrreducibleCode (4 * vertices) (Nat.log 2 vertices + 1)

/-- For zero vertices, `wrappedDeBruijnTargetCode 0` returns code `0`. -/
@[simp]
theorem wrappedDeBruijnTargetCode_zero : wrappedDeBruijnTargetCode 0 = 0 := rfl

/-- For a nonzero vertex count, `wrappedDeBruijnTargetCode vertices` decodes to the canonical
least irreducible polynomial of degree `Nat.log 2 vertices + 1`. -/
theorem polyOfCode_wrappedDeBruijnTargetCode {vertices : ℕ} (hv : vertices ≠ 0) :
    polyOfCode (wrappedDeBruijnTargetCode vertices) =
      leastIrreducible (Nat.log 2 vertices + 1) := by
  let d := Nat.log 2 vertices + 1
  have hbound : 2 ^ (d + 1) ≤ 4 * vertices := by nat_log
  exact polyOfCode_leastIrreducibleCode (Nat.succ_ne_zero _) hbound

/-- The target field has degree one more than the floor binary logarithm of the vertex count.
In particular, for a full clock and packed width `n`, a vertex count of `2 ^ n` gives a field of
degree `n + 1` with exactly twice as many elements. -/
theorem wrappedDeBruijnTargetCode_spec {vertices : ℕ} (hv : vertices ≠ 0) :
    let q := polyOfCode (wrappedDeBruijnTargetCode vertices)
    Irreducible q ∧ q.natDegree = Nat.log 2 vertices + 1 ∧
      Nat.card (AdjoinRoot q) = 2 ^ q.natDegree ∧
      vertices < Nat.card (AdjoinRoot q) ∧ Nat.card (AdjoinRoot q) ≤ 2 * vertices := by
  let d := Nat.log 2 vertices + 1
  have hd : d ≠ 0 := Nat.succ_ne_zero _
  have hcode : polyOfCode (wrappedDeBruijnTargetCode vertices) = leastIrreducible d :=
    polyOfCode_wrappedDeBruijnTargetCode hv
  have hcard : Nat.card (AdjoinRoot (leastIrreducible d)) = 2 ^ d := by
    change Nat.card (BinaryField d) = _
    rw [Nat.card_eq_fintype_card, BinaryField.card hd]
  dsimp only
  rw [hcode, natDegree_leastIrreducible hd, hcard]
  exact ⟨irreducible_leastIrreducible d, rfl, rfl, by nat_log, by nat_log⟩

/-- Compute the target modulus in polynomial time with a unary vertex count and unary code. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnTargetCode :
    Turing.MultiTapeTM.ComputableInPolyTime wrappedDeBruijnTargetCode
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  unfold wrappedDeBruijnTargetCode
  fun_prop

/-- Choose the modulus code for the algebraic verifier. In [BenSassonSudan2008],
Definition 3.6 and Theorem 3.7(2), pp. 563–564, `queries` bounds the number of affine
evaluation slots, `degree` bounds the individual degree of the constraint polynomial in
each corresponding answer variable, and `points` is the cardinality of the vanishing
domain `H`. Return the code zero for a domain with fewer than two points. -/
@[expose]
def wrappedDeBruijnVerifierFieldCode (queries degree points : ℕ) : ℕ :=
  wrappedDeBruijnTargetCode (100 * (queries * degree + 1) * (points - 1))

/-- The verifier modulus in constant-term-first binary order, omitting the leading one.
For fewer than two domain points, the code is zero and the returned tail is empty. -/
@[expose]
def wrappedDeBruijnVerifierModulusTail (queries degree points : ℕ) : List Bool :=
  (wrappedDeBruijnVerifierFieldCode queries degree points).bits.dropLast

/-- For fewer than two domain points (`points ≤ 1`), `wrappedDeBruijnVerifierFieldCode` returns
code `0`. -/
theorem wrappedDeBruijnVerifierFieldCode_of_le_one {queries degree points : ℕ}
    (hp : points ≤ 1) : wrappedDeBruijnVerifierFieldCode queries degree points = 0 := by
  have h : points - 1 = 0 := Nat.sub_eq_zero_of_le hp
  simp [wrappedDeBruijnVerifierFieldCode, h]

/-- For fewer than two domain points (`points ≤ 1`), `wrappedDeBruijnVerifierModulusTail` returns
the empty list `[]`. -/
theorem wrappedDeBruijnVerifierModulusTail_of_le_one {queries degree points : ℕ}
    (hp : points ≤ 1) : wrappedDeBruijnVerifierModulusTail queries degree points = [] := by
  simp [wrappedDeBruijnVerifierModulusTail, wrappedDeBruijnVerifierFieldCode_of_le_one hp]

/-- Field-size selection for [BenSassonSudan2008], Definition 3.6 and Theorem 3.7(2),
pp. 563–564. Here `queries` bounds affine evaluation slots, `degree` bounds the individual
degree of the constraint polynomial in each affine answer variable, and `points` is `|H|`.
The field strictly exceeds both `|H|` and the consistency threshold, and its size is at most
twice that threshold. The interval requires at least two domain points. -/
theorem wrappedDeBruijnVerifierFieldCode_spec {queries degree points : ℕ} (hpoints : 1 < points) :
    let threshold := 100 * (queries * degree + 1) * (points - 1)
    let q := polyOfCode (wrappedDeBruijnVerifierFieldCode queries degree points)
    Irreducible q ∧ Nat.card (AdjoinRoot q) = 2 ^ q.natDegree ∧
      points < Nat.card (AdjoinRoot q) ∧
      threshold < Nat.card (AdjoinRoot q) ∧ Nat.card (AdjoinRoot q) ≤ 2 * threshold := by
  let threshold := 100 * (queries * degree + 1) * (points - 1)
  have hfactor : 2 ≤ 100 * (queries * degree + 1) := by omega
  have hsize : points ≤ threshold :=
    (show points ≤ 2 * (points - 1) by omega).trans (Nat.mul_le_mul_right _ hfactor)
  have hpos : threshold ≠ 0 := by omega
  obtain ⟨hirr, _, hcard, hlt, hle⟩ := wrappedDeBruijnTargetCode_spec hpos
  exact ⟨hirr, hcard, hsize.trans_lt hlt, hlt, hle⟩

/-- For a domain with at least two points, appending the monic bit reconstructs the selected
verifier modulus. There are strictly more field-element words than domain points. -/
theorem wrappedDeBruijnVerifierModulusTail_spec {queries degree points : ℕ}
    (hpoints : 1 < points) :
    let tail := wrappedDeBruijnVerifierModulusTail queries degree points
    polyOfBits (tail ++ [true]) =
      polyOfCode (wrappedDeBruijnVerifierFieldCode queries degree points) ∧
      points < 2 ^ tail.length := by
  intro tail
  let code := wrappedDeBruijnVerifierFieldCode queries degree points
  obtain ⟨hirr, hcard, hsize, _, _⟩ :=
    wrappedDeBruijnVerifierFieldCode_spec (queries := queries) (degree := degree) hpoints
  have hcode : code ≠ 0 := by
    intro h
    apply hirr.ne_zero
    change polyOfCode code = 0
    rw [h, polyOfCode_zero]
  obtain ⟨_, hpoly, hdegree⟩ := bits_dropLast_polyOfCode_spec hcode
  exact ⟨hpoly, hsize.trans_eq (hcard.trans (congrArg (2 ^ ·) hdegree.symm))⟩

/-- Restoring the monic bit gives the least-code irreducible modulus word at the
selected width. -/
theorem wrappedDeBruijnVerifierModulusTail_canonical {queries degree points : ℕ}
    (hpoints : 1 < points) :
    let tail := wrappedDeBruijnVerifierModulusTail queries degree points
    tail ++ [true] = (leastIrreducibleCode (2 ^ (tail.length + 1)) tail.length).bits := by
  intro tail
  let threshold := 100 * (queries * degree + 1) * (points - 1)
  let code := wrappedDeBruijnTargetCode threshold
  let d := Nat.log 2 threshold + 1
  have hthreshold : threshold ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (Nat.succ_ne_zero _)) (by omega)
  have hd : d ≠ 0 := Nat.succ_ne_zero _
  have hpoly : polyOfCode code = leastIrreducible d :=
    polyOfCode_wrappedDeBruijnTargetCode hthreshold
  have hcode : code ≠ 0 := by
    intro h
    exact (irreducible_leastIrreducible d).ne_zero
      (hpoly.symm.trans (h.symm ▸ polyOfCode_zero))
  obtain ⟨hbits, _, hwidth⟩ := bits_dropLast_polyOfCode_spec hcode
  have hlen : tail.length = d := by
    change code.bits.dropLast.length = d
    rw [hwidth, hpoly, natDegree_leastIrreducible hd]
  have hcanon : code = leastIrreducibleCode (2 ^ (d + 1)) d :=
    polyOfCode_injective (hpoly.trans (polyOfCode_leastIrreducibleCode hd le_rfl).symm)
  calc
    tail ++ [true] = code.bits := hbits.symm
    _ = (leastIrreducibleCode (2 ^ (d + 1)) d).bits := congrArg Nat.bits hcanon
    _ = (leastIrreducibleCode (2 ^ (tail.length + 1)) tail.length).bits := by rw [hlen]

/-- The packed modulus width is the degree of the smallest binary field whose cardinality
strictly exceeds the consistency threshold. -/
theorem length_wrappedDeBruijnVerifierModulusTail {queries degree points : ℕ}
    (hpoints : 1 < points) :
    (wrappedDeBruijnVerifierModulusTail queries degree points).length =
      Nat.log 2 (100 * (queries * degree + 1) * (points - 1)) + 1 := by
  have hpos : 0 < points - 1 := Nat.sub_pos_of_lt hpoints
  rw [← natDegree_polyOfBits_append_true, (wrappedDeBruijnVerifierModulusTail_spec hpoints).1]
  exact (wrappedDeBruijnTargetCode_spec (by positivity)).2.1

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The verifier modulus code is polynomial-time in all three unary parameters. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnVerifierFieldCode {I : Type} {enc : I ↪ List Bool}
    {queries degree points : I → ℕ}
    (hqueries : ComputableInPolyTime queries enc encUnary)
    (hdegree : ComputableInPolyTime degree enc encUnary)
    (hpoints : ComputableInPolyTime points enc encUnary) :
    ComputableInPolyTime
      (fun x => wrappedDeBruijnVerifierFieldCode (queries x) (degree x) (points x))
      enc encUnary := by
  unfold wrappedDeBruijnVerifierFieldCode
  exact computableInPolyTime_wrappedDeBruijnTargetCode.comp (by fun_prop)

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The verifier modulus tail is polynomial-time in the three unary field parameters. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnVerifierModulusTail {I : Type} {enc : I ↪ List Bool}
    {queries degree points : I → ℕ}
    (hqueries : ComputableInPolyTime queries enc encUnary)
    (hdegree : ComputableInPolyTime degree enc encUnary)
    (hpoints : ComputableInPolyTime points enc encUnary) :
    ComputableInPolyTime (fun x => wrappedDeBruijnVerifierModulusTail (queries x) (degree x)
      (points x)) enc encBits :=
  ComputableInDegree.bitsDropLast.computableInPolyTime.comp
    (BinaryField.computableInPolyTime_bits_unary.comp
      (computableInPolyTime_wrappedDeBruijnVerifierFieldCode hqueries hdegree hpoints))

/-- Algebraic clock element at layer `i`: `0` at layer zero, and `g ^ (i - 1)` otherwise. -/
@[expose]
def layerCode {K : Type*} [Field K] (g : Kˣ) (i : Fin (orderOf g + 1)) : K :=
  if i.val = 0 then 0 else (g : K) ^ (i.val - 1)

private theorem layerCode_injective {K : Type*} [Field K] (g : Kˣ) :
    Function.Injective (layerCode g) := by
  intro i j hij
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (hi.trans hj.symm)
  · exact (pow_ne_zero (j.val - 1) g.ne_zero (by simpa [layerCode, hi, hj] using hij.symm)).elim
  · simp [layerCode, hi, hj] at hij
  · simp only [layerCode, hi, hj, ite_false] at hij
    have hp : g ^ (i.val - 1) = g ^ (j.val - 1) := Units.ext (by simpa using hij)
    have he := pow_injOn_Iio_orderOf (x := g)
      (show i.val - 1 ∈ Set.Iio (orderOf g) from by
        have := i.isLt
        change i.val - 1 < orderOf g
        omega)
      (show j.val - 1 ∈ Set.Iio (orderOf g) from by
        have := j.isLt
        change j.val - 1 < orderOf g
        omega) hp
    exact Fin.ext (by omega)

private theorem layerCode_succ {K : Type*} [Field K] [CharP K 2] [Finite K] (g : Kˣ)
    (i : Fin (orderOf g + 1)) :
    layerCode g (i + 1) = (g : K) * layerCode g i +
      (if i.val = 0 ∨ i.val = orderOf g then 1 else 0) := by
  have hpos := orderOf_pos g
  have hi := i.isLt
  have hval : (i + 1).val = (i.val + 1) % (orderOf g + 1) := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < orderOf g + 1)]
  by_cases hlast : i.val = orderOf g
  · have hcycle : (g : K) ^ orderOf g = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun x : Kˣ => (x : K)) (pow_orderOf_eq_one g)
    have hstep : (g : K) * (g : K) ^ (orderOf g - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ orderOf g), hcycle]
    simp [layerCode, hval, hlast, hpos.ne', hstep, CharTwo.add_self_eq_zero]
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < orderOf g + 1)] at hval
    by_cases hzero : i.val = 0
    · simp [layerCode, hval, hzero]
    · simp only [layerCode, hval, Nat.add_one_ne_zero, hzero, hlast, or_self, ite_false,
        Nat.add_sub_cancel, add_zero]
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hzero)]

open Polynomial

private theorem layerPolynomial_degree {p : (ZMod 2)[X]} (hp : p.Monic)
    (hp0 : p.natDegree ≠ 0) (x : AdjoinRoot p) :
    (AdjoinRoot.modByMonicHom hp x).natDegree < p.natDegree := by
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.modByMonicHom_mk]
  exact natDegree_modByMonic_lt r hp (fun h => hp0 (h.symm ▸ natDegree_one))

/-- Canonical representative polynomial of degree below `p.natDegree` for layer `i`. -/
@[expose]
noncomputable def layerPolynomial {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (i : Fin (orderOf g + 1)) : (ZMod 2)[X] :=
  AdjoinRoot.modByMonicHom (Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero)
    (layerCode g i)

private theorem layerPolynomial_injective {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) : Function.Injective (layerPolynomial g) :=
  (AdjoinRoot.mk_leftInverse
    (Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero)).injective.comp
    (layerCode_injective g)

/-- Constant toggle bit (`1` on transitions touching layer zero, `0` otherwise). -/
@[expose]
def layerToggle (order index : ℕ) : ZMod 2 :=
  if index = 0 ∨ index = order then 1 else 0

/-- Pre-reduction dividend `X * layerPolynomial g i + C (layerToggle (orderOf g) i.val)`. -/
@[expose]
noncomputable def layerDividend {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (i : Fin (orderOf g + 1)) : (ZMod 2)[X] :=
  X * layerPolynomial g i + C (layerToggle (orderOf g) i.val)

private theorem layerPolynomial_step {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (hg : (g : AdjoinRoot p) = AdjoinRoot.root p)
    (i : Fin (orderOf g + 1)) :
    layerPolynomial g (i + 1) =
      layerDividend g i - p * C ((layerDividend g i /ₘ p).coeff 0) := by
  have hp := Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero
  have hp0 := (Fact.out : Irreducible p).natDegree_pos.ne'
  have : Module.Finite (ZMod 2) (AdjoinRoot p) := hp.finite_adjoinRoot
  have : Finite (AdjoinRoot p) := Module.finite_of_finite (ZMod 2)
  have : CharP (AdjoinRoot p) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot p)).injective 2
  let r := layerPolynomial g i
  have hr : r.natDegree < p.natDegree := layerPolynomial_degree hp hp0 _
  let a := layerDividend g i
  have ha : AdjoinRoot.mk p a = layerCode g (i + 1) := by
    have hm : AdjoinRoot.mk p r = layerCode g i :=
      AdjoinRoot.mk_leftInverse hp (layerCode g i)
    rw [show a = X * r + C (layerToggle (orderOf g) i.val) from rfl,
      map_add, map_mul, AdjoinRoot.mk_X, hm, layerCode_succ, hg]
    simp only [layerToggle]
    split <;> simp
  have had : a.natDegree ≤ p.natDegree := by
    rw [show a = X * r + C (layerToggle (orderOf g) i.val) from rfl]
    nat_degree
  have hq : (a /ₘ p).natDegree ≤ 0 := by
    rw [natDegree_divByMonic a hp]
    omega
  have hqc : C ((a /ₘ p).coeff 0) = a /ₘ p := (eq_C_of_natDegree_le_zero hq).symm
  change AdjoinRoot.modByMonicHom hp (layerCode g (i + 1)) = a - _
  rw [← ha, AdjoinRoot.modByMonicHom_mk, hqc]
  exact (eq_sub_iff_add_eq.mpr (modByMonic_add_div a p))

/-- Shifted binary polynomial encoding payload word `w` starting at degree `s`. -/
@[expose]
noncomputable def payloadCode {k : ℕ} (s : ℕ) (w : Fin k → ZMod 2) : (ZMod 2)[X] :=
  ∑ j : Fin k, C (w j) * X ^ (s + j.val)

/-- Rotate a nonempty binary word cyclically and add the chosen bit at the first position. -/
@[expose]
def wrappedDeBruijnWordStep {k : ℕ} (b : ZMod 2) (w : Fin (k + 1) → ZMod 2) :
    Fin (k + 1) → ZMod 2 :=
  Fin.cases (w (Fin.last k) + b) (fun j => w j.castSucc)

/-- A vertex of the wrapped de Bruijn graph: a binary word of width `k + 1` and one of `m + 1`
cyclic layers. -/
@[ext]
structure WrappedDeBruijnVertex (k m : ℕ) : Type where
  /-- The binary word of width `k + 1`. -/
  word : Fin (k + 1) → ZMod 2
  /-- The cyclic layer index in `Fin (m + 1)`. -/
  layer : Fin (m + 1)

@[expose] section

instance {k m : ℕ} : DecidableEq (WrappedDeBruijnVertex k m) := fun u v =>
  decidable_of_iff (u.word = v.word ∧ u.layer = v.layer)
    ⟨fun ⟨hw, hl⟩ => WrappedDeBruijnVertex.ext hw hl, fun h => h ▸ ⟨rfl, rfl⟩⟩

instance {k m : ℕ} : Fintype (WrappedDeBruijnVertex k m) :=
  Fintype.ofEquiv ((Fin (k + 1) → ZMod 2) × Fin (m + 1))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun v => (v.word, v.layer)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end

/-- There are `2 ^ (k + 1) * (m + 1)` vertices in the wrapped de Bruijn graph of width `k + 1`
and `m + 1` layers. -/
@[simp]
theorem WrappedDeBruijnVertex.card (k m : ℕ) :
    Fintype.card (WrappedDeBruijnVertex k m) = 2 ^ (k + 1) * (m + 1) := by
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] using
    (Fintype.ofEquiv_card _ : Fintype.card (WrappedDeBruijnVertex k m) = _)

/-- The successor of a wrapped de Bruijn vertex along edge bit `b`: step the word and advance
the layer cyclically. -/
@[expose]
def wrappedDeBruijnSuccessor {k m : ℕ} (b : ZMod 2) (v : WrappedDeBruijnVertex k m) :
    WrappedDeBruijnVertex k m :=
  ⟨wrappedDeBruijnWordStep b v.word, v.layer + 1⟩

/-- The endpoint of the walk from `v` that follows the edge bits in order, first bit first. -/
@[expose]
def wrappedDeBruijnWalk {k m : ℕ} (v : WrappedDeBruijnVertex k m) :
    {t : ℕ} → (Fin t → ZMod 2) → WrappedDeBruijnVertex k m
  | 0, _ => v
  | t + 1, bits =>
    wrappedDeBruijnSuccessor (bits (Fin.last t)) (wrappedDeBruijnWalk v (Fin.init bits))

/-- A walk of length `t` advances the layer by `t`, cyclically. -/
theorem val_wrappedDeBruijnWalk_layer {k m t : ℕ} (v : WrappedDeBruijnVertex k m)
    (bits : Fin t → ZMod 2) :
    ((wrappedDeBruijnWalk v bits).layer : ℕ) = (v.layer + t) % (m + 1) := by
  induction t with
  | zero => simp [wrappedDeBruijnWalk, Nat.mod_eq_of_lt v.layer.isLt]
  | succ t ih =>
    simp only [wrappedDeBruijnWalk, wrappedDeBruijnSuccessor, Fin.val_add, ih, Fin.val_one']
    rw [Nat.add_mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- The word after `t ≤ k + 1` steps: bits that entered at the front are read in reverse, and
the remaining positions hold the rotated starting word. -/
private theorem wrappedDeBruijnWalk_word_apply {k m t : ℕ} (ht : t ≤ k + 1)
    (v : WrappedDeBruijnVertex k m) (bits : Fin t → ZMod 2) (j : Fin (k + 1)) :
    (wrappedDeBruijnWalk v bits).word j =
      if h : j.val < t then v.word ⟨j + (k + 1) - t, by omega⟩ + bits ⟨t - 1 - j, by omega⟩
      else v.word ⟨j - t, by omega⟩ := by
  induction t generalizing j with
  | zero => simp [wrappedDeBruijnWalk]
  | succ t ih =>
    have ih' := ih (by omega) (Fin.init bits)
    simp only [wrappedDeBruijnWalk, wrappedDeBruijnSuccessor, wrappedDeBruijnWordStep]
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.cases_zero, ih' (Fin.last k), dite_eq_right_of_eq_false (eq_false (by simp; omega)),
        dite_eq_left_of_eq_true (eq_true (by simp))]
      congr 1
      simp
    · rw [Fin.cases_succ, ih' i.castSucc]
      by_cases hi : i.val < t
      · rw [dite_eq_left_of_eq_true (eq_true (by simpa using hi)),
          dite_eq_left_of_eq_true (eq_true (by simp; omega))]
        simp only [Fin.init]
        congr 1
        · exact congrArg v.word (Fin.ext (by simp; omega))
        · exact congrArg bits (Fin.ext (by simp; omega))
      · rw [dite_eq_right_of_eq_false (eq_false (by simpa using hi)),
          dite_eq_right_of_eq_false (eq_false (by simp; omega))]
        simp

/-- After `k + 1` steps the word is the starting word plus the reversed edge bits. -/
theorem wrappedDeBruijnWalk_word {k m : ℕ} (v : WrappedDeBruijnVertex k m)
    (bits : Fin (k + 1) → ZMod 2) :
    (wrappedDeBruijnWalk v bits).word = v.word + fun j => bits j.rev := by
  funext j
  rw [wrappedDeBruijnWalk_word_apply le_rfl, dite_eq_left_of_eq_true (eq_true j.isLt), Pi.add_apply]
  congr 1 <;> congr 1 <;> simp [Fin.ext_iff, Fin.val_rev]

/-- The de Bruijn routing property: between two vertices `k + 1` layers apart there is exactly
one walk of length `k + 1`. -/
theorem existsUnique_wrappedDeBruijnWalk {k m : ℕ} (v u : WrappedDeBruijnVertex k m)
    (hu : (u.layer : ℕ) = (v.layer + (k + 1)) % (m + 1)) :
    ∃! bits : Fin (k + 1) → ZMod 2, wrappedDeBruijnWalk v bits = u := by
  refine ⟨fun i => u.word i.rev - v.word i.rev, ?_, fun bits hbits => ?_⟩
  · refine WrappedDeBruijnVertex.ext ?_ ?_
    · funext j
      simp [wrappedDeBruijnWalk_word]
    · rw [Fin.ext_iff, val_wrappedDeBruijnWalk_layer, hu]
  · funext i
    have h := congrFun (congrArg WrappedDeBruijnVertex.word hbits) i.rev
    rw [wrappedDeBruijnWalk_word, Pi.add_apply, Fin.rev_rev] at h
    rw [← h]
    ring

private theorem payloadCode_step {k s : ℕ} (b : ZMod 2) (w : Fin (k + 1) → ZMod 2) :
    payloadCode s (wrappedDeBruijnWordStep b w) =
      X * payloadCode s w + C (w (Fin.last k) + b) * X ^ s -
        C (w (Fin.last k)) * X ^ (s + k + 1) := by
  have hsum : ∀ j : Fin k,
      C (w j.castSucc) * X ^ (s + j.succ.val) =
        X * (C (w j.castSucc) * X ^ (s + j.castSucc.val)) := by
    intro j
    simp only [Fin.val_succ, Fin.val_castSucc, ← Nat.add_assoc, pow_succ]
    ring
  unfold payloadCode
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun j => C (w j) * X ^ (s + j.val))]
  simp only [wrappedDeBruijnWordStep, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Nat.add_zero,
    hsum, ← Finset.mul_sum, Fin.val_last, mul_add, pow_succ]
  ring

private theorem coeff_payloadCode {k s : ℕ} (w : Fin k → ZMod 2) (j : Fin k) :
    (payloadCode s w).coeff (s + j.val) = w j := by
  simp [payloadCode, Fin.val_inj]

private theorem coeff_payloadCode_zero {k s n : ℕ} (w : Fin k → ZMod 2)
    (h : n < s ∨ s + k ≤ n) : (payloadCode s w).coeff n = 0 := by
  simp only [payloadCode, finsetSum_coeff, coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro j _
  have := j.isLt
  exact ite_eq_right (by omega)

private theorem packedPolynomial_injective {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (hp : p.Monic) (hp0 : p.natDegree ≠ 0) (g : (AdjoinRoot p)ˣ) (k : ℕ) :
    Function.Injective (fun v : WrappedDeBruijnVertex k (orderOf g) =>
      payloadCode p.natDegree v.word + AdjoinRoot.modByMonicHom hp (layerCode g v.layer)) := by
  intro v v' h
  apply WrappedDeBruijnVertex.ext
  · funext j
    have he := congrArg (fun r : (ZMod 2)[X] => r.coeff (p.natDegree + j.val)) h
    have hzero (i : Fin (orderOf g + 1)) :
        (AdjoinRoot.modByMonicHom hp (layerCode g i)).coeff (p.natDegree + j.val) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((layerPolynomial_degree hp hp0 _).trans_le
        (Nat.le_add_right _ _))
    simpa only [coeff_add, hzero, add_zero, coeff_payloadCode] using he
  · apply layerPolynomial_injective g
    change AdjoinRoot.modByMonicHom hp (layerCode g v.layer) =
      AdjoinRoot.modByMonicHom hp (layerCode g v'.layer)
    ext n
    by_cases hn : n < p.natDegree
    · have he := congrArg (fun r : (ZMod 2)[X] => r.coeff n) h
      simpa only [coeff_add, coeff_payloadCode_zero _ (.inl hn), zero_add] using he
    · exact (coeff_eq_zero_of_natDegree_lt ((layerPolynomial_degree hp hp0 _).trans_le
        (Nat.le_of_not_gt hn))).trans
        (coeff_eq_zero_of_natDegree_lt ((layerPolynomial_degree hp hp0 _).trans_le
          (Nat.le_of_not_gt hn))).symm

/-- The packed polynomial for a wrapped vertex, with layer coefficients below the word. -/
@[expose]
noncomputable def wrappedDeBruijnPolynomial {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (v : WrappedDeBruijnVertex k (orderOf g)) :
    (ZMod 2)[X] :=
  payloadCode p.natDegree v.word + layerPolynomial g v.layer

/-- Each high coefficient `p.natDegree + j` of `wrappedDeBruijnPolynomial g ⟨w, i⟩` is `w j`. -/
@[simp]
theorem coeff_wrappedDeBruijnPolynomial_payload {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1))
    (j : Fin (k + 1)) :
    (wrappedDeBruijnPolynomial g ⟨w, i⟩).coeff (p.natDegree + j.val) = w j := by
  have hp := Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero
  have hp0 := (Fact.out : Irreducible p).natDegree_pos.ne'
  have hzero : (layerPolynomial g i).coeff (p.natDegree + j.val) = 0 :=
    coeff_eq_zero_of_natDegree_lt
      ((layerPolynomial_degree hp hp0 _).trans_le (Nat.le_add_right _ _))
  rw [wrappedDeBruijnPolynomial, coeff_add, coeff_payloadCode, hzero, add_zero]

/-- Each low coefficient `n < p.natDegree` of `wrappedDeBruijnPolynomial g ⟨w, i⟩` equals the
layer representative's `n`-th coefficient. -/
theorem coeff_wrappedDeBruijnPolynomial_layer {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1))
    {n : ℕ} (hn : n < p.natDegree) :
    (wrappedDeBruijnPolynomial g ⟨w, i⟩).coeff n = (layerPolynomial g i).coeff n := by
  rw [wrappedDeBruijnPolynomial, coeff_add, coeff_payloadCode_zero _ (.inl hn), zero_add]

/-- Every coefficient of `wrappedDeBruijnPolynomial g ⟨w, i⟩` at index `p.natDegree + (k + 1) ≤ n`
vanishes. -/
theorem coeff_wrappedDeBruijnPolynomial_of_ge {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1))
    {n : ℕ} (hn : p.natDegree + (k + 1) ≤ n) :
    (wrappedDeBruijnPolynomial g ⟨w, i⟩).coeff n = 0 := by
  have hp := Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero
  have hp0 := (Fact.out : Irreducible p).natDegree_pos.ne'
  have hlayer : (layerPolynomial g i).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt ((layerPolynomial_degree hp hp0 _).trans_le (by omega))
  rw [wrappedDeBruijnPolynomial, coeff_add, coeff_payloadCode_zero _ (.inr hn), hlayer, zero_add]

/-- Pack the layer remainder below the payload. The leading one of the monic modulus is implicit.
Layer zero uses the zero polynomial. Positive layer `i` uses the remainder of `X ^ (i - 1)`. -/
@[expose]
def wrappedDeBruijnVertexWord (modulusTail : List Bool) (i : ℕ) (payload : List Bool) : List Bool :=
  modBits (modulusTail ++ [true]) (List.replicate (i - 1) false ++ [decide (0 < i)]) ++ payload

/-- The word reserves exactly the modulus degree for the layer and keeps the whole payload. -/
@[simp]
theorem length_wrappedDeBruijnVertexWord (modulusTail : List Bool) (i : ℕ) (payload : List Bool) :
    (wrappedDeBruijnVertexWord modulusTail i payload).length =
      modulusTail.length + payload.length := by
  simp [wrappedDeBruijnVertexWord, length_modBits]

/-- Dropping the layer prefix recovers the payload. -/
@[simp]
theorem drop_wrappedDeBruijnVertexWord (modulusTail : List Bool) (i : ℕ) (payload : List Bool) :
    (wrappedDeBruijnVertexWord modulusTail i payload).drop modulusTail.length = payload := by
  rw [wrappedDeBruijnVertexWord, ← length_modBits modulusTail
    (List.replicate (i - 1) false ++ [decide (0 < i)]), List.drop_left]

private theorem payloadCode_eq_shift_polyOfBits {k : ℕ} (s : ℕ) (w : Fin k → ZMod 2) :
    payloadCode s w = X ^ s * polyOfBits (List.ofFn fun j => BitString.bitEquiv (w j)) := by
  have heval := aeval_polyOfBits (X : (ZMod 2)[X]) (List.ofFn fun j => BitString.bitEquiv (w j))
  rw [aeval_X_left_apply, List.length_ofFn, Finset.sum_range] at heval
  rw [payloadCode, heval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn,
    RingEquiv.symm_apply_apply, Algebra.smul_def, Polynomial.algebraMap_apply, pow_add]
  simp only [Algebra.algebraMap_self_apply, Fin.eta]
  ring

private theorem polyOfBits_layerWord {l : List Bool}
    [Fact (Irreducible (polyOfBits (l ++ [true])))] (g : (AdjoinRoot (polyOfBits (l ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (l ++ [true]))) = AdjoinRoot.root (polyOfBits (l ++ [true])))
    (i : Fin (orderOf g + 1)) :
    polyOfBits (modBits (l ++ [true])
      (List.replicate (i.val - 1) false ++ [decide (0 < i.val)])) = layerPolynomial g i := by
  rw [polyOfBits_modBits, ← AdjoinRoot.modByMonicHom_mk (monic_polyOfBits_append_true l),
    layerPolynomial]
  congr 1
  by_cases hi : i.val = 0
  · simp [hi, layerCode, BitString.bitEquiv_symm_false]
  · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi
    rw [decide_eq_true hpos, polyOfBits_replicate_append_true, map_pow, AdjoinRoot.mk_X, ← hg]
    simp [layerCode, hi]

/-- The executable coefficient word decodes to the packed wrapped vertex polynomial. -/
theorem polyOfBits_wrappedDeBruijnVertexWord {l : List Bool}
    [Fact (Irreducible (polyOfBits (l ++ [true])))] (g : (AdjoinRoot (polyOfBits (l ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (l ++ [true]))) = AdjoinRoot.root (polyOfBits (l ++ [true])))
    {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) :
    polyOfBits (wrappedDeBruijnVertexWord l i.val (List.ofFn fun j => BitString.bitEquiv (w j))) =
      wrappedDeBruijnPolynomial g ⟨w, i⟩ := by
  rw [wrappedDeBruijnVertexWord, polyOfBits_append, length_modBits, polyOfBits_layerWord g hg i,
    wrappedDeBruijnPolynomial, payloadCode_eq_shift_polyOfBits, natDegree_polyOfBits_append_true,
    add_comm]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Packing is polynomial-time in the word lengths and unary layer index, under the caller's
encoding. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnVertexWord {I : Type} {enc : I ↪ List Bool}
    {modulusTail payload : I → List Bool} {layer : I → ℕ}
    (hmod : ComputableInPolyTime modulusTail enc encBits)
    (hlayer : ComputableInPolyTime layer enc encUnary)
    (hpayload : ComputableInPolyTime payload enc encBits) :
    ComputableInPolyTime (fun x => wrappedDeBruijnVertexWord (modulusTail x) (layer x) (payload x))
      enc encBits := by
  polytime [wrappedDeBruijnVertexWord]

/-- Search layers zero through `order` for the first layer whose word matches the packed prefix.
Return `none` if no layer matches. The leading one of the monic modulus is implicit. -/
@[expose]
def wrappedDeBruijnLayerIndex? (modulusTail : List Bool) (order : ℕ)
    (packed : List Bool) : Option ℕ :=
  (List.range (order + 1)).find? fun j =>
    wrappedDeBruijnVertexWord modulusTail j [] == packed.take modulusTail.length

/-- The search recovers the packed layer when the bound is the multiplicative order of the root.
The payload may be any bit string. -/
theorem wrappedDeBruijnLayerIndex?_vertexWord {l : List Bool}
    [Fact (Irreducible (polyOfBits (l ++ [true])))] (g : (AdjoinRoot (polyOfBits (l ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (l ++ [true]))) = AdjoinRoot.root (polyOfBits (l ++ [true])))
    (i : Fin (orderOf g + 1)) (payload : List Bool) :
    wrappedDeBruijnLayerIndex? l (orderOf g) (wrappedDeBruijnVertexWord l i.val payload) =
      some i.val := by
  have htake : (wrappedDeBruijnVertexWord l i.val payload).take l.length =
      wrappedDeBruijnVertexWord l i.val [] := by
    rw [wrappedDeBruijnVertexWord, wrappedDeBruijnVertexWord, List.append_nil,
      ← length_modBits l (List.replicate (i.val - 1) false ++ [decide (0 < i.val)]), List.take_left]
  unfold wrappedDeBruijnLayerIndex?
  rw [htake]
  generalize hfind : (List.range (orderOf g + 1)).find? _ = result
  cases result with
  | none =>
    exact ((List.find?_eq_none.mp hfind) i.val (List.mem_range.mpr i.isLt) (by simp)).elim
  | some j =>
    have hj := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have htest := List.find?_some hfind
    have hwords := beq_iff_eq.mp htest
    have hpoly := congrArg polyOfBits hwords
    simp only [wrappedDeBruijnVertexWord, List.append_nil] at hpoly
    rw [polyOfBits_layerWord g hg (⟨j, hj⟩ : Fin (orderOf g + 1)),
      polyOfBits_layerWord g hg i] at hpoly
    exact congrArg (fun a : Fin (orderOf g + 1) => some a.val)
      (layerPolynomial_injective g hpoly)

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Layer lookup is polynomial-time in the raw word lengths and unary order bound.
A found index is encoded in unary using the silent option encoding. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnLayerIndex {I : Type} {enc : I ↪ List Bool}
    {modulusTail packed : I → List Bool} {order : I → ℕ}
    (hmod : ComputableInPolyTime modulusTail enc encBits)
    (horder : ComputableInPolyTime order enc encUnary)
    (hpacked : ComputableInPolyTime packed enc encBits) :
    ComputableInPolyTime (fun x => wrappedDeBruijnLayerIndex? (modulusTail x) (order x) (packed x))
      enc (encSilentOption encUnary) := by
  polytime [wrappedDeBruijnLayerIndex?]

/-- The highest possible occupied slot is the last word coefficient. -/
theorem wrappedDeBruijnPolynomial_natDegree_le {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (v : WrappedDeBruijnVertex k (orderOf g)) :
    (wrappedDeBruijnPolynomial g v).natDegree ≤ p.natDegree + k := by
  have hw : (payloadCode p.natDegree v.word).natDegree ≤ p.natDegree + k :=
    natDegree_le_iff_coeff_eq_zero.mpr fun n hn =>
      coeff_payloadCode_zero _ (.inr (by omega))
  have hp := Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero
  have hp0 := (Fact.out : Irreducible p).natDegree_pos.ne'
  exact (natDegree_add_le _ _).trans <| max_le hw
    ((layerPolynomial_degree hp hp0 _).le.trans (Nat.le_add_right _ _))

/-- Interpret the packed coefficients in the quotient used for the affine graph. -/
@[expose]
noncomputable def wrappedDeBruijnEmbedding {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (q : (ZMod 2)[X]) (g : (AdjoinRoot p)ˣ) {k : ℕ}
    (v : WrappedDeBruijnVertex k (orderOf g)) : AdjoinRoot q :=
  AdjoinRoot.mk q (wrappedDeBruijnPolynomial g v)

/-- The two layer and two payload corrections to multiplication by the class of `X`. -/
@[expose]
noncomputable def wrappedDeBruijnShift (p q : (ZMod 2)[X]) (k : ℕ)
    (c : Fin 4 → ZMod 2) : AdjoinRoot q :=
  AdjoinRoot.mk q
    (C (c 0) - p * C (c 1) + C (c 2) * X ^ p.natDegree -
      C (c 3) * X ^ (p.natDegree + k + 1))

/-- The coefficients of the affine shift for a monic modulus whose leading one is implicit.
The payload has width `k + 1`. The word uses the first four correction bits, with missing
bits read as zero, and keeps coefficients through degree `modulusTail.length + k + 1`. -/
@[expose]
def wrappedDeBruijnShiftWord (modulusTail : List Bool) (k : ℕ)
    (correction : List Bool) : List Bool :=
  let useModulus := correction.getD 1 false
  let low := if useModulus then modulusTail else List.replicate modulusTail.length false
  let high := (useModulus ^^ correction.getD 2 false) ::
    (List.replicate k false ++ [correction.getD 3 false])
  (correction.getD 0 false :: List.replicate (modulusTail.length + k + 1) false).zipWith xor
    (low ++ high)

/-- The word includes the full coefficient range of the affine shift, even for a zero shift. -/
@[simp]
theorem length_wrappedDeBruijnShiftWord (modulusTail : List Bool) (k : ℕ)
    (correction : List Bool) :
    (wrappedDeBruijnShiftWord modulusTail k correction).length = modulusTail.length + k + 2 := by
  have hlow : (if correction.getD 1 false then modulusTail else
      List.replicate modulusTail.length false).length = modulusTail.length := by
    split <;> simp
  simp only [wrappedDeBruijnShiftWord, List.length_zipWith, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, hlow]
  omega

private theorem polyOfBits_wrappedDeBruijnShiftWord_four (l : List Bool) (k : ℕ)
    (a b c d : Bool) :
    polyOfBits (wrappedDeBruijnShiftWord l k [a, b, c, d]) =
      C (BitString.bitEquiv.symm a) - polyOfBits (l ++ [true]) * C (BitString.bitEquiv.symm b) +
        C (BitString.bitEquiv.symm c) * X ^ l.length -
        C (BitString.bitEquiv.symm d) * X ^ (l.length + k + 1) := by
  unfold wrappedDeBruijnShiftWord
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [polyOfBits_zipWith_xor (by split <;> simp <;> omega)]
  cases b <;> simp [polyOfBits_append, CharTwo.sub_eq_add, ← Bool.add_eq_xor, pow_add] <;> ring

/-- The shift word represents the same affine correction as the algebraic shift in the
target quotient. -/
theorem mk_polyOfBits_wrappedDeBruijnShiftWord (l : List Bool) (q : (ZMod 2)[X]) (k : ℕ)
    (c : Fin 4 → ZMod 2) :
    AdjoinRoot.mk q
      (polyOfBits (wrappedDeBruijnShiftWord l k (List.ofFn fun i => BitString.bitEquiv (c i)))) =
        wrappedDeBruijnShift (polyOfBits (l ++ [true])) q k c := by
  have hword : (List.ofFn fun i => BitString.bitEquiv (c i)) =
      [BitString.bitEquiv (c 0), BitString.bitEquiv (c 1), BitString.bitEquiv (c 2),
        BitString.bitEquiv (c 3)] := rfl
  rw [hword, polyOfBits_wrappedDeBruijnShiftWord_four, wrappedDeBruijnShift,
    natDegree_polyOfBits_append_true]
  simp only [RingEquiv.symm_apply_apply]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The shift word is polynomial-time in the modulus and correction words and unary `k`. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnShiftWord {I : Type} {enc : I ↪ List Bool}
    {modulusTail correction : I → List Bool} {k : I → ℕ}
    (hmod : ComputableInPolyTime modulusTail enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) (hc : ComputableInPolyTime correction enc encBits) :
    ComputableInPolyTime (fun x => wrappedDeBruijnShiftWord (modulusTail x) (k x) (correction x))
      enc encBits := by
  polytime [wrappedDeBruijnShiftWord]

/-- Select the four correction bits from the layer and the last payload bit. -/
@[expose]
noncomputable def wrappedDeBruijnShiftIndex {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2)
    (i : Fin (orderOf g + 1)) (b : ZMod 2) : Fin 4 → ZMod 2 :=
  ![layerToggle (orderOf g) i.val, (layerDividend g i /ₘ p).coeff 0,
    w (Fin.last k) + b, w (Fin.last k)]

/-- Coordinate `0` of `wrappedDeBruijnShiftIndex g w i b` is `1` iff `i` is zero or `orderOf g`. -/
@[simp]
theorem wrappedDeBruijnShiftIndex_zero {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2)
    (i : Fin (orderOf g + 1)) (b : ZMod 2) :
    wrappedDeBruijnShiftIndex g w i b 0 = if i.val = 0 ∨ i.val = orderOf g then 1 else 0 := rfl

/-- Coordinate `2` of `wrappedDeBruijnShiftIndex g w i b` is `w (Fin.last k) + b`. -/
@[simp]
theorem wrappedDeBruijnShiftIndex_two {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2)
    (i : Fin (orderOf g + 1)) (b : ZMod 2) :
    wrappedDeBruijnShiftIndex g w i b 2 = w (Fin.last k) + b := rfl

/-- Coordinate `3` of `wrappedDeBruijnShiftIndex g w i b` is `w (Fin.last k)`. -/
@[simp]
theorem wrappedDeBruijnShiftIndex_three {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2)
    (i : Fin (orderOf g + 1)) (b : ZMod 2) :
    wrappedDeBruijnShiftIndex g w i b 3 = w (Fin.last k) := rfl

/-- Read the correction bits in affine shift order. The first is set on the two transitions
involving layer zero. The second is the highest layer coefficient. The last two are the last
payload bit with and without the edge bit added. Lookups beyond the packed word return zero. -/
@[expose]
def wrappedDeBruijnCorrectionBits (degree order layer : ℕ) (packed : List Bool)
    (edge : Bool) : List Bool :=
  let last := packed.getD (packed.length - 1) false
  [decide (layer = 0 ∨ layer = order), packed.getD (degree - 1) false, last ^^ edge, last]

/-- Each edge correction has four coordinates. -/
@[simp]
theorem length_wrappedDeBruijnCorrectionBits (degree order layer : ℕ) (packed : List Bool)
    (edge : Bool) : (wrappedDeBruijnCorrectionBits degree order layer packed edge).length = 4 := by
  simp [wrappedDeBruijnCorrectionBits]

/-- The two edge corrections differ in their third coordinate. -/
theorem wrappedDeBruijnCorrectionBits_false_ne_true (degree order layer : ℕ) (packed : List Bool) :
    wrappedDeBruijnCorrectionBits degree order layer packed false ≠
      wrappedDeBruijnCorrectionBits degree order layer packed true := by
  intro heq
  have hbit := congrArg (fun w : List Bool => w[2]?) heq
  simp [wrappedDeBruijnCorrectionBits] at hbit

private theorem layerDividend_div_coeff_zero {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (i : Fin (orderOf g + 1)) :
    (layerDividend g i /ₘ p).coeff 0 = (layerPolynomial g i).coeff (p.natDegree - 1) := by
  have hp := monic_of_ne_zero (Fact.out : Irreducible p).ne_zero
  have hp0 := (Fact.out : Irreducible p).natDegree_pos.ne'
  let c : ZMod 2 := (layerPolynomial g i).coeff (p.natDegree - 1)
  have hdiv : layerDividend g i /ₘ p = C c := by
    refine (div_modByMonic_unique (C c) (layerDividend g i - p * C c) hp ⟨by ring, ?_⟩).1
    rw [degree_eq_natDegree hp.ne_zero, degree_lt_iff_coeff_zero]
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hm'
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp0
      rw [coeff_sub, coeff_mul_C, hp.coeff_natDegree, one_mul, layerDividend, coeff_add,
        hn, coeff_X_mul, coeff_C_succ, add_zero]
      dsimp only [c]
      rw [hn, Nat.succ_sub_one, sub_self]
    · have hlt : (layerPolynomial g i).natDegree < p.natDegree := layerPolynomial_degree hp hp0 _
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hm')
      have hk1 : (layerPolynomial g i).coeff (p.natDegree + k) = 0 :=
        coeff_eq_zero_of_natDegree_lt (hlt.trans_le (Nat.le_add_right _ _))
      have hk2 : p.coeff (p.natDegree + 1 + k) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      rw [coeff_sub, coeff_mul_C, hk2, zero_mul, sub_zero, layerDividend, coeff_add,
        show p.natDegree + 1 + k = p.natDegree + k + 1 by omega,
        coeff_X_mul, coeff_C_succ, hk1, add_zero]
  rw [hdiv, coeff_C_zero]

/-- Coordinate `1` of `wrappedDeBruijnShiftIndex g w i b` equals the highest layer coefficient
`(wrappedDeBruijnPolynomial g ⟨w, i⟩).coeff (p.natDegree - 1)`. -/
@[simp]
theorem wrappedDeBruijnShiftIndex_one {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2)
    (i : Fin (orderOf g + 1)) (b : ZMod 2) :
    wrappedDeBruijnShiftIndex g w i b 1 =
      (wrappedDeBruijnPolynomial g ⟨w, i⟩).coeff (p.natDegree - 1) := by
  have hp0 : p.natDegree - 1 < p.natDegree :=
    Nat.sub_lt (Fact.out : Irreducible p).natDegree_pos zero_lt_one
  rw [wrappedDeBruijnShiftIndex, Matrix.cons_val_one, Matrix.cons_val_zero,
    layerDividend_div_coeff_zero g i, coeff_wrappedDeBruijnPolynomial_layer g w i hp0]

/-- On a packed wrapped vertex, the four computed bits encode its algebraic shift index. -/
theorem wrappedDeBruijnCorrectionBits_eq {l : List Bool}
    [Fact (Irreducible (polyOfBits (l ++ [true])))] (g : (AdjoinRoot (polyOfBits (l ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (l ++ [true]))) = AdjoinRoot.root (polyOfBits (l ++ [true])))
    {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) (b : ZMod 2) :
    let packed := wrappedDeBruijnVertexWord l i.val (List.ofFn fun j => BitString.bitEquiv (w j))
    wrappedDeBruijnCorrectionBits l.length (orderOf g) i.val packed (BitString.bitEquiv b) =
      List.ofFn fun j => BitString.bitEquiv (wrappedDeBruijnShiftIndex g w i b j) := by
  let p := polyOfBits (l ++ [true])
  let packed := wrappedDeBruijnVertexWord l i.val (List.ofFn fun j => BitString.bitEquiv (w j))
  have hp : p.Monic := monic_polyOfBits_append_true l
  have hs := (Fact.out : Irreducible p).natDegree_pos
  have hdeg : p.natDegree = l.length := natDegree_polyOfBits_append_true l
  have hpoly : polyOfBits packed = wrappedDeBruijnPolynomial g ⟨w, i⟩ :=
    polyOfBits_wrappedDeBruijnVertexWord g hg w i
  have hlow := congrArg (fun f : (ZMod 2)[X] => f.coeff (l.length - 1)) hpoly
  have hoff : l.length - 1 < p.natDegree := by omega
  change (polyOfBits packed).coeff (l.length - 1) =
    (payloadCode p.natDegree w + layerPolynomial g i).coeff (l.length - 1) at hlow
  rw [coeff_polyOfBits, coeff_add, coeff_payloadCode_zero w (.inl hoff), zero_add] at hlow
  have hlen : packed.length - 1 = l.length + k := by
    simp [packed]
  have hhigh := congrArg (fun f : (ZMod 2)[X] => f.coeff (l.length + k)) hpoly
  have hlast : (payloadCode p.natDegree w).coeff (l.length + k) = w (Fin.last k) := by
    rw [← hdeg]
    exact coeff_payloadCode w (Fin.last k)
  have hz : (layerPolynomial g i).coeff (l.length + k) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((layerPolynomial_degree hp hs.ne' _).trans_le (by omega))
  change (polyOfBits packed).coeff (l.length + k) =
    (payloadCode p.natDegree w + layerPolynomial g i).coeff (l.length + k) at hhigh
  rw [coeff_polyOfBits, coeff_add, hlast, hz, add_zero] at hhigh
  have ht : BitString.bitEquiv (layerToggle (orderOf g) i.val) =
      decide (i.val = 0 ∨ i.val = orderOf g) := by
    unfold layerToggle
    split
    next h => rw [decide_eq_true h, map_one, Bool.one_eq_true]
    next h => rw [decide_eq_false_iff_not.mpr h, map_zero, Bool.zero_eq_false]
  have hcarry : packed.getD (l.length - 1) false =
      BitString.bitEquiv ((layerDividend g i /ₘ p).coeff 0) := by
    apply BitString.bitEquiv.symm.injective
    rw [RingEquiv.symm_apply_apply, layerDividend_div_coeff_zero g i, hdeg]
    exact hlow
  have hlastBit : packed.getD (l.length + k) false = BitString.bitEquiv (w (Fin.last k)) :=
    BitString.bitEquiv.symm.injective (hhigh.trans (RingEquiv.symm_apply_apply _ _).symm)
  change [decide (i.val = 0 ∨ i.val = orderOf g), packed.getD (l.length - 1) false,
    packed.getD (packed.length - 1) false ^^ BitString.bitEquiv b,
    packed.getD (packed.length - 1) false] = _
  rw [show (List.ofFn fun j => BitString.bitEquiv (wrappedDeBruijnShiftIndex g w i b j)) =
      [BitString.bitEquiv (layerToggle (orderOf g) i.val),
        BitString.bitEquiv ((layerDividend g i /ₘ p).coeff 0),
        BitString.bitEquiv (w (Fin.last k) + b), BitString.bitEquiv (w (Fin.last k))] from rfl]
  rw [hlen, ht, hcarry, hlastBit, map_add, Bool.add_eq_xor]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The correction bits can be read in polynomial time in the packed word and the unary
degree, order, and layer. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnCorrectionBits {I : Type} {enc : I ↪ List Bool}
    {degree order layer : I → ℕ} {packed : I → List Bool} {edge : I → Bool}
    (hdegree : ComputableInPolyTime degree enc encUnary)
    (horder : ComputableInPolyTime order enc encUnary)
    (hlayer : ComputableInPolyTime layer enc encUnary)
    (hpacked : ComputableInPolyTime packed enc encBits)
    (hedge : ComputableInPolyTime edge enc encBool) :
    ComputableInPolyTime (fun x => wrappedDeBruijnCorrectionBits
      (degree x) (order x) (layer x) (packed x) (edge x)) enc encBits := by
  polytime [wrappedDeBruijnCorrectionBits]

/-- A quotient wider than the packed polynomial preserves the injective representation. -/
theorem wrappedDeBruijnEmbedding_injective {p q : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (hdeg : p.natDegree + k < q.natDegree) :
    Function.Injective (wrappedDeBruijnEmbedding q g (k := k)) := by
  have hp := Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero
  have hp0 := (Fact.out : Irreducible p).natDegree_pos.ne'
  have hq := Cslib.monic_of_ne_zero (show q ≠ 0 by
    rintro rfl
    simp at hdeg)
  intro v v' hv
  apply packedPolynomial_injective hp hp0 g k
  have hmod := congrArg (AdjoinRoot.modByMonicHom hq) hv
  have hpacked : wrappedDeBruijnPolynomial g v = wrappedDeBruijnPolynomial g v' := by
    simpa only [wrappedDeBruijnEmbedding, AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff hq).2 (degree_lt_degree
        ((wrappedDeBruijnPolynomial_natDegree_le g v).trans_lt hdeg)),
      (modByMonic_eq_self_iff hq).2 (degree_lt_degree
        ((wrappedDeBruijnPolynomial_natDegree_le g v').trans_lt hdeg))] using hmod
  exact hpacked

private theorem wrappedDeBruijnPolynomial_mem_degreeLT {p : (ZMod 2)[X]}
    [Fact (Irreducible p)] (g : (AdjoinRoot p)ˣ) {k : ℕ}
    (v : WrappedDeBruijnVertex k (orderOf g)) :
    wrappedDeBruijnPolynomial g v ∈ degreeLT (ZMod 2) (p.natDegree + k + 1) :=
  mem_degreeLT.mpr (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
    ((wrappedDeBruijnPolynomial_natDegree_le g v).trans_lt (Nat.lt_succ_self _))))

private theorem wrappedDeBruijnPolynomial_surjective {p : (ZMod 2)[X]}
    [Fact (Irreducible p)] (g : (AdjoinRoot p)ˣ) {k : ℕ}
    (horder : orderOf g + 1 = 2 ^ p.natDegree) :
    Function.Surjective (fun v : WrappedDeBruijnVertex k (orderOf g) =>
      (⟨wrappedDeBruijnPolynomial g v, wrappedDeBruijnPolynomial_mem_degreeLT g v⟩ :
        degreeLT (ZMod 2) (p.natDegree + k + 1))) := by
  let n := p.natDegree + k + 1
  let f : WrappedDeBruijnVertex k (orderOf g) → degreeLT (ZMod 2) n :=
    fun v => ⟨wrappedDeBruijnPolynomial g v, wrappedDeBruijnPolynomial_mem_degreeLT g v⟩
  let e := degreeLTEquiv (ZMod 2) n
  have : Finite (degreeLT (ZMod 2) n) := Finite.of_injective e e.injective
  apply ((Nat.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩).surjective
  · intro v v' h
    exact packedPolynomial_injective (Cslib.monic_of_ne_zero
      (Fact.out : Irreducible p).ne_zero) (Fact.out : Irreducible p).natDegree_pos.ne'
      g k (congrArg Subtype.val h)
  · rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simp only [WrappedDeBruijnVertex.card, Fintype.card_fun, Fintype.card_fin, ZMod.card, horder,
      ← pow_add]
    exact congrArg (2 ^ ·) (by omega)

/-- With a full clock and a spare coefficient, the wrapped vertex image and its translate
by the first unused power of the root are disjoint. Together they form the image of the
submodule of polynomials with one additional coefficient. This supplies the evaluation
domain step in the proof of Theorem 3.7 of [BenSassonSudan2008], §5.2. -/
theorem wrappedDeBruijnEmbedding_evaluationDomain {p q : (ZMod 2)[X]}
    [Fact (Irreducible p)] (g : (AdjoinRoot p)ˣ) {k : ℕ}
    (horder : orderOf g + 1 = 2 ^ p.natDegree)
    (hdeg : p.natDegree + k + 1 < q.natDegree) :
    let n := p.natDegree + k + 1
    let e := wrappedDeBruijnEmbedding q g (k := k)
    let I := Set.range e
    let J := Set.range (fun v => e v + AdjoinRoot.root q ^ n)
    Disjoint I J ∧ I ∪ J = ↑((degreeLT (ZMod 2) (n + 1)).map
      (AdjoinRoot.mkₐ q).toLinearMap) := by
  dsimp only
  let n := p.natDegree + k + 1
  let e := wrappedDeBruijnEmbedding q g (k := k)
  have hq := Cslib.monic_of_ne_zero (show q ≠ 0 by rintro rfl; simp at hdeg)
  have hlow (v) : (wrappedDeBruijnPolynomial g v).degree < (n : WithBot ℕ) :=
    mem_degreeLT.mp (wrappedDeBruijnPolynomial_mem_degreeLT g v)
  have hqdegree : (n : WithBot ℕ) < q.degree := by
    rwa [degree_eq_natDegree hq.ne_zero, Nat.cast_lt]
  have hhigh (v) : (wrappedDeBruijnPolynomial (k := k) g v + X ^ n).degree < q.degree := by
    rw [degree_eq_natDegree hq.ne_zero]
    have _ := hlow v
    nat_degree
  have htranslate (v) : e v + AdjoinRoot.root q ^ n =
      AdjoinRoot.mk q (wrappedDeBruijnPolynomial g v + X ^ n) := by
    simp only [e, wrappedDeBruijnEmbedding, map_add, map_pow, AdjoinRoot.mk_X]
  constructor
  · rw [Set.disjoint_left]
    rintro x ⟨v, rfl⟩ ⟨w, hw⟩
    change e w + AdjoinRoot.root q ^ n = e v at hw
    rw [htranslate] at hw
    have he := congrArg (AdjoinRoot.modByMonicHom hq) hw
    have he' : wrappedDeBruijnPolynomial g w + X ^ n = wrappedDeBruijnPolynomial g v := by
      simpa only [e, wrappedDeBruijnEmbedding, AdjoinRoot.modByMonicHom_mk,
        (modByMonic_eq_self_iff hq).mpr (hhigh w),
        (modByMonic_eq_self_iff hq).mpr ((hlow v).trans hqdegree)] using he
    have hc (u) := (degree_lt_iff_coeff_zero _ n).mp (hlow u) n le_rfl
    have h := congrArg (fun r : (ZMod 2)[X] => r.coeff n) he'
    simp [hc] at h
  · ext x
    constructor
    · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩)
      · exact ⟨_, mem_degreeLT.mpr ((hlow v).trans (by exact_mod_cast Nat.lt_succ_self n)), rfl⟩
      · refine ⟨_, mem_degreeLT.mpr ?_, (htranslate v).symm⟩
        have _ := hlow v
        nat_degree
    · rintro ⟨r, hr, rfl⟩
      let a := r.coeff n
      have hr' : r - C a * X ^ n ∈ degreeLT (ZMod 2) n := by
        apply mem_degreeLT.mpr
        rw [degree_lt_iff_coeff_zero]
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | hj
        · simp [a]
        · have hrj := (degree_lt_iff_coeff_zero _ _).mp
            (mem_degreeLT.mp hr) j (Nat.succ_le_of_lt hj)
          rw [coeff_sub, coeff_C_mul_X_pow, ite_eq_right hj.ne', hrj, sub_zero]
      obtain ⟨v, hv⟩ := wrappedDeBruijnPolynomial_surjective g horder ⟨_, hr'⟩
      have hp : wrappedDeBruijnPolynomial g v = r - C a * X ^ n := congrArg Subtype.val hv
      have heq : r = wrappedDeBruijnPolynomial g v + C a * X ^ n := by
        rw [hp, sub_add_cancel]
      have hab : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      rcases hab a with ha | ha
      · left
        exact ⟨v, by simp [wrappedDeBruijnEmbedding, heq, ha]⟩
      · right
        refine ⟨v, ?_⟩
        change e v + AdjoinRoot.root q ^ n = AdjoinRoot.mk q r
        rw [htranslate]
        simp [heq, ha]

/-- The fixed-width coefficient words enumerate the evaluation domain of the wrapped de Bruijn
coloring without duplicate residues. They can be supplied as the verifier's vanishing points
when the quotient modulus can hold the packed vertex and one additional coefficient. -/
theorem wrappedDeBruijnEmbedding_evaluationDomain_enumList {p q : (ZMod 2)[X]}
    [Fact (Irreducible p)] (g : (AdjoinRoot p)ˣ) {k : ℕ}
    (horder : orderOf g + 1 = 2 ^ p.natDegree)
    (hdeg : p.natDegree + k + 1 < q.natDegree) :
    let n := p.natDegree + k + 1
    let e := wrappedDeBruijnEmbedding q g (k := k)
    let roots := (BitString.enumList (n + 1)).map (AdjoinRoot.mk q ∘ polyOfBits)
    roots.Nodup ∧ {x | x ∈ roots} =
      Set.range e ∪ Set.range (fun v => e v + AdjoinRoot.root q ^ n) := by
  intro n e roots
  have hroots : roots = List.ofFn (fun i : Fin (2 ^ (n + 1)) =>
      AdjoinRoot.mk q (polyOfCode i)) := by
    dsimp only [roots]
    rw [BitString.enumList_eq_ofFn, List.map_ofFn]
    congr 1
    funext i
    change AdjoinRoot.mk q (polyOfBits (List.ofFn _)) = AdjoinRoot.mk q (polyOfCode i)
    rw [← BitString.lowBits_eq_ofFn_equivFin_symm (n + 1) i, polyOfBits_lowBits i.isLt]
  have hmonic := Cslib.monic_of_ne_zero (show q ≠ 0 by rintro rfl; simp at hdeg)
  have hremainder (i : Fin (2 ^ (n + 1))) :
      AdjoinRoot.modByMonicHom hmonic (AdjoinRoot.mk q (polyOfCode i)) = polyOfCode i := by
    rw [AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff hmonic]
    exact (degree_polyOfCode_lt i.isLt).trans_le
      (by rw [degree_eq_natDegree hmonic.ne_zero]; exact_mod_cast hdeg)
  rw [hroots]
  constructor
  · apply List.nodup_ofFn_ofInjective
    intro i j hij
    apply Fin.ext
    apply polyOfCode_injective
    simpa only [hremainder] using congrArg (AdjoinRoot.modByMonicHom hmonic) hij
  · rw [(wrappedDeBruijnEmbedding_evaluationDomain (q := q) g horder hdeg).2]
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_ofFn, SetLike.mem_coe, Submodule.mem_map]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, mem_degreeLT.mpr (degree_polyOfCode_lt i.isLt), rfl⟩
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨m, rfl⟩ := polyOfCode_surjective f
      have hm : m < 2 ^ (n + 1) := by
        rcases eq_or_ne m 0 with rfl | hm
        · positivity
        apply (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hm).mp
        rw [← natDegree_polyOfCode hm]
        have h := mem_degreeLT.mp hf
        rw [degree_eq_natDegree (polyOfCode_ne_zero_and_natDegree hm).1] at h
        exact_mod_cast h
      exact ⟨⟨m, hm⟩, rfl⟩

/-- Algebraic step toward the short PCP arithmetization tracked in #8457.
The successor uses one of sixteen shifts because the clock includes zero. This repairs
the count of distinct nonzero clock powers in [BenSassonSudan2008], Propositions 5.10–5.11.
The target quotient need not be a field, and callers supply a primitive clock root
when they need all elements of the smaller field as layer labels.
The left side embeds `wrappedDeBruijnSuccessor b ⟨w, i⟩`. Induction on the walk would give a
polynomial-side form of `wrappedDeBruijnWalk`: the embedded endpoint is the starting point
times a power of the root, plus a combination of the shifts along the way. It is not stated
here. -/
theorem wrappedDeBruijnEmbedding_step {p q : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (hg : (g : AdjoinRoot p) = AdjoinRoot.root p)
    {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) (b : ZMod 2) :
    wrappedDeBruijnEmbedding q g ⟨wrappedDeBruijnWordStep b w, i + 1⟩ =
      AdjoinRoot.root q * wrappedDeBruijnEmbedding q g ⟨w, i⟩ +
        wrappedDeBruijnShift p q k (wrappedDeBruijnShiftIndex g w i b) := by
  unfold wrappedDeBruijnEmbedding wrappedDeBruijnShift
  rw [← AdjoinRoot.mk_X (f := q), ← map_mul, ← map_add]
  congr 1
  have h0 : wrappedDeBruijnShiftIndex g w i b 0 = layerToggle (orderOf g) i.val := rfl
  have h1 : wrappedDeBruijnShiftIndex g w i b 1 = (layerDividend g i /ₘ p).coeff 0 := rfl
  have h2 : wrappedDeBruijnShiftIndex g w i b 2 = w (Fin.last k) + b := rfl
  have h3 : wrappedDeBruijnShiftIndex g w i b 3 = w (Fin.last k) := rfl
  simp only [wrappedDeBruijnPolynomial, payloadCode_step, layerPolynomial_step g hg i,
    layerDividend, h0, h1, h2, h3]
  ring

/-- Compute an affine neighbor by shifting the packed word by one coefficient, applying the
correction word, and keeping the original width. The leading one of the modulus is implicit. -/
@[expose]
def wrappedDeBruijnNeighborWord (modulusTail : List Bool) (order layer : ℕ) (packed : List Bool)
    (edge : Bool) : List Bool :=
  let k := packed.length - (modulusTail.length + 1)
  let correction := wrappedDeBruijnCorrectionBits modulusTail.length order layer packed edge
  ((false :: packed).zipWith xor (wrappedDeBruijnShiftWord modulusTail k correction)).take
    packed.length

/-- The affine step preserves the packed word width. -/
@[simp]
theorem length_wrappedDeBruijnNeighborWord (modulusTail : List Bool) (order layer : ℕ)
    (packed : List Bool) (edge : Bool) :
    (wrappedDeBruijnNeighborWord modulusTail order layer packed edge).length = packed.length := by
  simp only [wrappedDeBruijnNeighborWord, List.length_take, List.length_zipWith, List.length_cons,
    length_wrappedDeBruijnShiftWord]
  omega

/-- The affine step returns exactly the packed word for the wrapped de Bruijn successor. -/
theorem wrappedDeBruijnNeighborWord_eq {l : List Bool}
    [Fact (Irreducible (polyOfBits (l ++ [true])))] (g : (AdjoinRoot (polyOfBits (l ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (l ++ [true]))) = AdjoinRoot.root (polyOfBits (l ++ [true])))
    {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) (b : ZMod 2) :
    wrappedDeBruijnNeighborWord l (orderOf g) i.val
      (wrappedDeBruijnVertexWord l i.val (List.ofFn fun j => BitString.bitEquiv (w j)))
      (BitString.bitEquiv b) =
    wrappedDeBruijnVertexWord l (i + 1).val
      (List.ofFn fun j => BitString.bitEquiv (wrappedDeBruijnWordStep b w j)) := by
  let packed := wrappedDeBruijnVertexWord l i.val (List.ofFn fun j => BitString.bitEquiv (w j))
  let next := wrappedDeBruijnVertexWord l (i + 1).val
    (List.ofFn fun j => BitString.bitEquiv (wrappedDeBruijnWordStep b w j))
  let correction := wrappedDeBruijnCorrectionBits l.length (orderOf g) i.val packed
    (BitString.bitEquiv b)
  let shifted := wrappedDeBruijnShiftWord l k correction
  let full := (false :: packed).zipWith xor shifted
  have hwidth : packed.length = l.length + (k + 1) := by simp [packed]
  have hnext : next.length = packed.length := by simp [next, hwidth]
  have hk : packed.length - (l.length + 1) = k := by omega
  have hequal : (false :: packed).length = shifted.length := by
    simp only [shifted, List.length_cons, length_wrappedDeBruijnShiftWord, hwidth]
    omega
  have hfull : full.length = packed.length + 1 := by
    simp only [full, List.length_zipWith, ← hequal, min_self, List.length_cons]
  have hpoly : polyOfBits full = polyOfBits next := by
    -- Taking the target quotient by zero recovers an equality of polynomials.
    have hstep := wrappedDeBruijnEmbedding_step (q := 0) g hg w i b
    simp only [wrappedDeBruijnEmbedding] at hstep
    rw [← polyOfBits_wrappedDeBruijnVertexWord g hg (wrappedDeBruijnWordStep b w) (i + 1),
      ← polyOfBits_wrappedDeBruijnVertexWord g hg w i,
      ← mk_polyOfBits_wrappedDeBruijnShiftWord l 0 k,
      ← wrappedDeBruijnCorrectionBits_eq g hg w i b,
      ← AdjoinRoot.mk_X, ← map_mul, ← map_add, AdjoinRoot.mk_eq_mk, zero_dvd_iff,
      sub_eq_zero] at hstep
    change polyOfBits ((false :: packed).zipWith xor shifted) = polyOfBits next
    rw [polyOfBits_zipWith_xor hequal, polyOfBits_cons,
      BitString.bitEquiv_symm_false, map_zero, zero_add]
    exact hstep.symm
  change ((false :: packed).zipWith xor (wrappedDeBruijnShiftWord l
    (packed.length - (l.length + 1)) correction)).take packed.length = next
  rw [hk]
  change full.take packed.length = next
  apply List.ext_getElem
  · rw [List.length_take, hfull, min_eq_left (Nat.le_succ _), hnext]
  · intro j hj hjnext
    have hjfull : j < full.length := by
      rw [List.length_take, Nat.lt_min] at hj
      exact hj.2
    have hcoeff := congrArg (fun f : (ZMod 2)[X] => f.coeff j) hpoly
    change (polyOfBits full).coeff j = (polyOfBits next).coeff j at hcoeff
    rw [coeff_polyOfBits, coeff_polyOfBits, List.getD_eq_getElem _ _ hjfull,
      List.getD_eq_getElem _ _ hjnext] at hcoeff
    rw [List.getElem_take]
    exact BitString.bitEquiv.symm.injective hcoeff

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The affine successor is polynomial-time with raw words and unary order and layer. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnNeighborWord {I : Type} {enc : I ↪ List Bool}
    {modulusTail packed : I → List Bool} {order layer : I → ℕ} {edge : I → Bool}
    (hmod : ComputableInPolyTime modulusTail enc encBits)
    (horder : ComputableInPolyTime order enc encUnary)
    (hlayer : ComputableInPolyTime layer enc encUnary)
    (hpacked : ComputableInPolyTime packed enc encBits)
    (hedge : ComputableInPolyTime edge enc encBool) :
    ComputableInPolyTime
      (fun x => wrappedDeBruijnNeighborWord (modulusTail x) (order x) (layer x) (packed x) (edge x))
      enc encBits := by
  polytime [wrappedDeBruijnNeighborWord]

end Cslib.PCP
