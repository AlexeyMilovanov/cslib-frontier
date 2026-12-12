/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.BinaryAffineVerifier
public import CslibFrontier.Computability.PCP.WrappedDeBruijnCNF
public import CslibFrontier.Computability.PCP.WrappedDeBruijnConstraintTerms
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Affine verifier inputs for wrapped coloring

The wrapped coloring domain and its eighteen queries determine the modulus selection and the
field-point prefix in the encoded affine verifier input. The low-level construction takes the terms
and two subcheck tape widths as inputs. The compiler uses the prepared field and roots to derive
the terms from the supplied alphabet and local predicate.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnAffineInput` assembles the encoded verifier input.
* `Cslib.PCP.wrappedDeBruijnCompiledAffineInput` fills in the terms for the local predicates.
* `Cslib.PCP.WrappedDeBruijnEncodedClause` is one successor triple as anchor bits, a unary layer,
  and a polarity indexed by `Fin 3`.
* `Cslib.PCP.wrappedDeBruijnEncodedClauseOf` reads a typed clause into that record. The anchor
  word has length `k + 1`.
* `Cslib.PCP.wrappedDeBruijnEncodedCNFAccepts` is the encoded callback. A clause whose anchor
  word has length other than `width + 1` is skipped.

## Main results

* `Cslib.PCP.wrappedDeBruijnAffineInput_domain` identifies the field and the decoded points.
* `Cslib.PCP.wrappedDeBruijnAffineInput_rootWord` shows that the two root decoders agree.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnAffineInput` gives the preparation time bound
  when the explicit domain has polynomial size.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCompiledAffineInput` extends that bound to
  preparation with a polynomial-time local predicate.
* `Cslib.PCP.eval_wrappedDeBruijnCompiledAffineInput_vertex` identifies the two compiled
  equations at each vertex: the local rejection bit and the alphabet membership check.
* `Cslib.PCP.eval_wrappedDeBruijnCompiledAffineInput_roots_eq_zero_iff` characterizes
  simultaneous vanishing by a valid coloring agreeing with the supplied labeling.
* `Cslib.PCP.wrappedDeBruijnAffineInput_verifierField` certifies the canonical modulus
  and its consistency and Reed–Solomon bounds.
* `Cslib.PCP.exists_wrappedDeBruijnCompiledAffineInput_polynomial_iff` characterizes
  satisfiability by a labeling polynomial below the vertex-count degree bound.
* `Cslib.PCP.exists_wrappedDeBruijnCNFCompiledAffineInput_polynomial_iff` specializes that
  characterization to local CNF clauses, with alphabet symbol `0` read as `false` and symbol
  `1` read as `true`.
* `Cslib.PCP.exists_wrappedDeBruijnCompiledAffineInput_constraint` puts the compiled
  polynomial on the verifier's finite slot type and certifies its individual degrees.
* `Cslib.PCP.wrappedDeBruijnEncodedCNFAccepts_ofClause` shows the encoded callback agrees with
  the typed one on clauses from `wrappedDeBruijnEncodedClauseOf`.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnEncodedCNFAccepts` accepts an encoded clause
  list in polynomial time for an instance-varying width and order.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCNFCompiledAffineInput` prepares the compiled
  verifier from that callback.
-/

public section

namespace Cslib.PCP

open BinaryField Polynomial Turing.MultiTapeTM ComputableInPolyTime

/-- Assemble the explicit wrapped coloring domain and affine slots with a supplied term list
and the labeling and quotient check tape widths. The supplied answer degree is the individual
degree bound used for field selection. The field evaluation prefix spans the whole power basis. -/
@[expose]
def wrappedDeBruijnAffineInput (clockTail : List Bool) (k answerDegree : ℕ)
    (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ) : BinaryAffineVerifierInput :=
  let roots := BitString.enumList (clockTail.length + k + 2)
  let slots := List.ofFn (wrappedDeBruijnAffineSlot clockTail k)
  let tail := wrappedDeBruijnVerifierModulusTail slots.length answerDegree roots.length
  ⟨tail, roots, slots, terms, labelingWidth, quotientWidth, tail.length⟩

private theorem one_lt_wrappedDeBruijnRootCount (clockTail : List Bool) (k : ℕ) :
    1 < (BitString.enumList (clockTail.length + k + 2)).length := by
  rw [BitString.length_enumList]
  exact Nat.one_lt_two_pow (by omega)

private theorem wrappedDeBruijnAffineInput_field (clockTail : List Bool) (k answerDegree : ℕ)
    (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ) :
    let input :=
      wrappedDeBruijnAffineInput clockTail k answerDegree terms labelingWidth quotientWidth
    Irreducible (polyOfBits (input.modulusTail ++ [true])) ∧
      clockTail.length + k + 2 < input.modulusTail.length := by
  intro input
  let rank := clockTail.length + k + 2
  let points := (BitString.enumList rank).length
  have hpoints : 1 < points := one_lt_wrappedDeBruijnRootCount clockTail k
  obtain ⟨hmodulus, hcapacity⟩ :=
    wrappedDeBruijnVerifierModulusTail_spec (queries := 18) (degree := answerDegree) hpoints
  have hq : polyOfBits (input.modulusTail ++ [true]) =
      polyOfCode (wrappedDeBruijnVerifierFieldCode 18 answerDegree points) := by
    simpa only [input, wrappedDeBruijnAffineInput, List.length_ofFn] using hmodulus
  rw [hq]
  have hirr :=
    (wrappedDeBruijnVerifierFieldCode_spec (queries := 18) (degree := answerDegree) hpoints).1
  refine ⟨hirr, (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ?_⟩
  simpa only [input, wrappedDeBruijnAffineInput, List.length_ofFn, points,
    BitString.length_enumList] using hcapacity

/-- The wrapped verifier preparation selects the canonical modulus with room for
the packed roots. The field meets the consistency bound and both Reed–Solomon degree
cutoffs. The labeling cutoff is the root count. The quotient cutoff multiplies one less
than the root count by the slot count and answer degree. -/
theorem wrappedDeBruijnAffineInput_verifierField (clockTail : List Bool)
    (k answerDegree : ℕ) (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnAffineInput clockTail k answerDegree terms labelingWidth
      quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let points := input.roots.length
    let d := input.slots.length * answerDegree
    clockTail.length + k + 2 < input.modulusTail.length ∧
      input.modulusTail ++ [true] = BinaryField.modulusBits input.modulusTail.length ∧
      100 * ((d + 1) * (points - 1)) < Nat.card (AdjoinRoot q) ∧
      points ≤ Nat.card (AdjoinRoot q) / 8 ∧ d * (points - 1) ≤ Nat.card (AdjoinRoot q) / 8 := by
  intro input q points d
  have hpoints : 1 < points := one_lt_wrappedDeBruijnRootCount clockTail k
  have hq : q = polyOfCode (wrappedDeBruijnVerifierFieldCode input.slots.length
      answerDegree points) := (wrappedDeBruijnVerifierModulusTail_spec hpoints).1
  have hsize : 100 * ((d + 1) * (points - 1)) < Nat.card (AdjoinRoot q) := by
    rw [hq, ← Nat.mul_assoc]
    exact (wrappedDeBruijnVerifierFieldCode_spec hpoints).2.2.2.1
  have hprod : points - 1 ≤ (d + 1) * (points - 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hquotient : d * (points - 1) ≤ (d + 1) * (points - 1) :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hcanonical :
      input.modulusTail ++ [true] = BinaryField.modulusBits input.modulusTail.length :=
    wrappedDeBruijnVerifierModulusTail_canonical hpoints
  have hwidth :=
    (wrappedDeBruijnAffineInput_field clockTail k answerDegree terms labelingWidth quotientWidth).2
  refine ⟨hwidth, hcanonical, hsize,
    (Nat.le_div_iff_mul_le (by decide)).mpr ?_, (Nat.le_div_iff_mul_le (by decide)).mpr ?_⟩
  · omega
  · omega

/-- Every prepared root word fits the modulus width. On these words the interpolation decoder
agrees with the full polynomial residue used for the vanishing test. -/
theorem wrappedDeBruijnAffineInput_rootWord (clockTail : List Bool) (k answerDegree : ℕ)
    (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ) (word : List Bool) :
    let input :=
      wrappedDeBruijnAffineInput clockTail k answerDegree terms labelingWidth quotientWidth
    word ∈ input.roots → word.length ≤ input.modulusTail.length ∧
      fieldOfBits (modulusBasis input.modulusTail) word =
        AdjoinRoot.mk (polyOfBits (input.modulusTail ++ [true])) (polyOfBits word) := by
  intro input hword
  have hwidth :=
    (wrappedDeBruijnAffineInput_field clockTail k answerDegree terms labelingWidth quotientWidth).2
  have hwordWidth : word.length = clockTail.length + k + 2 :=
    BitString.length_of_mem_enumList hword
  have hle : word.length ≤ input.modulusTail.length := hwordWidth.le.trans hwidth.le
  exact ⟨hle, fieldOfBits_modulusBasis_of_length_le _ _ hle⟩

/-- The point prefix has the width of the selected field. With a full clock, the decoded
vanishing list enumerates the vertices and their translate once each. -/
theorem wrappedDeBruijnAffineInput_domain (clockTail : List Bool)
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))] {k : ℕ} (answerDegree : ℕ)
    (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ)
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (horder : orderOf g + 1 = 2 ^ clockTail.length) :
    let input :=
      wrappedDeBruijnAffineInput clockTail k answerDegree terms labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let e := wrappedDeBruijnEmbedding q g (k := k)
    let roots := input.roots.map (AdjoinRoot.mk q ∘ polyOfBits)
    Irreducible q ∧ input.pointWidth = q.natDegree ∧ roots.Nodup ∧
      {x | x ∈ roots} = Set.range e ∪
        Set.range (fun v => e v + AdjoinRoot.root q ^ (clockTail.length + k + 1)) := by
  intro input q e roots
  obtain ⟨hirr, hcapacity⟩ :=
    wrappedDeBruijnAffineInput_field clockTail k answerDegree terms labelingWidth quotientWidth
  have hwidth : q.natDegree = input.pointWidth := natDegree_polyOfBits_append_true _
  have hfit : clockTail.length + k + 1 < q.natDegree := by
    rw [hwidth]
    change clockTail.length + k + 1 < input.modulusTail.length
    exact (Nat.lt_succ_self _).trans hcapacity
  refine ⟨hirr, hwidth.symm, ?_⟩
  simpa only [input, wrappedDeBruijnAffineInput, e, roots, natDegree_polyOfBits_append_true] using
    wrappedDeBruijnEmbedding_evaluationDomain_enumList (q := q) (k := k) g
      (by simpa only [natDegree_polyOfBits_append_true] using horder)
      (by simpa only [natDegree_polyOfBits_append_true] using hfit)

/-- The input preparation is polynomial-time in the certified parameters and supplied terms
when the number of wrapped vanishing points is polynomially bounded. The width parameters are
in unary. -/
theorem computableInPolyTime_wrappedDeBruijnAffineInput {I : Type} {enc : I ↪ List Bool}
    {clockTail : I → List Bool} {k answerDegree labelingWidth quotientWidth : I → ℕ}
    {terms : I → List PolynomialTerm}
    (hclock : ComputableInPolyTime clockTail enc encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (hdegree : ComputableInPolyTime answerDegree enc encUnary)
    (hterms : ComputableInPolyTime terms enc (encList PolynomialTerm.enc))
    (hlabeling : ComputableInPolyTime labelingWidth enc encUnary)
    (hquotient : ComputableInPolyTime quotientWidth enc encUnary)
    (hbudget : PolyBounded (fun x => (enc x).length)
      fun x => 2 ^ ((clockTail x).length + k x + 2)) :
    ComputableInPolyTime (fun x => wrappedDeBruijnAffineInput (clockTail x) (k x) (answerDegree x)
      (terms x) (labelingWidth x) (quotientWidth x)) enc BinaryAffineVerifierInput.enc := by
  have hroots := bitsEnumList_of_polyBounded (by polytime) hbudget
  have hslots := computableInPolyTime_wrappedDeBruijnAffineSlots hclock hk
  have htail := computableInPolyTime_wrappedDeBruijnVerifierModulusTail
    hslots.length_list' hdegree hroots.length_list'
  exact BinaryAffineVerifierInput.enc_mk_polyTime htail hroots hslots hterms hlabeling hquotient
    (by polytime)

/-- Prepare the wrapped coloring verifier input from an explicit alphabet, a unary-bound
clock order, and a Boolean local predicate. The field is sized using the alphabet cardinality
as the individual degree bound, and the supplied subcheck tape widths are carried through. -/
@[expose] def wrappedDeBruijnCompiledAffineInput (clockTail : List Bool) (k order : ℕ)
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) : BinaryAffineVerifierInput :=
  let input :=
    wrappedDeBruijnAffineInput clockTail k alphabet.length [] labelingWidth quotientWidth
  let terms :=
    wrappedDeBruijnConstraintTerms clockTail input.modulusTail order alphabet input.roots accepts
  { input with terms := terms }

/-- Use the domain and field laws of the low-level constructor with the compiled terms. -/
theorem wrappedDeBruijnCompiledAffineInput_eq_affineInput (clockTail : List Bool) (k order : ℕ)
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) :
    let input :=
      wrappedDeBruijnAffineInput clockTail k alphabet.length [] labelingWidth quotientWidth
    let terms :=
      wrappedDeBruijnConstraintTerms clockTail input.modulusTail order alphabet input.roots accepts
    wrappedDeBruijnCompiledAffineInput clockTail k order alphabet accepts labelingWidth
      quotientWidth =
      wrappedDeBruijnAffineInput clockTail k alphabet.length terms labelingWidth quotientWidth := by
  simp only [wrappedDeBruijnCompiledAffineInput, wrappedDeBruijnAffineInput]

/-- Full term and input preparation is polynomial-time when the wrapped domain has polynomial
size and the predicate is polynomial-time on unary layer and color indices and the raw payload.
The layer order, payload parameter and subcheck tape widths are unary. -/
theorem computableInPolyTime_wrappedDeBruijnCompiledAffineInput {I : Type}
    {enc : I ↪ List Bool} {clockTail : I → List Bool} {k order labelingWidth quotientWidth : I → ℕ}
    {alphabet : I → List (List Bool)} {accepts : I → ℕ → List Bool → (Fin 3 → ℕ) → Bool}
    (hclock : ComputableInPolyTime clockTail enc encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (horder : ComputableInPolyTime order enc encUnary)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hlabeling : ComputableInPolyTime labelingWidth enc encUnary)
    (hquotient : ComputableInPolyTime quotientWidth enc encUnary)
    (hbudget : PolyBounded (fun x => (enc x).length)
      fun x => 2 ^ ((clockTail x).length + k x + 2))
    (haccepts : ComputableInPolyTime
      (fun (((a, layer), payload), colors) => accepts a layer payload colors)
      (encProd (encProd (encProd enc encUnary) encBits) (encPi encUnary)) encBool) :
    ComputableInPolyTime (fun x => wrappedDeBruijnCompiledAffineInput (clockTail x) (k x)
      (order x) (alphabet x) (accepts x) (labelingWidth x) (quotientWidth x))
      enc BinaryAffineVerifierInput.enc := by
  let prepare := fun x => wrappedDeBruijnAffineInput (clockTail x) (k x) (alphabet x).length
    [] (labelingWidth x) (quotientWidth x)
  have hprepare : ComputableInPolyTime prepare enc BinaryAffineVerifierInput.enc :=
    computableInPolyTime_wrappedDeBruijnAffineInput hclock hk halphabet.length_list'
      (const []) hlabeling hquotient hbudget
  have htail := BinaryAffineVerifierInput.enc_modulusTail_polyTime hprepare
  have hroots := BinaryAffineVerifierInput.enc_roots_polyTime hprepare
  have hterms := computableInPolyTime_wrappedDeBruijnConstraintTerms hclock htail horder halphabet
    hroots haccepts
  exact BinaryAffineVerifierInput.enc_mk_polyTime htail hroots
    (BinaryAffineVerifierInput.enc_slots_polyTime hprepare) hterms hlabeling hquotient
    (BinaryAffineVerifierInput.enc_pointWidth_polyTime hprepare)

/-- The field selector supplies an irreducible modulus for every compiled verifier input. -/
theorem irreducible_wrappedDeBruijnCompiledAffineInput (clockTail : List Bool) (k order : ℕ)
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k order alphabet accepts
      labelingWidth quotientWidth
    Irreducible (polyOfBits (input.modulusTail ++ [true])) := by
  exact (wrappedDeBruijnAffineInput_field clockTail k alphabet.length []
    labelingWidth quotientWidth).1

private theorem mk_polyOfBits_taggedVertex {clockTail : List Bool}
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))]
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (clockTail ++ [true]))) =
      AdjoinRoot.root (polyOfBits (clockTail ++ [true]))) {q : (ZMod 2)[X]} {k : ℕ}
    (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) (tag : Bool) :
    let payload := List.ofFn fun j => BitString.bitEquiv (w j)
    let packed := wrappedDeBruijnVertexWord clockTail i.val payload
    AdjoinRoot.mk q (polyOfBits (packed ++ [tag])) =
      wrappedDeBruijnEmbedding q g (w, i) +
        if tag then AdjoinRoot.root q ^ (clockTail.length + k + 1) else 0 := by
  intro payload packed
  have hlen : packed.length = clockTail.length + k + 1 := by
    simp [packed, payload, length_wrappedDeBruijnVertexWord, Nat.add_assoc]
  simp only [polyOfBits_append, hlen, map_add, map_mul, map_pow, AdjoinRoot.mk_X,
    wrappedDeBruijnEmbedding, show polyOfBits packed = wrappedDeBruijnPolynomial g (w, i) from
      polyOfBits_wrappedDeBruijnVertexWord g hg w i]
  cases tag <;> simp [polyOfBits_cons, polyOfBits_nil, BitString.bitEquiv_symm_false,
    BitString.bitEquiv_symm_true]

private theorem wrappedDeBruijnAffineInput_decodedRoots_injOn (clockTail : List Bool)
    (k answerDegree : ℕ) (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnAffineInput clockTail k answerDegree terms labelingWidth
      quotientWidth
    Set.InjOn (fieldOfBits (modulusBasis input.modulusTail)) {word | word ∈ input.roots} := by
  intro input u hu v hv heq
  let B := modulusBasis input.modulusTail
  have hlu := BitString.length_of_mem_enumList hu
  have hlv := BitString.length_of_mem_enumList hv
  have hle := (wrappedDeBruijnAffineInput_rootWord clockTail k answerDegree terms
    labelingWidth quotientWidth _ hu).1
  apply List.ext_getElem (hlu.trans hlv.symm)
  intro b hbu hbv
  have hbit := congrArg (fun x => B.repr x ⟨b, hbu.trans_le hle⟩) heq
  exact BitString.bitEquiv.symm.injective (by
    simpa only [B, repr_fieldOfBits, Fin.val_mk, List.getD_eq_getElem _ _ hbu,
      List.getD_eq_getElem _ _ hbv] using hbit)

private theorem wrappedDeBruijnAffineInput_decodedRoots_injective (clockTail : List Bool)
    (k answerDegree : ℕ) (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnAffineInput clockTail k answerDegree terms labelingWidth
      quotientWidth
    Function.Injective fun j : Fin input.roots.length =>
      fieldOfBits (modulusBasis input.modulusTail) (input.roots.getD j []) := by
  intro input i j heq
  have hword : input.roots.getD i [] = input.roots.getD j [] :=
    wrappedDeBruijnAffineInput_decodedRoots_injOn clockTail k answerDegree terms
      labelingWidth quotientWidth (List.getD_mem [] i.isLt) (List.getD_mem [] j.isLt) heq
  apply List.nodup_iff_injective_getElem.mp (BitString.nodup_enumList (clockTail.length + k + 2))
  change input.roots[i.val] = input.roots[j.val]
  simpa only [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] using hword

private theorem taggedVertex_mem_enumList (clockTail : List Bool) {k : ℕ} (i : ℕ)
    (w : Fin (k + 1) → ZMod 2) (tag : Bool) :
    wrappedDeBruijnVertexWord clockTail i (List.ofFn fun j => BitString.bitEquiv (w j)) ++ [tag] ∈
      BitString.enumList (clockTail.length + k + 2) := by
  rw [BitString.mem_enumList]
  simp [length_wrappedDeBruijnVertexWord, Nat.add_assoc]

local macro "compiledAffineArgs" input:term:arg q:term:arg f:term:arg word:term:arg : term =>
  `(fun j =>
    let point := AdjoinRoot.mk $q (polyOfBits $word)
    let labels := (BinaryAffineVerifierInput.slots $input).map fun slot =>
      $f (AdjoinRoot.mk $q (polyOfBits
        (AffineLabelSlot.address slot (BinaryAffineVerifierInput.modulusTail $input) $word)))
    (labels ++ [point]).getD j 0)

local macro "compiledAffineEval"
    input:term:arg q:term:arg B:term:arg f:term:arg word:term:arg : term =>
  `(MvPolynomial.eval (compiledAffineArgs $input $q $f $word)
    (polynomialOfTerms $B (BinaryAffineVerifierInput.terms $input)))

/-- With a labeling interpreted as a field function, the compiler's equation at a packed
original vertex is its local rejection bit, provided the three colors are in the decoded
alphabet. The equation at the translated vertex vanishes exactly for an alphabet symbol.
The evaluation uses the verifier's slot order and appends the decoded point after the labels. -/
theorem eval_wrappedDeBruijnCompiledAffineInput_vertex {clockTail : List Bool}
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))]
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (clockTail ++ [true]))) =
      AdjoinRoot.root (polyOfBits (clockTail ++ [true]))) {k : ℕ}
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k (orderOf g) alphabet accepts
      labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
      clockTail k (orderOf g) alphabet accepts labelingWidth quotientWidth⟩
    let B := modulusBasis input.modulusTail
    let payload := List.ofFn fun j => BitString.bitEquiv (w j)
    let packed := wrappedDeBruijnVertexWord clockTail i.val payload
    let vertex := (w, i)
    let embed := wrappedDeBruijnEmbedding q g (k := k)
    let neighbors := ![vertex, wrappedDeBruijnSuccessor 0 vertex, wrappedDeBruijnSuccessor 1 vertex]
    ∀ f : AdjoinRoot q → AdjoinRoot q,
      let args (tag : Bool) := compiledAffineArgs input q f (packed ++ [tag])
      let evaluate (tag : Bool) := MvPolynomial.eval (args tag) (polynomialOfTerms B input.terms)
      ((evaluate true = 0 ↔ f (embed vertex) ∈ alphabet.map (fieldOfBits B))) ∧
      ((Function.Injective fun j : Fin alphabet.length => fieldOfBits B (alphabet.getD j [])) →
        ∀ colors : Fin 3 → Fin alphabet.length,
          (∀ j, f (embed (neighbors j)) = fieldOfBits B (alphabet.getD (colors j) [])) →
          evaluate false = if accepts i.val payload (fun j => (colors j).val) then 0 else 1) := by
  intro input q hq B payload packed vertex embed neighbors f args evaluate
  have hslots : input.slots.length = 18 := List.length_ofFn
  have hmem (tag : Bool) : packed ++ [tag] ∈ input.roots := by
    exact taggedVertex_mem_enumList clockTail i.val w tag
  have hpoint (tag : Bool) : args tag 18 = fieldOfBits B (packed ++ [tag]) := by
    simp only [args, List.getD_append_singleton, List.length_map, hslots,
      lt_irrefl, ite_false, ite_true]
    exact (wrappedDeBruijnAffineInput_rootWord clockTail k alphabet.length [] labelingWidth
      quotientWidth (packed ++ [tag]) (hmem tag)).2.symm
  have hslice (tag : Bool) :
      evaluate tag = MvPolynomial.eval (args tag) (polynomialOfTerms B
        (if tag then alphabetMembershipTerms input.modulusTail alphabet 1
        else wrappedDeBruijnVertexTerms clockTail input.modulusTail (orderOf g)
          alphabet packed accepts)) :=
    eval_wrappedDeBruijnConstraintTerms clockTail input.modulusTail (orderOf g) alphabet
      input.roots accepts packed tag (hmem tag) (args tag)
      (wrappedDeBruijnAffineInput_decodedRoots_injective clockTail k alphabet.length []
        labelingWidth quotientWidth) (hpoint tag)
  have hquery (tag : Bool) (j : Fin 18) :
      let point := AdjoinRoot.mk q (polyOfBits (packed ++ [tag]))
      args tag j.val = f (match wrappedDeBruijnQueryIndex.symm j with
        | .inl () => point
        | .inr (.inl ()) => point + AdjoinRoot.root q ^ (clockTail.length + k + 1)
        | .inr (.inr c) => AdjoinRoot.root q * point +
          wrappedDeBruijnShift (polyOfBits (clockTail ++ [true])) q k c) := by
    simp only [args, input, wrappedDeBruijnCompiledAffineInput, wrappedDeBruijnAffineInput,
      List.map_ofFn]
    rw [List.getD_append _ _ _ _ (by simpa only [List.length_ofFn] using j.isLt),
      List.getD_ofFn, Function.comp_apply]
    exact congrArg f
      (mk_polyOfBits_wrappedDeBruijnAffineSlot_address clockTail input.modulusTail k j _)
  have htranslate : args true 1 = f (embed vertex) := by
    have h := hquery true (wrappedDeBruijnQueryIndex (.inr (.inl ())))
    dsimp only at h
    rw [Equiv.symm_apply_apply, mk_polyOfBits_taggedVertex g hg w i true] at h
    let _ : CharP (AdjoinRoot q) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot q)).injective 2
    simpa [wrappedDeBruijnQueryIndex_translate, embed, vertex, add_assoc,
      CharTwo.add_self_eq_zero] using h
  refine ⟨?_, ?_⟩
  · rw [hslice]
    simp only [ite_true]
    exact (eval_polynomialOfTerms_alphabetMembershipTerms input.modulusTail alphabet 1
      (args true)).trans (by rw [htranslate])
  · intro hdistinct colors hcolors
    rw [hslice]
    simp only [Bool.false_eq_true, ite_false]
    refine eval_wrappedDeBruijnVertexTerms g hg input.modulusTail alphabet w i accepts colors
      (args false) hdistinct ?_
    intro j
    refine Eq.trans ?_ (hcolors j)
    have hvertex : AdjoinRoot.mk q (polyOfBits (packed ++ [false])) = embed vertex := by
      simpa only [Bool.false_eq_true, ite_false, add_zero] using
        mk_polyOfBits_taggedVertex g hg (q := q) w i false
    have hself := hquery false (wrappedDeBruijnQueryIndex (.inl ()))
    dsimp only at hself
    rw [Equiv.symm_apply_apply, hvertex] at hself
    have hsuccessor (edge : ZMod 2) :
        args false (wrappedDeBruijnQueryIndex (.inr (.inr
          (wrappedDeBruijnShiftIndex g w i edge)))).val =
          f (embed (wrappedDeBruijnSuccessor edge vertex)) := by
      have h := hquery false (wrappedDeBruijnQueryIndex (.inr (.inr
        (wrappedDeBruijnShiftIndex g w i edge))))
      dsimp only at h
      rw [Equiv.symm_apply_apply, hvertex] at h
      exact h.trans (congrArg f (wrappedDeBruijnEmbedding_step g hg w i edge).symm)
    fin_cases j
    · exact hself
    · exact hsuccessor 0
    · exact hsuccessor 1

/-- For a full-order clock and distinct decoded alphabet symbols, the compiled constraint
vanishes on every root word exactly when the labeling agrees on the original vertices with
a valid coloring. This is the equation-checking step of [BenSassonSudan2008], §5.2,
pp. 582–583, following (5.5), with an explicit alphabet and the verifier's eighteen slots.
The labeling is an arbitrary field function. -/
theorem eval_wrappedDeBruijnCompiledAffineInput_roots_eq_zero_iff {clockTail : List Bool}
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))]
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (clockTail ++ [true]))) =
      AdjoinRoot.root (polyOfBits (clockTail ++ [true])))
    (horder : orderOf g + 1 = 2 ^ clockTail.length) {k : ℕ}
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k (orderOf g) alphabet accepts
      labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
      clockTail k (orderOf g) alphabet accepts labelingWidth quotientWidth⟩
    let B := modulusBasis input.modulusTail
    let symbol := fun j : Fin alphabet.length => fieldOfBits B (alphabet.getD j [])
    let V := WrappedDeBruijnVertex k (orderOf g)
    let payload := fun v : V => List.ofFn fun j => BitString.bitEquiv (v.1 j)
    let I : WrappedDeBruijnColoringInstance (Fin alphabet.length) :=
      ⟨k, orderOf g, fun v colors => accepts v.2.val (payload v) (fun j => (colors j).val) = true⟩
    let embed := wrappedDeBruijnEmbedding q g (k := k)
    Function.Injective symbol →
      ∀ f : AdjoinRoot q → AdjoinRoot q,
        let evaluate (word : List Bool) := compiledAffineEval input q B f word
        (∀ word ∈ input.roots, evaluate word = 0) ↔
          ∃ color : V → Fin alphabet.length,
            ∀ v, f (embed v) = symbol (color v) ∧ I.Valid color v := by
  classical
  intro input q hq B symbol V payload I embed hdistinct f evaluate
  let tagged := fun (v : V) (tag : Bool) =>
    wrappedDeBruijnVertexWord clockTail v.2.val (payload v) ++ [tag]
  have hmem (v : V) (tag : Bool) : tagged v tag ∈ input.roots :=
    taggedVertex_mem_enumList clockTail v.2.val v.1 tag
  have hvertex (v : V) :=
    eval_wrappedDeBruijnCompiledAffineInput_vertex g hg alphabet accepts labelingWidth
      quotientWidth v.1 v.2 f
  have hlocal (color : V → Fin alphabet.length) (hcolor : ∀ v, f (embed v) = symbol (color v))
      (v : V) : evaluate (tagged v false) = 0 ↔ I.Valid color v := by
    let colors := ![color v, color (wrappedDeBruijnSuccessor 0 v),
      color (wrappedDeBruijnSuccessor 1 v)]
    have hlabels (j : Fin 3) :
        f (embed (![v, wrappedDeBruijnSuccessor 0 v, wrappedDeBruijnSuccessor 1 v] j)) =
          symbol (colors j) := by
      fin_cases j
      · exact hcolor v
      · exact hcolor (wrappedDeBruijnSuccessor 0 v)
      · exact hcolor (wrappedDeBruijnSuccessor 1 v)
    have h : evaluate (tagged v false) =
        if accepts v.2.val (payload v) (fun j => (colors j).val) then 0 else 1 :=
      (hvertex v).2 hdistinct colors hlabels
    change _ ↔ accepts v.2.val (payload v) (fun j => (colors j).val) = true
    rw [h]
    split <;> simp_all
  constructor
  · intro hzero
    have hsymbols (v : V) : ∃ j : Fin alphabet.length, f (embed v) = symbol j := by
      have hm := (hvertex v).1.mp (hzero _ (hmem v true))
      obtain ⟨word, hm, heq⟩ := List.mem_map.mp hm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      exact ⟨⟨j, hj⟩, by
        simpa only [symbol, Fin.val_mk, List.getD_eq_getElem _ _ hj] using heq.symm⟩
    choose color hcolor using hsymbols
    exact ⟨color, fun v => ⟨hcolor v,
      (hlocal color hcolor v).mp (hzero _ (hmem v false))⟩⟩
  · rintro ⟨color, hcolor⟩ word hword
    have hdecode (w : List Bool) (hw : w ∈ input.roots) :
        fieldOfBits B w = AdjoinRoot.mk q (polyOfBits w) :=
      (wrappedDeBruijnAffineInput_rootWord clockTail k alphabet.length [] labelingWidth
        quotientWidth w hw).2
    have hd : {x | x ∈ input.roots.map (AdjoinRoot.mk q ∘ polyOfBits)} =
        Set.range embed ∪
          Set.range (fun v => embed v + AdjoinRoot.root q ^ (clockTail.length + k + 1)) :=
      (wrappedDeBruijnAffineInput_domain clockTail alphabet.length [] labelingWidth
        quotientWidth g (k := k) horder).2.2.2
    have hr : AdjoinRoot.mk q (polyOfBits word) ∈ Set.range embed ∪
        Set.range (fun v => embed v + AdjoinRoot.root q ^ (clockTail.length + k + 1)) := by
      rw [← hd]
      exact List.mem_map.mpr ⟨word, hword, rfl⟩
    have heq (v : V) (tag : Bool) (h : AdjoinRoot.mk q (polyOfBits (tagged v tag)) =
        AdjoinRoot.mk q (polyOfBits word)) : tagged v tag = word := by
      apply wrappedDeBruijnAffineInput_decodedRoots_injOn clockTail k alphabet.length []
        labelingWidth quotientWidth (hmem v tag) hword
      exact (hdecode _ (hmem v tag)).trans (h.trans (hdecode word hword).symm)
    rcases hr with ⟨v, hv⟩ | ⟨v, hv⟩
    · have ht : AdjoinRoot.mk q (polyOfBits (tagged v false)) = embed v := by
        simpa only [tagged, payload, embed, Bool.false_eq_true, ite_false, add_zero] using
          mk_polyOfBits_taggedVertex g hg (q := q) v.1 v.2 false
      rw [← heq v false (ht.trans hv)]
      exact (hlocal color (fun u => (hcolor u).1) v).mpr (hcolor v).2
    · have ht : AdjoinRoot.mk q (polyOfBits (tagged v true)) =
          embed v + AdjoinRoot.root q ^ (clockTail.length + k + 1) := by
        simpa only [tagged, payload, embed, ite_true] using
          mk_polyOfBits_taggedVertex g hg (q := q) v.1 v.2 true
      rw [← heq v true (ht.trans hv)]
      apply (hvertex v).1.mpr
      rw [(hcolor v).1]
      exact List.mem_map.mpr ⟨alphabet.getD (color v) [], List.getD_mem [] (color v).isLt, rfl⟩

/-- The compiled affine constraint from [BenSassonSudan2008], §5.2, p. 583, has a labeling
polynomial of degree below the number of original vertices that makes every root equation
vanish exactly when the wrapped coloring instance is satisfiable. The clock has full order
and the decoded alphabet symbols are distinct. -/
theorem exists_wrappedDeBruijnCompiledAffineInput_polynomial_iff {clockTail : List Bool}
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))]
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (clockTail ++ [true]))) =
      AdjoinRoot.root (polyOfBits (clockTail ++ [true])))
    (horder : orderOf g + 1 = 2 ^ clockTail.length) {k : ℕ}
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k (orderOf g) alphabet accepts
      labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
      clockTail k (orderOf g) alphabet accepts labelingWidth quotientWidth⟩
    let B := modulusBasis input.modulusTail
    let symbol := fun j : Fin alphabet.length => fieldOfBits B (alphabet.getD j [])
    let V := WrappedDeBruijnVertex k (orderOf g)
    let I : WrappedDeBruijnColoringInstance (Fin alphabet.length) :=
      ⟨k, orderOf g, fun v colors =>
        accepts v.2.val (List.ofFn fun j => BitString.bitEquiv (v.1 j))
          (fun j => (colors j).val) = true⟩
    let vanishes (f : AdjoinRoot q → AdjoinRoot q) :=
      ∀ word ∈ input.roots, compiledAffineEval input q B f word = 0
    Function.Injective symbol →
      ((∃ witness : (AdjoinRoot q)[X], witness.degree < Fintype.card V ∧ vanishes witness.eval) ↔
        I.Satisfiable) := by
  intro input q hq B symbol V I vanishes hdistinct
  have hwidth : clockTail.length + k + 2 < input.modulusTail.length :=
    (wrappedDeBruijnAffineInput_field clockTail k alphabet.length [] labelingWidth quotientWidth).2
  have hdeg : (polyOfBits (clockTail ++ [true])).natDegree + k < q.natDegree := by
    simpa only [q, natDegree_polyOfBits_append_true] using
      (Nat.le_add_right (clockTail.length + k) 2).trans_lt hwidth
  exact I.exists_polynomial_iff_satisfiable (wrappedDeBruijnEmbedding q g)
    (wrappedDeBruijnEmbedding_injective g hdeg) symbol vanishes
    (eval_wrappedDeBruijnCompiledAffineInput_roots_eq_zero_iff g hg horder alphabet accepts
      labelingWidth quotientWidth hdistinct)

/-- The compiled terms represent a typed constraint whose variables are the affine answer
slots followed by the address. The address degree is below the root count and each answer
degree is bounded by the alphabet length. -/
theorem exists_wrappedDeBruijnCompiledAffineInput_constraint (clockTail : List Bool)
    (k order : ℕ) (alphabet : List (List Bool))
    (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool) (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k order alphabet accepts
      labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
      clockTail k order alphabet accepts labelingWidth quotientWidth⟩
    let B := modulusBasis input.modulusTail
    ∃ constraint : MvPolynomial (Fin (input.slots.length + 1)) (AdjoinRoot q),
      polynomialOfTerms B input.terms = MvPolynomial.rename Fin.val constraint ∧
      constraint.degreeOf (Fin.last input.slots.length) ≤ input.roots.length - 1 ∧
      ∀ i : Fin input.slots.length, constraint.degreeOf i.castSucc ≤ alphabet.length := by
  intro input q hq B
  let p := polynomialOfTerms B input.terms
  have hslots : input.slots.length = 18 := List.length_ofFn
  have hdegree (j : ℕ) :
      p.degreeOf j ≤ if j = 18 then input.roots.length - 1
        else if j < 18 then alphabet.length else 0 :=
    degreeOf_wrappedDeBruijnConstraintTerms_le clockTail input.modulusTail order alphabet
      input.roots accepts j
  have hvars : ↑p.vars ⊆ Set.range (Fin.val : Fin (input.slots.length + 1) → ℕ) := by
    intro j hj
    have hjdegree : p.degreeOf j ≠ 0 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj
    have hjlt : j < input.slots.length + 1 := by
      by_contra! h
      have hgt : 18 < j := by omega
      exact hjdegree (Nat.eq_zero_of_le_zero (by
        simpa only [hgt.ne', not_lt_of_ge hgt.le, ite_false] using hdegree j))
    exact ⟨⟨j, hjlt⟩, rfl⟩
  obtain ⟨constraint, heq⟩ := p.exists_rename_eq_of_vars_subset_range _ Fin.val_injective hvars
  have htyped (i : Fin (input.slots.length + 1)) : p.degreeOf i.val = constraint.degreeOf i := by
    rw [← heq, MvPolynomial.degreeOf_rename_of_injective Fin.val_injective]
  refine ⟨constraint, heq.symm, ?_, ?_⟩
  · rw [← htyped]
    simpa only [Fin.val_last, hslots, ite_true] using hdegree 18
  · intro i
    have hi : i.val < 18 := hslots ▸ i.isLt
    rw [← htyped, Fin.val_castSucc]
    simpa only [hi.ne, hi, ite_false, ite_true] using hdegree i.val

/-- The two alphabet words `false` and `true` decode to `0` and `1` in the compiled field, so
they name distinct symbols whenever that field is a field. -/
theorem injective_wrappedDeBruijnCNFAlphabet {modulusTail : List Bool}
    [Fact (Irreducible (polyOfBits (modulusTail ++ [true])))] :
    Function.Injective fun j : Fin 2 =>
      fieldOfBits (modulusBasis modulusTail) (([[false], [true]]).getD j []) := by
  have hfalse : fieldOfBits (modulusBasis modulusTail) [false] = 0 := by
    rw [fieldOfBits_modulusBasis]
    cases modulusTail.length with
    | zero => simp [polyOfBits_nil, map_zero]
    | succ n =>
      rw [List.take_of_length_le (by simp : [false].length ≤ n + 1)]
      simp [polyOfBits_cons, polyOfBits_nil, BitString.bitEquiv_symm_false, map_zero]
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd (hfalse.symm.trans (hab.trans (fieldOfBits_modulusBasis_one _))) zero_ne_one
  · exact absurd ((fieldOfBits_modulusBasis_one _).symm.trans (hab.trans hfalse)) one_ne_zero
  · rfl

/-- Local clauses on the wrapped graph, read with alphabet symbol `0` as `false` and symbol `1`
as `true`, have a labeling polynomial of degree below the vertex count that makes every compiled
root equation vanish exactly when their CNF is satisfiable. The clock has full order. This is
the successor-supported case of [BenSassonSudan2008], Definition 5.7. It is not Theorem 5.8, and
routing an arbitrary CNF onto these clauses remains open (#8457). Polynomial-time preparation is
certified for the encoded callback `wrappedDeBruijnEncodedCNFAccepts`, which agrees with this
typed callback by `wrappedDeBruijnEncodedCNFAccepts_ofClause`, rather than directly for the
dependent `wrappedDeBruijnCNFAccepts`. -/
theorem exists_wrappedDeBruijnCNFCompiledAffineInput_polynomial_iff {clockTail : List Bool}
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))]
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (clockTail ++ [true]))) =
      AdjoinRoot.root (polyOfBits (clockTail ++ [true])))
    (horder : orderOf g + 1 = 2 ^ clockTail.length) {k : ℕ}
    (cls : List (WrappedDeBruijnClause k (orderOf g)))
    (labelingWidth quotientWidth : ℕ) :
    let alphabet : List (List Bool) := [[false], [true]]
    let accepts := wrappedDeBruijnCNFAccepts cls
    let input := wrappedDeBruijnCompiledAffineInput clockTail k (orderOf g) alphabet accepts
      labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
      clockTail k (orderOf g) alphabet accepts labelingWidth quotientWidth⟩
    let B := modulusBasis input.modulusTail
    let V := WrappedDeBruijnVertex k (orderOf g)
    let vanishes (f : AdjoinRoot q → AdjoinRoot q) :=
      ∀ word ∈ input.roots, compiledAffineEval input q B f word = 0
    (∃ witness : (AdjoinRoot q)[X], witness.degree < Fintype.card V ∧ vanishes witness.eval) ↔
      (wrappedDeBruijnCNFOfClauses cls).Satisfiable := by
  intro alphabet accepts input q hq B V vanishes
  have : Fact (Irreducible (polyOfBits (input.modulusTail ++ [true]))) := hq
  have hinj : Function.Injective fun j : Fin alphabet.length =>
      fieldOfBits B (alphabet.getD j []) := by
    simpa [B, alphabet] using
      injective_wrappedDeBruijnCNFAlphabet (modulusTail := input.modulusTail)
  exact (exists_wrappedDeBruijnCompiledAffineInput_polynomial_iff g hg horder alphabet accepts
      labelingWidth quotientWidth hinj).trans
    (satisfiable_wrappedDeBruijnCNFAccepts_iff cls)

/-- A successor-triple clause in the form the compiled callback reads.

The encoding is the framed tuple of the fields in this order. `anchorWord` is an unframed bit
list (`encBits`), least-significant bit first; its length is `width + 1`, one more than the
word width, and that length is not stored separately. `anchorLayer` is unary (`encUnary`).
`polarity` is indexed by `Fin 3` via `encPi encBool`. -/
structure WrappedDeBruijnEncodedClause where
  /-- Anchor bits, least-significant bit first. -/
  anchorWord : List Bool
  /-- Anchor layer, in unary. -/
  anchorLayer : ℕ
  /-- Satisfying color of slots 0, 1, and 2. -/
  polarity : Fin 3 → Bool

namespace WrappedDeBruijnEncodedClause

noncomputable section

/-- Delimit the unframed anchor bits, the unary layer, and the polarity table, in that order.
The anchor bits are `encBits`. The layer is `encUnary`. The polarity table is indexed by
`Fin 3` via `encPi encBool`. -/
enc_structure enc : WrappedDeBruijnEncodedClause where
  anchorWord : encBits, anchorLayer : encUnary, polarity : (encPi (Index := Fin 3) encBool)

end

end WrappedDeBruijnEncodedClause

/-- The encoded clause of a typed successor triple. The word is `k + 1` bits and the layer is
the vertex layer of a graph with `m + 1` layers. -/
@[expose]
def wrappedDeBruijnEncodedClauseOf {k m : ℕ} (cl : WrappedDeBruijnClause k m) :
    WrappedDeBruijnEncodedClause where
  anchorWord := List.ofFn fun j => BitString.bitEquiv (cl.anchor.1 j)
  anchorLayer := cl.anchor.2.val
  polarity := cl.polarity

/-- The anchor bits are the vertex word, least-significant bit first. -/
theorem wrappedDeBruijnEncodedClauseOf_anchorWord {k m : ℕ}
    (cl : WrappedDeBruijnClause k m) :
    (wrappedDeBruijnEncodedClauseOf cl).anchorWord =
      List.ofFn fun j => BitString.bitEquiv (cl.anchor.1 j) := rfl

/-- The anchor layer is the vertex layer. -/
@[simp] theorem wrappedDeBruijnEncodedClauseOf_anchorLayer {k m : ℕ}
    (cl : WrappedDeBruijnClause k m) :
    (wrappedDeBruijnEncodedClauseOf cl).anchorLayer = cl.anchor.2.val := rfl

/-- The polarity is copied unchanged. -/
@[simp] theorem wrappedDeBruijnEncodedClauseOf_polarity {k m : ℕ}
    (cl : WrappedDeBruijnClause k m) :
    (wrappedDeBruijnEncodedClauseOf cl).polarity = cl.polarity := rfl

/-- The anchor word of a typed clause has length `k + 1`, one more than the word width `k`. -/
@[simp] theorem length_wrappedDeBruijnEncodedClauseOf {k m : ℕ}
    (cl : WrappedDeBruijnClause k m) :
    (wrappedDeBruijnEncodedClauseOf cl).anchorWord.length = k + 1 := by
  rw [wrappedDeBruijnEncodedClauseOf_anchorWord, List.length_ofFn]

/-- The same bit check as `wrappedDeBruijnCNFAccepts`, on encoded clauses. `width` is the
parameter `k` and `depth` is the parameter `order`: a layer outside `0, …, depth` accepts, and a
clause whose anchor word has length other than `width + 1` is skipped. -/
@[expose]
def wrappedDeBruijnEncodedCNFAccepts (cls : List WrappedDeBruijnEncodedClause)
    (width depth layer : ℕ) (payload : List Bool) (colors : Fin 3 → ℕ) : Bool :=
  if layer < depth + 1 then
    cls.all fun cl =>
      decide (cl.anchorWord.length ≠ width + 1) ||
        wrappedDeBruijnBitClause layer payload colors cl.anchorWord cl.anchorLayer cl.polarity
  else
    true

/-- The encoded callback agrees with `wrappedDeBruijnCNFAccepts` on clauses produced by
`wrappedDeBruijnEncodedClauseOf`. `k` is the word width and `m` is the layer bound. -/
theorem wrappedDeBruijnEncodedCNFAccepts_ofClause {k m : ℕ}
    (cls : List (WrappedDeBruijnClause k m)) (layer : ℕ) (payload : List Bool)
    (colors : Fin 3 → ℕ) :
    wrappedDeBruijnEncodedCNFAccepts (cls.map wrappedDeBruijnEncodedClauseOf) k m layer payload
        colors =
      wrappedDeBruijnCNFAccepts cls layer payload colors := by
  unfold wrappedDeBruijnEncodedCNFAccepts wrappedDeBruijnCNFAccepts
  split_ifs with h
  · rw [List.all_map]
    apply congrArg (List.all cls)
    funext cl
    rw [Function.comp_apply, length_wrappedDeBruijnEncodedClauseOf,
      wrappedDeBruijnEncodedClauseOf]
    simp
  · rfl

attribute [local fun_prop]
  WrappedDeBruijnEncodedClause.enc_anchorWord_polyTime
  WrappedDeBruijnEncodedClause.enc_anchorLayer_polyTime
  WrappedDeBruijnEncodedClause.enc_polarity_polyTime
  ComputableInPolyTime.bool_or'

/-- The encoded callback is polynomial time in the clause list, the unary width, the unary
order, the unary layer, the payload, and the three unary color indices. The order is the layer
bound of the same callback. -/
theorem computableInPolyTime_wrappedDeBruijnEncodedCNFAccepts {I : Type} {enc : I ↪ List Bool}
    {cls : I → List WrappedDeBruijnEncodedClause} {width depth : I → ℕ}
    (hcls : ComputableInPolyTime cls enc (encList WrappedDeBruijnEncodedClause.enc))
    (hwidth : ComputableInPolyTime width enc encUnary)
    (hdepth : ComputableInPolyTime depth enc encUnary) :
    ComputableInPolyTime
      (fun (((a, layer), payload), colors) =>
        wrappedDeBruijnEncodedCNFAccepts (cls a) (width a) (depth a) layer payload colors)
      (encProd (encProd (encProd enc encUnary) encBits) (encPi encUnary)) encBool := by
  unfold wrappedDeBruijnEncodedCNFAccepts wrappedDeBruijnBitClause
  dsimp only
  polytime

/-- Preparing the compiled verifier for encoded successor-triple clauses on alphabet
`[[false], [true]]` is polynomial time. `k x` is the word width and `order x` is the layer bound
used by the callback. -/
theorem computableInPolyTime_wrappedDeBruijnCNFCompiledAffineInput {I : Type} {enc : I ↪ List Bool}
    {clockTail : I → List Bool} {k order labelingWidth quotientWidth : I → ℕ}
    {cls : I → List WrappedDeBruijnEncodedClause}
    (hclock : ComputableInPolyTime clockTail enc encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (horder : ComputableInPolyTime order enc encUnary)
    (hlabeling : ComputableInPolyTime labelingWidth enc encUnary)
    (hquotient : ComputableInPolyTime quotientWidth enc encUnary)
    (hcls : ComputableInPolyTime cls enc (encList WrappedDeBruijnEncodedClause.enc))
    (hbudget : PolyBounded (fun x => (enc x).length)
      fun x => 2 ^ ((clockTail x).length + k x + 2)) :
    ComputableInPolyTime (fun x => wrappedDeBruijnCompiledAffineInput (clockTail x) (k x)
      (order x) [[false], [true]]
      (fun layer payload colors =>
        wrappedDeBruijnEncodedCNFAccepts (cls x) (k x) (order x) layer payload colors)
      (labelingWidth x) (quotientWidth x)) enc BinaryAffineVerifierInput.enc :=
  computableInPolyTime_wrappedDeBruijnCompiledAffineInput hclock hk horder
    (ComputableInPolyTime.const (encOut := encList encBits) [[false], [true]])
    hlabeling hquotient hbudget
    (computableInPolyTime_wrappedDeBruijnEncodedCNFAccepts hcls hk horder)

end Cslib.PCP
