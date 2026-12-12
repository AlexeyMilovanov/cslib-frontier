/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.BinaryAlphabetConstraint
public import CslibFrontier.Computability.PCP.WrappedDeBruijnVertexTerms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.PolyTime.BinaryFieldAddressTerms
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Last
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Address interpolation for wrapped coloring constraints

The final bit of each root word selects the original vertex slice or the translated alphabet
slice. The original slice uses the remaining packed vertex, while the translated slice tests
alphabet membership in slot one. Address interpolation places both types in one term list with
the address variable in slot eighteen. This implements the assembly in [BenSassonSudan2008],
§5.2, pp. 582–583, equation (5.5), for supplied root words and a decoded alphabet.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnConstraintTerms` assembles the term list.

## Main results

* `Cslib.PCP.eval_wrappedDeBruijnConstraintTerms` recovers the corresponding polynomial on
  each supplied root ending in a tag bit, provided the decoded roots are distinct.
* `Cslib.PCP.degreeOf_wrappedDeBruijnConstraintTerms_le` bounds the answer and address degrees.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnConstraintTerms` certifies assembly on
  explicitly encoded roots and alphabet words with a polynomial-time predicate.
-/

public section

namespace Cslib.PCP

open BinaryField Polynomial Turing.MultiTapeTM ComputableInPolyTime

private def constraintSlices (clockTail modulusTail : List Bool) (order : ℕ)
    (alphabet roots : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool) :
    List (List PolynomialTerm) :=
  let alphabetTerms := alphabetMembershipTerms modulusTail alphabet 1
  roots.map fun word =>
    if word.getLastD false then alphabetTerms
    else wrappedDeBruijnVertexTerms clockTail modulusTail order alphabet word.dropLast accepts

/-- Interpolate the local constraint slices at the supplied root words. A final zero selects
the predicate at the packed vertex in the prefix, and a final one selects alphabet membership
in slot one. The address is read in slot eighteen. -/
def wrappedDeBruijnConstraintTerms (clockTail modulusTail : List Bool) (order : ℕ)
    (alphabet roots : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool) :
    List PolynomialTerm :=
  addressedTerms modulusTail roots 18
    (constraintSlices clockTail modulusTail order alphabet roots accepts)

/-- At a supplied root, the interpolated polynomial equals the slice selected by its final bit.
Both the roots and the alphabet use the ordered basis of the supplied modulus. -/
theorem eval_wrappedDeBruijnConstraintTerms (clockTail modulusTail : List Bool)
    [Fact (Irreducible (polyOfBits (modulusTail ++ [true])))]
    (order : ℕ) (alphabet roots : List (List Bool))
    (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (packed : List Bool) (translated : Bool) (hmem : packed ++ [translated] ∈ roots)
    (x : ℕ → AdjoinRoot (polyOfBits (modulusTail ++ [true])))
    (hdistinct : Function.Injective fun i : Fin roots.length =>
      fieldOfBits (modulusBasis modulusTail) (roots.getD i []))
    (hx : x 18 = fieldOfBits (modulusBasis modulusTail) (packed ++ [translated])) :
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis modulusTail)
      (wrappedDeBruijnConstraintTerms clockTail modulusTail order alphabet roots accepts)) =
      MvPolynomial.eval x (polynomialOfTerms (modulusBasis modulusTail)
        (if translated then alphabetMembershipTerms modulusTail alphabet 1
          else
            wrappedDeBruijnVertexTerms clockTail modulusTail order alphabet packed accepts)) := by
  obtain ⟨i, hi, hroot⟩ := List.getElem_of_mem hmem
  have hword : roots.getD i [] = packed ++ [translated] :=
    (List.getD_eq_getElem _ _ hi).trans hroot
  rw [wrappedDeBruijnConstraintTerms, eval_addressedTerms modulusTail roots 18 _
    ⟨i, hi⟩ x hdistinct (hword ▸ hx)]
  simp only [constraintSlices, List.getD_map_of_lt _ _ [] [] hi, hword,
    List.getLastD_append, List.getLastD_cons, List.getLastD_nil, List.dropLast_concat]

/-- The address degree is at most the number of roots minus one. Each answer degree is at most
the alphabet size, and variables beyond the address have degree zero. -/
theorem degreeOf_wrappedDeBruijnConstraintTerms_le (clockTail modulusTail : List Bool)
    [Fact (Irreducible (polyOfBits (modulusTail ++ [true])))]
    (order : ℕ) (alphabet roots : List (List Bool))
    (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool) (j : ℕ) :
    (polynomialOfTerms (modulusBasis modulusTail)
      (wrappedDeBruijnConstraintTerms clockTail modulusTail order alphabet roots accepts)).degreeOf
      j
      ≤ if j = 18 then roots.length - 1 else if j < 18 then alphabet.length else 0 := by
  have hbound (i : Fin roots.length) :
      (polynomialOfTerms (modulusBasis modulusTail)
        ((constraintSlices clockTail modulusTail order alphabet roots accepts).getD i [])).degreeOf
        j ≤ if j < 18 then alphabet.length else 0 := by
    simp only [constraintSlices, List.getD_map_of_lt _ _ [] [] i.isLt]
    by_cases htag : (roots.getD i []).getLastD false = true
    · rw [ite_eq_left htag]
      exact (degreeOf_alphabetMembershipTerms_le modulusTail alphabet 1 j).trans
        (by split_ifs <;> omega)
    · rw [ite_eq_right htag]
      exact (degreeOf_wrappedDeBruijnVertexTerms_le clockTail modulusTail order alphabet _ _
        j).trans (by split_ifs <;> omega)
  refine (degreeOf_addressedTerms_le modulusTail roots 18 _ j _ hbound).trans_eq ?_
  split_ifs <;> omega

/-- Assembly takes polynomial time in the supplied root list, alphabet, modulus words and unary
clock order, given a uniform polynomial-time callback on the unary layer and color indices and
the raw payload. The alphabet membership terms are constructed once for the entire root list. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnConstraintTerms {I : Type}
    {enc : I ↪ List Bool} {clockTail modulusTail : I → List Bool} {order : I → ℕ}
    {alphabet roots : I → List (List Bool)}
    {accepts : I → ℕ → List Bool → (Fin 3 → ℕ) → Bool}
    (hclock : ComputableInPolyTime clockTail enc encBits)
    (hmodulus : ComputableInPolyTime modulusTail enc encBits)
    (horder : ComputableInPolyTime order enc encUnary)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hroots : ComputableInPolyTime roots enc (encList encBits))
    (haccepts : ComputableInPolyTime
      (fun (((a, layer), payload), colors) => accepts a layer payload colors)
      (encProd (encProd (encProd enc encUnary) encBits) (encPi encUnary)) encBool) :
    ComputableInPolyTime (fun a => wrappedDeBruijnConstraintTerms (clockTail a) (modulusTail a)
      (order a) (alphabet a) (roots a) (accepts a)) enc (encList PolynomialTerm.enc) := by
  unfold wrappedDeBruijnConstraintTerms constraintSlices
  refine computableInPolyTime_addressedTerms hmodulus hroots (const 18) ?_
  let params := encProd enc (encList PolynomialTerm.enc)
  let input := encProd params encBits
  have ha := (fst enc (encList PolynomialTerm.enc)).comp (fst params encBits)
  have hw := snd params encBits
  have htag : ComputableInPolyTime (fun p => p.2.getLastD false) input encBool :=
    ((ComputableInDegree.bitsGetLast?.computableInPolyTime.comp hw).optionGetDWithInput
      (const false)).of_enc_eq fun w => by simp [List.getLastD_eq_getLast?]
  have hp : ComputableInPolyTime
      (fun (((p, layer), payload), colors) => accepts p.1.1 layer payload colors)
      (encProd (encProd (encProd input encUnary) encBits) (encPi encUnary)) encBool := by
    refine (haccepts.comp (by
      dsimp only [input, params]
      polytime : ComputableInPolyTime
        (fun (((((a, _), _), layer), payload), colors) => (((a, layer), payload), colors))
        (encProd (encProd (encProd input encUnary) encBits) (encPi encUnary))
        (encProd (encProd (encProd enc encUnary) encBits) (encPi encUnary)))).of_enc_eq ?_
    rintro ⟨⟨⟨⟨⟨a, _⟩, _⟩, _⟩, _⟩, _⟩
    rfl
  refine mapWith (encP := params)
    (par := fun a => (a, alphabetMembershipTerms (modulusTail a) (alphabet a) 1))
    (ComputableInPolyTime.ite htag
      ((snd enc (encList PolynomialTerm.enc)).comp (fst params encBits))
      (computableInPolyTime_wrappedDeBruijnVertexTerms
        (accepts := fun p => accepts p.1.1) (hclock.comp ha) (hmodulus.comp ha)
        (ComputableInDegree.bitsDropLast.computableInPolyTime.comp hw)
        (horder.comp ha) (halphabet.comp ha) hp)) ?_ hroots
  exact id'.prod (computableInPolyTime_alphabetMembershipTerms hmodulus halphabet (const 1))

end Cslib.PCP
