/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.BinaryTernaryConstraint
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases

/-!
# Tabulation of ternary coloring predicates

Enumerate the triples of alphabet indices in lexicographic order and retain those the supplied
Boolean predicate rejects. The output is the distinct list expected by the binary ternary
constraint compiler. Combining the local constraints across addresses remains under #8457.

## Main definitions

* `Cslib.PCP.rejectingTernaryTuples`: tabulate a Boolean predicate's rejecting triples.

## Main results

* `Cslib.PCP.mem_rejectingTernaryTuples`: the table contains exactly the in-range rejecting
  triples.
* `Cslib.PCP.nodup_rejectingTernaryTuples`: each triple occurs at most once.
* `Cslib.PCP.computableInPolyTime_rejectingTernaryTuples`: tabulation runs in polynomial
  time in the unary alphabet size and the input to the predicate.
* `Cslib.PCP.eval_ternaryPredicateTerms_rejectingTernaryTuples`: compiling the table
  recovers the predicate's rejection bit at every decoded tuple.
-/

public section

namespace Cslib.PCP

open BinaryField Turing.MultiTapeTM ComputableInPolyTime

/-- List the rejecting triples of indices below `count`, in lexicographic order. -/
@[expose] def rejectingTernaryTuples (count : ℕ) (accepts : (Fin 3 → ℕ) → Bool) :
    List (Fin 3 → ℕ) :=
  let r := List.range count
  ((r.product (r.product r)).map fun (a, b, c) => ![a, b, c]).filter fun t => !(accepts t)

/-- A triple occurs in the table exactly when all its indices are valid and its predicate
returns false. -/
theorem mem_rejectingTernaryTuples (count : ℕ) (accepts : (Fin 3 → ℕ) → Bool) (t : Fin 3 → ℕ) :
    t ∈ rejectingTernaryTuples count accepts ↔ (∀ i, t i < count) ∧ accepts t = false := by
  simp only [rejectingTernaryTuples, List.mem_filter, List.mem_map, Bool.not_eq_true_eq_eq_false]
  refine and_congr_left fun _ => ⟨?_, fun h => ⟨(t 0, t 1, t 2), ?_, ?_⟩⟩
  · rintro ⟨⟨a, b, c⟩, hmem, rfl⟩ i
    simp only [List.pair_mem_product, List.mem_range] at hmem
    fin_cases i <;> tauto
  · simp only [List.pair_mem_product, List.mem_range]
    exact ⟨h 0, h 1, h 2⟩
  · ext i
    fin_cases i <;> rfl

/-- The table includes each rejecting triple once. -/
theorem nodup_rejectingTernaryTuples (count : ℕ) (accepts : (Fin 3 → ℕ) → Bool) :
    (rejectingTernaryTuples count accepts).Nodup :=
  ((List.nodup_range.product (List.nodup_range.product List.nodup_range)).map fun _ _ h =>
    Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))).filter _

/-- Tabulation runs in polynomial time given the unary alphabet size and a polynomial-time
predicate on triples of unary indices. -/
@[fun_prop]
theorem computableInPolyTime_rejectingTernaryTuples {I : Type} {enc : I ↪ List Bool}
    {count : I → ℕ} {accepts : I → (Fin 3 → ℕ) → Bool}
    (hcount : ComputableInPolyTime count enc encUnary)
    (haccepts : ComputableInPolyTime (fun p : I × (Fin 3 → ℕ) => accepts p.1 p.2)
      (encProd enc (encPi encUnary)) encBool) :
    ComputableInPolyTime (fun a => rejectingTernaryTuples (count a) (accepts a)) enc
      (encList (encPi encUnary)) := by
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => (![p.1, p.2.1, p.2.2] : Fin 3 → ℕ))
      (encProd encUnary (encProd encUnary encUnary)) (encPi encUnary) :=
    pi fun i => by fin_cases i <;> polytime
  unfold rejectingTernaryTuples
  rw [show (fun (a, b, c) => (![a, b, c] : Fin 3 → ℕ)) =
      (fun p : ℕ × ℕ × ℕ => ![p.1, p.2.1, p.2.2]) from funext fun ⟨a, b, c⟩ => rfl]
  polytime [List.product]

/-- Compiling a tabulated predicate yields zero on accepted tuples and one on rejected tuples
of decoded alphabet symbols. -/
theorem eval_ternaryPredicateTerms_rejectingTernaryTuples (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (alphabet : List (List Bool))
    (slots : Fin 3 → ℕ) (accepts : (Fin 3 → ℕ) → Bool)
    (sample : Fin 3 → Fin alphabet.length) (x : ℕ → AdjoinRoot (polyOfBits (tail ++ [true])))
    (hdistinct : Function.Injective fun i : Fin alphabet.length =>
      fieldOfBits (modulusBasis tail) (alphabet.getD i []))
    (hx : ∀ i, x (slots i) = fieldOfBits (modulusBasis tail) (alphabet.getD (sample i) [])) :
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis tail)
      (ternaryPredicateTerms tail alphabet slots
        (rejectingTernaryTuples alphabet.length accepts))) =
      if accepts (fun i => (sample i).val) then 0 else 1 := by
  rw [eval_polynomialOfTerms_ternaryPredicateTerms tail alphabet slots _
    (nodup_rejectingTernaryTuples _ _) sample x hdistinct hx]
  have hin : ∀ i, (sample i).val < alphabet.length := fun i => (sample i).isLt
  simp only [mem_rejectingTernaryTuples, hin]
  cases accepts (fun i => (sample i).val) <;> rfl

end Cslib.PCP
