/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Unification
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fin.Tuple.Take

/-!
# Reading a term in prefix order

The input is a list of numbered symbols, each framed in binary. Given a
polynomial-time way to distinguish variables and read function arities, one
can enumerate all subterms and recover each list of immediate arguments.
The traversal in `nodes` presents the term graph of [DworkKanellakisMitchell1984],
§2.1 (pp. 37–38), starting from explicit terms. Each symbol in a prefix word
starts one subterm. To read that subterm from the word, a right-to-left scan
keeps a forest on a stack. A function symbol replaces its arguments by one tree
without duplicating any symbols.

## Main definitions

* `symbolTag` distinguishes variables from function symbols and records arity.
* `nodes` enumerates the subterms of both input terms, including repeats.

## Main results

* `nodes_spec` shows the list contains both roots and is closed under arguments.
* `computableInPolyTime_nodes` and `computableInPolyTime_children` bound the cost
  of constructing the subterm graph under the tag hypothesis.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984], §2.1.
-/

public section

open Cslib.TermRewriting FirstOrder FirstOrder.Language Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

namespace Cslib.Complexity.Unification

variable {L : Language.{0, _}} {α : Type}

/-- Zero for a variable, one plus the arity for a function symbol. -/
@[expose] def symbolTag : α ⊕ (Σ n, L.Functions n) → ℕ
  | .inl _ => 0
  | .inr ⟨n, _⟩ => n + 1

/-- Binary numbering used for each symbol before framing it in the traversal. -/
abbrev encSymbol (code : α ⊕ (Σ n, L.Functions n) ↪ ℕ) := code.trans encNat

variable (code : α ⊕ (Σ n, L.Functions n) ↪ ℕ)

-- The numbered traversal is exactly the list encoding of the symbols.
private theorem listEncode_polyTime :
    ComputableInPolyTime Term.listEncode (encTerm code) (encList (encSymbol code)) := by
  apply ComputableInPolyTime.of_eq
  intro t
  simp [encTerm, termCode, encSymbol, Cslib.Encoding.encList, List.flatMap_map,
    Function.comp_def]

/-- Read the first symbol of a term. -/
@[fun_prop]
theorem computableInPolyTime_root :
    ComputableInPolyTime root (encTerm code) (encSymbol code) := by
  have h : ComputableInPolyTime (encTerm code) (encTerm code) encBits := .of_eq fun _ => rfl
  refine (ComputableInPolyTime.undelimit.comp h).of_enc_eq fun t => ?_
  cases t <;> simp [encTerm, termCode, Term.listEncode, encSymbol, encBits,
    Cslib.Encoding.undelimit_delimit_append]

-- Operate on words, so no inverse to the numbering is needed. On an
-- underflow we return the empty stack, as in Mathlib's listDecode.
private def pushSymbol (x : α ⊕ (Σ n, L.Functions n))
    (s : List (List (α ⊕ (Σ n, L.Functions n)))) :=
  -- Truncated subtraction gives arity zero for both variables (tag 0) and constants (tag 1).
  let n := symbolTag x - 1
  -- Bound the unary count for take and drop by the stack length, even on underflow.
  let k := min s.length n
  if n ≤ s.length then (x :: (s.take k).flatten) :: s.drop k else []

private theorem decode_eq (xs : List (α ⊕ (Σ n, L.Functions n))) :
    (Term.listDecode xs).map Term.listEncode = xs.foldr pushSymbol [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, ← ih]
    rcases x with x | ⟨n, f⟩
    · simp [Term.listDecode, Term.listEncode, pushSymbol, symbolTag]
    · simp only [Term.listDecode, pushSymbol, symbolTag, Nat.add_sub_cancel, List.length_map]
      split
      next h =>
        rw [Nat.min_eq_right h]
        simp only [List.map_cons, Term.listEncode, ← List.map_drop, ← List.map_take,
          ← Fin.ofFn_take_get _ h, List.ofFn_eq_map, List.map_map, List.flatMap_def]
        rfl
      next => rfl

private theorem listEncode_eq (t : L.Term α) :
    t.listEncode = root t :: (children t).flatMap Term.listEncode := by
  cases t <;> simp [Term.listEncode, List.ofFn_eq_map, List.flatMap_map]

-- Visit each node, then its children from left to right, then the remaining trees.
-- Equal occurrences of a subterm name the same vertex.
private def visit : List (L.Term α) → List (L.Term α)
  | [] => []
  | t :: ts => t :: visit (children t ++ ts)
termination_by ts => (ts.flatMap Term.listEncode).length
decreasing_by
  rw [List.flatMap_cons, listEncode_eq t, List.cons_append, ← List.flatMap_append]
  exact Nat.lt_succ_self _

/-- One term per symbol of the equation, traversing the left side then the right. -/
def nodes (p : UnificationInstance L α) : List (L.Term α) := visit [p.lhs, p.rhs]

private theorem visit_spec (ts : List (L.Term α)) :
    ts ⊆ visit ts ∧ ∀ t ∈ visit ts, ∀ u ∈ children t, u ∈ visit ts := by
  induction ts using visit.induct with
  | case1 => simp [visit]
  | case2 t ts ih =>
    rw [visit]
    have sub := List.Subset.trans (List.subset_append_right _ _) ih.1
    refine ⟨List.cons_subset_cons _ sub,
      List.forall_mem_cons.mpr ⟨?_, ?_⟩⟩
    · exact fun u hu => List.mem_cons_of_mem _ (ih.1 (List.mem_append_left _ hu))
    · exact fun x hx u hu => List.mem_cons_of_mem _ (ih.2 x hx u hu)

/-- The node list contains both roots and is closed under immediate arguments. -/
theorem nodes_spec (p : UnificationInstance L α) :
    p.lhs ∈ nodes p ∧ p.rhs ∈ nodes p ∧
      ∀ t ∈ nodes p, ∀ u ∈ children t, u ∈ nodes p := by
  obtain ⟨h, closed⟩ := visit_spec [p.lhs, p.rhs]
  exact ⟨h (by simp), h (by simp), closed⟩

-- A machine can recover the same traversal from prefix words. Every symbol
-- starts a subterm. Decode each suffix and keep its first tree.
private def roots (xs : List (α ⊕ (Σ n, L.Functions n))) : List (L.Term α) :=
  (List.range xs.length).flatMap fun i => (Term.listDecode (xs.drop i)).take 1

private theorem visit_eq_roots (ts : List (L.Term α)) :
    visit ts = roots (ts.flatMap Term.listEncode) := by
  induction ts using visit.induct with
  | case1 => simp [roots, visit]
  | case2 t ts ih =>
    have hd := Term.listDecode_encode_list (t :: ts)
    rw [List.flatMap_cons, listEncode_eq t, List.cons_append, ← List.flatMap_append] at hd
    rw [visit, ih, List.flatMap_cons, listEncode_eq t, List.cons_append, ← List.flatMap_append]
    simp only [roots, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.drop_zero, List.flatMap_map, List.drop_succ_cons, hd]
    rfl

variable {code} (htag : ComputableInPolyTime symbolTag (encSymbol code) encNat)
include htag

private theorem decode_polyTime :
    ComputableInPolyTime Term.listDecode (encList (encSymbol code))
      (encList (encTerm code)) := by
  let enc := encSymbol code
  have h := foldlWith_of_bounded_growth (encA := enc) (encL := encList enc)
    (encB := encList (encList enc)) (par := id) (list := List.reverse)
    (step := fun _ s x => pushSymbol x s) id' (listReverse enc) (.const [])
    (by polytime [pushSymbol])
    (growth := fun xs => 4 * (encList enc xs).length + 3)
    (by growth_poly) (by
      intro xs s x hx
      have hlen := length_le_encList_of_mem enc (List.mem_reverse.mp hx)
      simp only [pushSymbol]
      split
      · -- The merged trees retain their symbol bits and need only one outer delimiter.
        let k := min s.length (symbolTag x - 1)
        have cut := congrArg (encList (encList enc)) (List.take_append_drop k s)
        rw [encList_append] at cut
        rw [← cut, List.length_append, Cslib.Encoding.length_encList (encList enc) (s.take k)]
        enc_len [k, length_encList enc, List.map_flatten, List.sum_flatten, List.map_map,
          Function.comp_def] at hlen ⊢
      · simp)
  refine h.of_enc_eq fun xs => ?_
  rw [← List.foldr_eq_foldl_reverse, ← decode_eq]
  simp [encTerm, termCode, enc, encSymbol, Cslib.Encoding.encList, List.flatMap_map,
    Function.comp_def]

/-- Read a list of immediate arguments by decoding the forest after the first symbol. -/
@[fun_prop]
theorem computableInPolyTime_children :
    ComputableInPolyTime children (encTerm code) (encList (encTerm code)) := by
  refine ((decode_polyTime htag).comp
    ((listTail _).comp (listEncode_polyTime code))).of_enc_eq fun t => ?_
  cases t with
  | var => rfl
  | @func n f ts =>
    simp only [Function.comp_apply, children_func, List.ofFn_eq_map, Term.listEncode,
      List.tail_cons]
    rw [← List.flatMap_map ts Term.listEncode, Term.listDecode_encode_list]

attribute [local fun_prop] listEncode_polyTime decode_polyTime

/-- Enumerating the nodes takes polynomial time in the original binary representation. -/
@[fun_prop]
theorem computableInPolyTime_nodes :
    ComputableInPolyTime nodes (encUnificationInstance L α code) (encList (encTerm code)) := by
  unfold nodes
  simp only [visit_eq_roots, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  polytime [roots]

/-- Recognize variable roots using just the tag of the first symbol. -/
@[fun_prop]
theorem computableInPolyTime_isVar :
    ComputableInPolyTime isVar (encTerm code) encBool := by
  have h := htag.comp (computableInPolyTime_root code)
  refine (binary_le' h (.const 0)).of_enc_eq fun t => ?_
  cases t <;> simp [symbolTag]

end Cslib.Complexity.Unification
