/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.FieldTheory.Finite.LinearizedPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.OfFn

/-!
# Polynomial-time evaluation of binary subspace polynomials

To evaluate a subspace polynomial from its generating vectors, keep the current
polynomial's values at the unused generators and at the requested points. Appending
a generator replaces each value `u` by `u * (u + c)`, where `c` is the current value
at that generator. Each round drops one generator from the state.

`subspaceEvalWords` evaluates at the supplied points in order. Its deterministic
multitape certificate charges for the multiplication table, the generator words
and the point words.

## Main definitions

* `Cslib.BinaryField.subspaceEvalStep`: one reduction step eliminating the head pivot word.
* `Cslib.BinaryField.subspaceEvalWords`: evaluate a binary subspace polynomial on coordinate words.

## Main results

* `Cslib.BinaryField.subspaceEvalWords_nil`, `Cslib.BinaryField.subspaceEvalWords_cons`,
  `Cslib.BinaryField.subspaceEvalWords_concat`: equational specifications.
* `Cslib.BinaryField.subspaceEvalStep_encoded`, `Cslib.BinaryField.subspaceEvalWords_of_basis`:
  algebraic agreement with `subspacePoly` in a binary basis.
* `Cslib.BinaryField.computableInPolyTime_subspaceEvalWords`: polynomial-time evaluation.
-/

public section

namespace Cslib.BinaryField

open Turing.MultiTapeTM

/-- One reduction step of subspace polynomial evaluation: take the head word as pivot and replace
each remaining word `u` by `u * (u + pivot)` using `table`. -/
@[expose] def subspaceEvalStep (table : List (List (List Bool))) (words : List (List Bool)) :
    List (List Bool) :=
  let pivot := words.headD []
  words.tail.map fun word => fieldMul table word (BitString.listXor table.length [word, pivot])

private theorem length_subspaceEvalStep (table : List (List (List Bool)))
    (words : List (List Bool)) : (subspaceEvalStep table words).length = words.length - 1 := by
  simp [subspaceEvalStep]

private theorem length_of_mem_subspaceEvalStep (table : List (List (List Bool)))
    {words : List (List Bool)} {word : List Bool} (hword : word ∈ subspaceEvalStep table words) :
    word.length = table.length := by
  simp only [subspaceEvalStep, List.mem_map] at hword
  obtain ⟨_, _, rfl⟩ := hword
  exact length_fieldMul _ _ _

/-- Evaluate the subspace polynomial of the supplied generators at the supplied points, in order.
All inputs and outputs are binary coordinate words, with multiplication supplied by `table`. -/
@[expose] def subspaceEvalWords (table : List (List (List Bool)))
    (vectors points : List (List Bool)) : List (List Bool) :=
  (subspaceEvalStep table)^[vectors.length] (vectors ++ points)

/-- With no generating vectors, subspace evaluation returns the points unchanged. -/
@[simp] theorem subspaceEvalWords_nil (table : List (List (List Bool)))
    (points : List (List Bool)) :
    subspaceEvalWords table [] points = points := rfl

/-- Prepending a generator applies one pivot step to the remaining generators and points. -/
theorem subspaceEvalWords_cons (table : List (List (List Bool))) (v : List Bool)
    (vs points : List (List Bool)) :
    let step := fun word => fieldMul table word (BitString.listXor table.length [word, v])
    subspaceEvalWords table (v :: vs) points =
      subspaceEvalWords table (vs.map step) (points.map step) := by
  simp only [subspaceEvalWords, List.length_cons, Function.iterate_succ_apply,
    subspaceEvalStep, List.cons_append, List.headD_cons, List.tail_cons, List.map_append,
    List.length_map]

/-- Appending a final generator applies one `subspaceEvalStep` to the evaluated generator and
points. -/
theorem subspaceEvalWords_concat (table : List (List (List Bool)))
    (vs : List (List Bool)) (v : List Bool) (points : List (List Bool)) :
    subspaceEvalWords table (vs ++ [v]) points =
      subspaceEvalStep table (subspaceEvalWords table vs (v :: points)) := by
  simp only [subspaceEvalWords, List.length_append, List.length_singleton,
    Function.iterate_succ_apply', List.append_assoc, List.singleton_append]

/-- Subspace evaluation returns one word per supplied point, even for arbitrary words. -/
theorem length_subspaceEvalWords (table : List (List (List Bool)))
    (vectors points : List (List Bool)) :
    (subspaceEvalWords table vectors points).length = points.length := by
  have h (rounds : ℕ) (words : List (List Bool)) :
      ((subspaceEvalStep table)^[rounds] words).length = words.length - rounds := by
    induction rounds with
    | zero => rfl
    | succ rounds ih =>
      rw [Function.iterate_succ_apply', length_subspaceEvalStep, ih]
      omega
  rw [subspaceEvalWords, h, List.length_append, Nat.add_sub_cancel_left]

/-- Each evaluation word is bounded by the table width and the original point-word bound.
The point-word bound covers the zero-generator case. -/
theorem length_le_of_mem_subspaceEvalWords (table : List (List (List Bool)))
    (vectors points : List (List Bool)) {width : ℕ} {word : List Bool}
    (hpoints : ∀ p ∈ points, p.length ≤ width)
    (hword : word ∈ subspaceEvalWords table vectors points) :
    word.length ≤ max table.length width := by
  unfold subspaceEvalWords at hword
  cases vectors with
  | nil => exact (hpoints word hword).trans (Nat.le_max_right _ _)
  | cons v vs =>
    rw [List.length_cons, Function.iterate_succ_apply'] at hword
    rw [length_of_mem_subspaceEvalStep table hword]
    exact Nat.le_max_left _ _

private theorem computableInPolyTime_subspaceEvalStep :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × List (List Bool) => subspaceEvalStep p.1 p.2)
      (encProd encTable (encList encBits)) (encList encBits) := by
  polytime [subspaceEvalStep]

open ComputableInPolyTime in
/-- Subspace polynomial evaluation is polynomial time uniformly in the supplied table and
the framed lists of generator words and point words. -/
theorem computableInPolyTime_subspaceEvalWords {α : Type} {encIn : α ↪ List Bool}
    {table : α → List (List (List Bool))} {vectors points : α → List (List Bool)}
    (htable : ComputableInPolyTime table encIn encTable)
    (hvectors : ComputableInPolyTime vectors encIn (encList encBits))
    (hpoints : ComputableInPolyTime points encIn (encList encBits)) :
    ComputableInPolyTime (fun x => subspaceEvalWords (table x) (vectors x) (points x))
      encIn (encList encBits) := by
  let initial := fun x => vectors x ++ points x
  have hinitial : ComputableInPolyTime initial encIn (encList encBits) :=
    listAppend' hvectors hpoints
  let size := fun x => (encList encBits (initial x)).length +
    (initial x).length * (2 * (table x).length + 1)
  refine (iterateWith_spec htable ((length_list encBits).comp hvectors) hinitial
    computableInPolyTime_subspaceEvalStep (fun x _ state =>
      state.length ≤ (initial x).length ∧ (encList encBits state).length ≤ size x)
    (fun x => ⟨le_rfl, Nat.le_add_right _ _⟩) ?_ (size := size) (by growth_poly)
    (fun _ _ _ _ h => h.2)).1
  intro x _ state _ hstate
  have hrows' : (subspaceEvalStep (table x) state).length ≤ (initial x).length := by
    simpa only [length_subspaceEvalStep] using
      (Nat.sub_le state.length 1).trans hstate.1
  refine ⟨hrows', ?_⟩
  have hwordSize : ∀ word ∈ subspaceEvalStep (table x) state, (encBits word).length ≤
      (table x).length := by
    intro word hword
    exact (length_of_mem_subspaceEvalStep (table x) hword).le
  have henc := length_encList_le encBits _ hwordSize
  exact henc.trans ((Nat.mul_le_mul_right _ hrows').trans (Nat.le_add_left _ _))

open Polynomial
open scoped Polynomial

/-- On encoded field values, `subspaceEvalStep` replaces each tail element `value` by
`value * (value + pivot)` where `pivot` is the head element (or `0` on the empty list). -/
theorem subspaceEvalStep_encoded {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {n : ℕ} {B : Module.Basis (Fin n) (ZMod 2) F} {table : List (List (List Bool))}
    (htable : IsMulTable B table) (values : List F) :
    let encode := fun x : F => List.ofFn (basisEquivBits B x)
    subspaceEvalStep table (values.map encode) =
      values.tail.map fun value => encode (value * (value + values.headD 0)) := by
  let encode := fun x : F => List.ofFn (basisEquivBits B x)
  change subspaceEvalStep table (values.map encode) = _
  cases values with
  | nil => rfl
  | cons pivot values =>
    simp only [subspaceEvalStep, List.map_cons, List.headD_cons, List.tail_cons, List.map_map]
    apply List.map_congr_left
    intro value _
    let out := fieldMul table (encode value)
      (BitString.listXor table.length [encode value, encode pivot])
    have hlen : out.length = n := (length_fieldMul _ _ _).trans htable.1
    have hdec : fieldOfBits B out = value * (value + pivot) := by
      simp only [out, fieldOfBits_fieldMul htable, htable.1, fieldOfBits_listXor, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, encode,
        fieldOfBits_ofFn_eq_basisEquivBits_symm, AddEquiv.symm_apply_apply]
    calc
      out = List.ofFn (BitString.ofList n out) := (BitString.ofFn_ofList hlen).symm
      _ = encode (fieldOfBits B out) := by
        have hbits := fieldOfBits_ofFn_eq_basisEquivBits_symm B (BitString.ofList n out)
        rw [BitString.ofFn_ofList hlen] at hbits
        simp only [encode, hbits, AddEquiv.apply_symm_apply]
      _ = _ := congrArg encode hdec

/-- In a binary basis with a correct multiplication table, the returned words encode the
values of `subspacePoly vectors` at the corresponding points. The generating family
may be linearly dependent. -/
theorem subspaceEvalWords_of_basis {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {n k : ℕ} {B : Module.Basis (Fin n) (ZMod 2) F} {table : List (List (List Bool))}
    (htable : IsMulTable B table) (vectors : Fin k → F) (points : List F) :
    let encode := fun x : F => List.ofFn (basisEquivBits B x)
    subspaceEvalWords table (List.ofFn (encode ∘ vectors)) (points.map encode) =
      points.map (encode ∘ (subspacePoly vectors).eval) := by
  let encode := fun x : F => List.ofFn (basisEquivBits B x)
  change subspaceEvalWords table (List.ofFn (encode ∘ vectors)) (points.map encode) = _
  unfold subspaceEvalWords
  simp only [List.length_ofFn]
  induction k generalizing points with
  | zero =>
    have hpoly : subspacePoly vectors = X := by simp [subspacePoly]
    simp [hpoly, encode]
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.append_assoc, Function.iterate_succ_apply']
    change subspaceEvalStep table ((subspaceEvalStep table)^[k]
      (List.ofFn (encode ∘ Fin.init vectors) ++ (vectors (Fin.last k) :: points).map encode)) = _
    rw [ih, ← List.map_map, subspaceEvalStep_encoded htable]
    have hpoly := subspacePoly_snoc (Fin.init vectors) (vectors (Fin.last k))
    rw [Fin.snoc_init_self] at hpoly
    simp only [List.map_cons, List.tail_cons, List.headD_cons, List.map_map]
    apply List.map_congr_left
    intro point _
    simp only [Function.comp_apply, hpoly, eval_mul, eval_comp, eval_add, eval_X, eval_C,
      CharTwo.sub_eq_add, (isLinearized_subspacePoly (Fin.init vectors)).eval_add]

end Cslib.BinaryField
