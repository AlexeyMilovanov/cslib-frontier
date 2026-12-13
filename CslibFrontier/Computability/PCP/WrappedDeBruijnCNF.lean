/-
Copyright (c) 2026 Erik Demaine, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.WrappedDeBruijnColoring
public import CslibFrontier.Logics.Propositional.CNF
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# CNF clauses on the wrapped de Bruijn graph

A clause that reads a vertex and its two successors is a coloring constraint in the shape of
[BenSassonSudan2008], Definition 5.7. Literal `i` is satisfied when the color at local slot `i`
equals the clause's polarity. The coloring instance is satisfiable exactly when the CNF of
those clauses is. The executable callback has the type consumed by
`wrappedDeBruijnCompiledAffineInput`: layer, payload, three alphabet indices. Alphabet index
`1` is the true bit and every other index is false.

The clause is a disjunction. It is not a wire, and it is not a gate that sets the vertex color
equal to a function of the two successor colors, as `wrappedDeBruijnWireGateInstance` does: a
disjunction does not determine that color. The compiled verifier reads the clause through the
callback, not through a gate table.

This is not [BenSassonSudan2008], Theorem 5.8 (#8457), and it is not [Dinur2007], Lemma 8.3
(#8457). An arbitrary CNF is not yet routed onto successor triples (#8457). The quasilinear
size bound is not proved (#8457), and no constant or logarithmic gap is claimed (#8457).
`computableInPolyTime_wrappedDeBruijnCNFCompiledAffineInput` supplies the polynomial-time
certificate for encoded clauses, with the instance supplying the width and the order.

## Main definitions

* `Cslib.PCP.WrappedDeBruijnClause`: one clause on a vertex and its two successors.
* `Cslib.PCP.wrappedDeBruijnCNFInstance`: the coloring instance of a list of such clauses.
* `Cslib.PCP.wrappedDeBruijnCNFOfClauses`: the same clauses as a CNF over vertices.
* `Cslib.PCP.wrappedDeBruijnBitClause`: compare one anchor word with a payload and three color
  indices.
* `Cslib.PCP.wrappedDeBruijnCNFAccepts`: the executable callback for the compiled verifier.

## Main results

* `Cslib.PCP.eval_wrappedDeBruijnCNFOfClauses_iff`: a Boolean coloring meets every local
  clause if and only if it satisfies the CNF.
* `Cslib.PCP.satisfiable_wrappedDeBruijnCNFInstance_iff`: the coloring instance and the CNF
  are satisfiable together.
* `Cslib.PCP.wrappedDeBruijnCNFAccepts_iff`: the callback agrees with the instance on a real
  vertex when alphabet index `1` is read as true.
* `Cslib.PCP.satisfiable_wrappedDeBruijnCNFAccepts_iff`: `Fin 2` colors, read the same way,
  satisfy the callback at every vertex exactly when the CNF is satisfiable.

## References

* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008],
  §5.2, Definition 5.7. Theorem 5.8 remains open (#8457).
* [I. Dinur, *The PCP Theorem by Gap Amplification*][Dinur2007], Lemma 8.3 remains open
  (#8457).
-/

public section

namespace Cslib.PCP

/-- A clause read on one vertex and its two successors. Literal `i` is satisfied when the
color at local slot `i` equals `polarity i`. -/
structure WrappedDeBruijnClause (k m : ℕ) where
  /-- The vertex whose own color is literal 0. -/
  anchor : WrappedDeBruijnVertex k m
  /-- The satisfying color of each local slot. -/
  polarity : Fin 3 → Bool

/-- The CNF whose clauses are the supplied local triples, in that order. Literal `0` reads the
anchor, literal `1` its zero successor, and literal `2` its one successor. -/
@[expose]
def wrappedDeBruijnCNFOfClauses {k m : ℕ} (cls : List (WrappedDeBruijnClause k m)) :
    Cslib.Logic.PL.CNF (WrappedDeBruijnVertex k m) :=
  cls.map fun cl =>
    [(cl.anchor, cl.polarity 0),
      (wrappedDeBruijnSuccessor 0 cl.anchor, cl.polarity 1),
      (wrappedDeBruijnSuccessor 1 cl.anchor, cl.polarity 2)]

/-- The wrapped coloring instance of the local clauses. `width` and `depth` are the word and
layer parameters of `WrappedDeBruijnVertex`. -/
abbrev wrappedDeBruijnCNFInstance {k m : ℕ} (cls : List (WrappedDeBruijnClause k m)) :
    WrappedDeBruijnColoringInstance Bool where
  width := k
  depth := m
  accepts v c := ∀ cl ∈ cls, cl.anchor = v → ∃ i, c i = cl.polarity i

private theorem localColor_apply {k m : ℕ} {α : Type*} (color : WrappedDeBruijnVertex k m → α)
    (v : WrappedDeBruijnVertex k m) (i : Fin 3) :
    (![color v, color (wrappedDeBruijnSuccessor 0 v),
        color (wrappedDeBruijnSuccessor 1 v)] i) =
      color (![v, wrappedDeBruijnSuccessor 0 v, wrappedDeBruijnSuccessor 1 v] i) := by
  fin_cases i <;> rfl

private theorem clause_eval_iff {k m : ℕ} (color : WrappedDeBruijnVertex k m → Bool)
    (cl : WrappedDeBruijnClause k m) :
    Cslib.Logic.PL.Clause.eval color
        [(cl.anchor, cl.polarity 0),
          (wrappedDeBruijnSuccessor 0 cl.anchor, cl.polarity 1),
          (wrappedDeBruijnSuccessor 1 cl.anchor, cl.polarity 2)] = true ↔
      ∃ i, color (![cl.anchor, wrappedDeBruijnSuccessor 0 cl.anchor,
        wrappedDeBruijnSuccessor 1 cl.anchor] i) = cl.polarity i := by
  open Cslib.Logic.PL in
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, he⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨0, he⟩
    · exact ⟨1, he⟩
    · exact ⟨2, he⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact ⟨(cl.anchor, cl.polarity 0), List.mem_cons_self, hi⟩
    · exact ⟨(wrappedDeBruijnSuccessor 0 cl.anchor, cl.polarity 1),
        List.mem_cons_of_mem _ List.mem_cons_self, hi⟩
    · exact ⟨(wrappedDeBruijnSuccessor 1 cl.anchor, cl.polarity 2),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hi⟩

/-- A Boolean coloring meets the local clause at every vertex if and only if it satisfies the
CNF of those clauses. -/
theorem eval_wrappedDeBruijnCNFOfClauses_iff {k m : ℕ}
    (cls : List (WrappedDeBruijnClause k m)) (color : WrappedDeBruijnVertex k m → Bool) :
    (∀ v, (wrappedDeBruijnCNFInstance cls).Valid color v) ↔
      (wrappedDeBruijnCNFOfClauses cls).eval color = true := by
  open Cslib.Logic.PL in
  unfold wrappedDeBruijnCNFOfClauses
  rw [CNF.eval_map_eq_true_iff]
  constructor
  · intro h cl hcl
    rw [clause_eval_iff]
    have hV := h cl.anchor
    simp only [WrappedDeBruijnColoringInstance.Valid, wrappedDeBruijnCNFInstance] at hV
    obtain ⟨i, hi⟩ := hV cl hcl rfl
    exact ⟨i, (localColor_apply color cl.anchor i).symm.trans hi⟩
  · intro h v
    simp only [WrappedDeBruijnColoringInstance.Valid, wrappedDeBruijnCNFInstance]
    intro cl hcl rfl
    obtain ⟨i, hi⟩ := (clause_eval_iff color cl).mp (h cl hcl)
    exact ⟨i, (localColor_apply color cl.anchor i).trans hi⟩

/-- A coloring satisfies every local clause if and only if it satisfies the CNF of those
clauses. This is the successor-supported case of de Bruijn coloring, not the reduction from
an arbitrary formula (#8457). -/
theorem satisfiable_wrappedDeBruijnCNFInstance_iff {k m : ℕ}
    (cls : List (WrappedDeBruijnClause k m)) :
    (wrappedDeBruijnCNFInstance cls).Satisfiable ↔
      (wrappedDeBruijnCNFOfClauses cls).Satisfiable := by
  simp only [WrappedDeBruijnColoringInstance.Satisfiable, Cslib.Logic.PL.CNF.Satisfiable]
  exact exists_congr (eval_wrappedDeBruijnCNFOfClauses_iff cls)

/-- A bit clause passes when its layer differs, its word differs from the payload, or color
index `1` meets one polarity. The word is raw bits, least-significant bit first, compared
only along `word.length`. A short payload is zero-padded by `getD _ false`, and bits past
`word.length` are ignored. -/
@[expose]
def wrappedDeBruijnBitClause (layer : ℕ) (payload : List Bool) (colors : Fin 3 → ℕ)
    (word : List Bool) (anchorLayer : ℕ) (polarity : Fin 3 → Bool) : Bool :=
  decide (anchorLayer ≠ layer) ||
    !((List.range word.length).all fun i => word.getD i false == payload.getD i false) ||
    ((decide (colors 0 = 1) == polarity 0) ||
      (decide (colors 1 = 1) == polarity 1) ||
      (decide (colors 2 = 1) == polarity 2))

/-- Executable clause check. A layer outside `0, …, m` accepts, because it is not a vertex.
Alphabet index `1` is true and every other index is false. Each anchor is compared as its
bit word. -/
@[expose]
def wrappedDeBruijnCNFAccepts {k m : ℕ} (cls : List (WrappedDeBruijnClause k m))
    (layer : ℕ) (payload : List Bool) (colors : Fin 3 → ℕ) : Bool :=
  if layer < m + 1 then
    cls.all fun cl =>
      wrappedDeBruijnBitClause layer payload colors
        (List.ofFn fun j => BitString.bitEquiv (cl.anchor.word j)) cl.anchor.layer.val cl.polarity
  else
    true

private theorem clauseOk_eq_exists {c pol : Fin 3 → Bool} :
    ((c 0 == pol 0) || (c 1 == pol 1) || (c 2 == pol 2)) = true ↔ ∃ i, c i = pol i := by
  revert c pol
  decide

private theorem payload_bit {k : ℕ} (w : Fin (k + 1) → ZMod 2) (j : Fin (k + 1)) :
    (List.ofFn fun i => BitString.bitEquiv (w i)).getD j.val false = BitString.bitEquiv (w j) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left j.isLt]
  simp

/-- On a real vertex the bit clause holds when the anchor differs or color index `1` meets a
polarity. -/
private theorem bitClause_eq_true_iff {k m : ℕ} (v : WrappedDeBruijnVertex k m)
    (colors : Fin 3 → ℕ) (cl : WrappedDeBruijnClause k m) :
    wrappedDeBruijnBitClause v.layer.val (List.ofFn fun j => BitString.bitEquiv (v.word j)) colors
        (List.ofFn fun j => BitString.bitEquiv (cl.anchor.word j)) cl.anchor.layer.val cl.polarity =
      true ↔
      cl.anchor ≠ v ∨
        ((decide (colors 0 = 1) == cl.polarity 0) ||
          (decide (colors 1 = 1) == cl.polarity 1) ||
          (decide (colors 2 = 1) == cl.polarity 2)) = true := by
  set wordEq := (List.range (k + 1)).all fun i =>
    (List.ofFn fun j => BitString.bitEquiv (cl.anchor.word j)).getD i false ==
      (List.ofFn fun j => BitString.bitEquiv (v.word j)).getD i false
    with hword
  have hwords : wordEq = true ↔ cl.anchor.word = v.word := by
    rw [hword, List.all_eq_true]
    constructor
    · intro hall
      funext j
      have hbit := hall j.val (List.mem_range.mpr j.isLt)
      rw [payload_bit, payload_bit, beq_iff_eq] at hbit
      exact BitString.bitEquiv.injective hbit
    · intro heq i hi
      have hlt := List.mem_range.mp hi
      rw [payload_bit cl.anchor.word ⟨i, hlt⟩, payload_bit v.word ⟨i, hlt⟩, beq_iff_eq, heq]
  have hneq : cl.anchor.layer.val ≠ v.layer.val ∨ wordEq ≠ true ↔ cl.anchor ≠ v := by
    simp only [ne_eq, WrappedDeBruijnVertex.ext_iff, not_and_or, Fin.ext_iff, hwords, or_comm]
  simp only [wrappedDeBruijnBitClause, List.length_ofFn, Bool.or_eq_true_iff, decide_eq_true_eq]
  rw [← hword, Bool.not_eq, hneq]

/-- On a real vertex, with the payload read least-significant bit first, the callback accepts
exactly when the coloring instance does. Index `1` is true and every other index is false. -/
theorem wrappedDeBruijnCNFAccepts_iff {k m : ℕ} (cls : List (WrappedDeBruijnClause k m))
    (v : WrappedDeBruijnVertex k m) (colors : Fin 3 → ℕ) :
    wrappedDeBruijnCNFAccepts cls v.layer.val (List.ofFn fun j => BitString.bitEquiv (v.word j))
        colors = true ↔
      (wrappedDeBruijnCNFInstance cls).accepts v (fun i => decide (colors i = 1)) := by
  have hlayer : v.layer.val < m + 1 := v.layer.isLt
  unfold wrappedDeBruijnCNFAccepts
  rw [ite_eq_left hlayer]
  simp only [List.all_eq_true]
  constructor
  · intro h cl hcl hanchor
    rcases (bitClause_eq_true_iff v colors cl).mp (h cl hcl) with hne | hok
    · exact absurd hanchor hne
    · exact clauseOk_eq_exists.mp hok
  · intro h cl hcl
    apply (bitClause_eq_true_iff v colors cl).mpr
    by_cases hanchor : cl.anchor = v
    · exact Or.inr (clauseOk_eq_exists.mpr (h cl hcl hanchor))
    · exact Or.inl hanchor

private theorem decide_eq_one_fin2 (a : Fin 2) : decide (a.val = 1) = decide (a = 1) := by
  fin_cases a <;> decide

private theorem decide_bool_as_fin2 (b : Bool) :
    decide ((if b = true then (1 : Fin 2) else 0).val = 1) = b := by
  cases b <;> decide

/-- Reading alphabet index `1` as true, a `Fin 2` coloring satisfies the executable callback at
every vertex if and only if the CNF of the clauses is satisfiable. -/
theorem satisfiable_wrappedDeBruijnCNFAccepts_iff {k m : ℕ}
    (cls : List (WrappedDeBruijnClause k m)) :
    (⟨k, m, fun v (colors : Fin 3 → Fin 2) =>
        wrappedDeBruijnCNFAccepts cls v.layer.val
          (List.ofFn fun j => BitString.bitEquiv (v.word j))
          (fun i => (colors i).val) = true⟩ :
        WrappedDeBruijnColoringInstance (Fin 2)).Satisfiable ↔
      (wrappedDeBruijnCNFOfClauses cls).Satisfiable := by
  rw [← satisfiable_wrappedDeBruijnCNFInstance_iff]
  simp only [WrappedDeBruijnColoringInstance.Satisfiable]
  constructor
  · rintro ⟨color, hcolor⟩
    refine ⟨fun v => decide (color v = 1), fun v => ?_⟩
    have hv := hcolor v
    simp only [WrappedDeBruijnColoringInstance.Valid] at hv ⊢
    rw [wrappedDeBruijnCNFAccepts_iff] at hv
    have hfun :
        (fun i => decide ((![color v, color (wrappedDeBruijnSuccessor 0 v),
            color (wrappedDeBruijnSuccessor 1 v)] i).val = 1)) =
          ![decide (color v = 1), decide (color (wrappedDeBruijnSuccessor 0 v) = 1),
            decide (color (wrappedDeBruijnSuccessor 1 v) = 1)] := by
      funext i
      rw [localColor_apply color v i, localColor_apply (fun u => decide (color u = 1)) v i]
      exact decide_eq_one_fin2 _
    rw [hfun] at hv
    exact hv
  · rintro ⟨b, hb⟩
    refine ⟨fun v => if b v then 1 else 0, fun v => ?_⟩
    have hv := hb v
    simp only [WrappedDeBruijnColoringInstance.Valid] at hv ⊢
    rw [wrappedDeBruijnCNFAccepts_iff]
    have hfun :
        (fun i => decide ((![if b v then (1 : Fin 2) else 0,
            if b (wrappedDeBruijnSuccessor 0 v) then 1 else 0,
            if b (wrappedDeBruijnSuccessor 1 v) then 1 else 0] i).val = 1)) =
          ![b v, b (wrappedDeBruijnSuccessor 0 v), b (wrappedDeBruijnSuccessor 1 v)] := by
      funext i
      rw [localColor_apply (fun u => if b u then (1 : Fin 2) else 0) v i, localColor_apply b v i]
      exact decide_bool_as_fin2 _
    rw [hfun]
    exact hv

end Cslib.PCP
