/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import Mathlib.ModelTheory.Graph
import Mathlib.Tactic.FinCases

/-! # Ordered model checking and full-tuple transducer tests -/

set_option linter.privateModule false

namespace CslibFrontierTests.OrderedModelChecking

open FirstOrder Language Structure Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered
open Turing Turing.MultiTapeTM Turing.CounterProgram

private inductive Relation : ℕ → Type
  | mark : Relation 1

private abbrev L : Language where
  Functions _ := Empty
  Relations := Relation

private instance : L.IsRelational := fun _ => inferInstance

private def vocabulary : Vocabulary L where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨1, Relation.mark⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := by rintro ⟨_, r⟩; cases r; rfl }

private def graphVocabulary : Vocabulary Language.graph where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨2, adj⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun ⟨_, .adj⟩ => rfl }

private instance : Fact (2 ≤ 2) := ⟨by decide⟩
private instance : Fact (2 ≤ 3) := ⟨by decide⟩

/-! ### Native ordered model checking -/

private def mixed : (language L).Sentence :=
  ((Relations.boundedFormula₁ (L := language L) (Sum.inl Relation.mark) (.var (.inr 0))).iff
      (Relations.boundedFormula₂ (L := language L) (Sum.inr NumericRelation.bit)
        (.var (.inr 0)) (one L)) ⊓
    (Relations.boundedFormula₂ (L := language L) (Sum.inr NumericRelation.le)
      (zero L) (.var (.inr 0))) ⊓
    (Relations.boundedFormula₂ (L := language L) (Sum.inr NumericRelation.le)
      (.var (.inr 0)) (max L))).all

private def markedMax : (language L).Sentence :=
  Relations.boundedFormula₁ (L := language L) (Sum.inl Relation.mark) (max L)

private def sizeTwo : (language L).Sentence :=
  ((zero L).equal (one L)).not ⊓ (one L).equal (max L)

private def highBit : (language L).Sentence :=
  Relations.boundedFormula₂ (L := language L) (Sum.inr NumericRelation.bit) (max L) (max L)

private def nested : (language L).Sentence :=
  ((Term.var (Sum.inr (0 : Fin 2)) : (language L).Term (Empty ⊕ Fin 2)).bdEqual
      (.var (.inr 1)) ⊓
    Relations.boundedFormula₂ (L := language L) (Sum.inr NumericRelation.le)
      (.var (.inr 1)) (max L)).ex.all

private def input3 : EncodedStructure := ⟨3, [ [false, false, true] ]⟩
private def input2 : EncodedStructure := ⟨2, [ [false, false] ]⟩

private lemma realize_mixed {a : EncodedStructure} [Fact (2 ≤ a.card)] :
    (letI := vocabulary.decode a; Fin a.card ⊨ mixed) ↔
      ∀ x : Fin a.card,
        ((vocabulary.table a ⟨1, Relation.mark⟩).getD (tupleIndex ![x]) false = true ↔
          x.val.testBit 1 = true) ∧ (0 : ℕ) ≤ x.val ∧ x.val ≤ a.card - 1 := by
  simp only [mixed, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_inf, BoundedFormula.realize_iff, and_assoc]
  rfl

/-- Quantified, constant, high-bit, and malformed-encoding model-checking boundaries. -/
example :
    input3 ∈ queryLanguage vocabulary mixed ∧
    input2 ∈ queryLanguage vocabulary mixed ∧
    ⟨3, [ [false, true, true] ]⟩ ∉ queryLanguage vocabulary mixed ∧
    input3 ∈ queryLanguage vocabulary markedMax ∧
    input2 ∈ queryLanguage vocabulary sizeTwo ∧
    input3 ∈ queryLanguage vocabulary nested ∧
    ⟨9, [List.replicate 9 false]⟩ ∉ queryLanguage vocabulary highBit ∧
    ⟨0, [ [] ]⟩ ∉ queryLanguage vocabulary mixed ∧
    ⟨1, [ [false] ]⟩ ∉ queryLanguage vocabulary mixed ∧
    ⟨3, []⟩ ∉ queryLanguage vocabulary nested ∧
    ⟨3, [ [false] ]⟩ ∉ queryLanguage vocabulary nested := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    notMem_queryLanguage_of_lt_two vocabulary (by decide) mixed,
    notMem_queryLanguage_of_lt_two vocabulary (by decide) mixed,
    fun h => absurd h.1 (by decide),
    fun h => absurd h.1 (by decide)⟩
  · let _ : Fact (2 ≤ input3.card) := ⟨by decide⟩
    refine ⟨by decide, by decide, ?_⟩
    rw [realize_mixed (a := input3)]
    intro x; fin_cases x <;> decide
  · let _ : Fact (2 ≤ input2.card) := ⟨by decide⟩
    refine ⟨by decide, by decide, ?_⟩
    rw [realize_mixed (a := input2)]
    intro x; fin_cases x <;> decide
  · rintro ⟨_, hn, h⟩
    let _ : Fact (2 ≤ (3 : ℕ)) := ⟨hn⟩
    have h₁ := (realize_mixed.mp h) (1 : Fin 3)
    exact (by decide : ¬((vocabulary.table ⟨3, [ [false, true, true] ]⟩ ⟨1, Relation.mark⟩).getD
      (tupleIndex ![(1 : Fin 3)]) false = true ↔ (1 : ℕ).testBit 1 = true)) h₁.1
  · refine ⟨by decide, by decide, ?_⟩
    change (vocabulary.table input3 ⟨1, Relation.mark⟩).getD (tupleIndex ![(2 : Fin 3)]) false =
      true
    decide
  · refine ⟨by decide, by decide, ?_⟩
    simp only [sizeTwo, Sentence.Realize, Formula.realize_inf, Formula.realize_not,
      Formula.realize_equal]
    change ¬(⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ ∧
      (⟨1, by decide⟩ : Fin 2) = ⟨1, by decide⟩
    decide
  · refine ⟨by decide, by decide, ?_⟩
    simp only [nested, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual]
    intro x
    refine ⟨x, ?_⟩
    change x = x ∧ x.val ≤ 2
    exact ⟨rfl, by have hx : x.val < 3 := x.isLt; lia⟩
  · rintro ⟨_, _, h⟩
    change (8 : ℕ).testBit 8 = true at h
    contradiction

private def forwardEdge : (language Language.graph).Sentence :=
  Relations.boundedFormula₂ (L := language Language.graph) (Sum.inl adj)
    (zero Language.graph) (max Language.graph)

private def backwardEdge : (language Language.graph).Sentence :=
  Relations.boundedFormula₂ (L := language Language.graph) (Sum.inl adj)
    (max Language.graph) (zero Language.graph)

private def directedEdge : EncodedStructure :=
  ⟨3, [ [false, false, false, false, false, false, true, false, false] ]⟩

/-- Table-index orientation (`(0, max)` at slot `6` vs `(max, 0)` at slot `2`), framed table
position `20`, and counter-program `Expr.bit`/`Expr.sub` evaluation. -/
example :
    directedEdge ∈ queryLanguage graphVocabulary forwardEdge ∧
    directedEdge ∉ queryLanguage graphVocabulary backwardEdge ∧
    (match ModelChecker.formulaCode graphVocabulary Empty.elim 3 forwardEdge 0 1 2 with
      | [.read e _ _ _] => e.eval [3]
      | _ => 0) = 20 ∧
    (Expr.bit (.const 8) (.const 3)).eval [] = 1 ∧
    (Expr.bit (.const 8) (.const 8)).eval [] = 0 ∧
    (Expr.sub (.const 0) (.const 1)).eval [] = 0 ∧
    (Expr.bit (.sub (.reg 0) (.const 1)) (.const 0)).eval [9] = 0 :=
  ⟨⟨by decide, by decide, rfl⟩,
    fun ⟨_, _, h⟩ => by change false = true at h; contradiction,
    by decide, by decide, by decide, rfl, by decide⟩

/-! ### Full-tuple and domain-interpretation transducers -/

private def nullaryLanguage : Language :=
  ⟨fun _ => Empty, fun | 0 => Unit | _ + 1 => Empty⟩

private instance : nullaryLanguage.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

private def nullaryVocabulary : Vocabulary nullaryLanguage where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨0, ()⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun | ⟨0, ()⟩ => rfl | ⟨_ + 1, s⟩ => s.elim }

private def emptyVocabulary : Vocabulary Language.empty where
  count := 0
  symbol :=
    { toFun := fun i => i.elim0
      invFun := fun s => s.2.elim
      left_inv := fun i => i.elim0
      right_inv := fun s => s.2.elim }

private def advInterp : FullTupleInterpretation L Language.graph 2 where
  rel
    | .adj =>
      let x0 : (language L).Term ((Fin 2 × Fin 2) ⊕ Fin 1) := .var (.inl (0, 0))
      let x1 : (language L).Term ((Fin 2 × Fin 2) ⊕ Fin 1) := .var (.inl (0, 1))
      let y0 : (language L).Term ((Fin 2 × Fin 2) ⊕ Fin 1) := .var (.inl (1, 0))
      let y1 : (language L).Term ((Fin 2 × Fin 2) ⊕ Fin 1) := .var (.inl (1, 1))
      let z : (language L).Term ((Fin 2 × Fin 2) ⊕ Fin 1) := .var (.inr 0)
      (Term.bdEqual (.var (.inl (0, 1))) (zero L)) ⊓
      (Term.bdEqual (.var (.inl (1, 0))) (zero L)) ⊓
      (Term.bdEqual (.var (.inl (1, 1))) (one L)) ⊓
      ((Relations.boundedFormula₁ (L := language L) (.inl Relation.mark) z) ⊓
        (z.bdEqual x0) ⊓
        (Relations.boundedFormula₂ (L := language L) (.inr NumericRelation.bit) z (zero L)) ⊓
        (Relations.boundedFormula₂ (L := language L) (.inr NumericRelation.le) y1 z) ⊓
        (x1.bdEqual (zero L)) ⊓ (y0.bdEqual (zero L))).ex

private def nonCancellingInterp : FullTupleInterpretation L Language.graph 2 where
  rel
    | .adj =>
      (Term.bdEqual (.var (.inl (0, 0))) (one L)) ⊓
      (Term.bdEqual (.var (.inl (0, 1))) (zero L)) ⊓
      (Term.bdEqual (.var (.inl (1, 0))) (zero L)) ⊓
      (Term.bdEqual (.var (.inl (1, 1))) (max L))

private def idInterp : FullTupleInterpretation L L 1 where
  rel
    | .mark => Relations.boundedFormula₁ (L := language L) (.inl Relation.mark) (.var (.inl (0, 0)))

private def nullaryInterp : FullTupleInterpretation L nullaryLanguage 1 where
  rel {r} R :=
    match r, R with
    | 0, () => Relations.boundedFormula₁ (L := language L) (.inl Relation.mark) (one L)

private def emptyTargetInterp : FullTupleInterpretation L Language.empty 1 where
  rel {_} R := R.elim

private def input3P : EncodedStructure := ⟨3, [ [false, true, false] ]⟩
private def input3Empty : EncodedStructure := ⟨3, [ [false, false, false] ]⟩
private def input2P : EncodedStructure := ⟨2, [ [false, true] ]⟩

private def targetSent : (language Language.graph).Sentence :=
  ((Relations.boundedFormula₂ (L := language Language.graph) (.inl adj)
      (.var (.inr 0)) (one Language.graph)) ⊓
    (Relations.boundedFormula₂ (L := language Language.graph) (.inr NumericRelation.bit)
      (max Language.graph) (.var (.inr 0)))).ex

private theorem realize_advInterp {a : EncodedStructure} [Fact (2 ≤ a.card)]
    (v : Fin 2 × Fin 2 → Fin a.card) :
    (letI := vocabulary.decode a; (advInterp.rel adj).Realize v) ↔
      ((v (0, 1) = ⟨0, by have : 2 ≤ a.card := Fact.out; lia⟩ ∧
        v (1, 0) = ⟨0, by have : 2 ≤ a.card := Fact.out; lia⟩) ∧
        v (1, 1) = ⟨1, by have : 2 ≤ a.card := Fact.out; lia⟩) ∧
      ∃ z : Fin a.card,
        (((((vocabulary.table a ⟨1, Relation.mark⟩).getD (tupleIndex ![z]) false = true ∧
          z = v (0, 0)) ∧
          z.val.testBit 0 = true) ∧
          v (1, 1) ≤ z) ∧
          v (0, 1) = ⟨0, by have : 2 ≤ a.card := Fact.out; lia⟩) ∧
          v (1, 0) = ⟨0, by have : 2 ≤ a.card := Fact.out; lia⟩ := by
  let _ := vocabulary.decode a
  simp only [advInterp, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual]
  rfl

private theorem table_advInterp_input3P (x0 x1 : Fin 9) :
    (graphVocabulary.table
      (advInterp.encodedMap vocabulary graphVocabulary input3P)
      ⟨2, adj⟩).getD (tupleIndex ![x0, x1]) false = true ↔
      x0 = 3 ∧ x1 = 1 := by
  refine (advInterp.table_encodedMap vocabulary graphVocabulary
    (a := input3P) (by decide) (by decide) adj ![x0, x1]).trans ?_
  let _ : Fact (2 ≤ input3P.card) := ⟨by decide⟩
  rw [realize_advInterp (a := input3P)]
  revert x0 x1
  decide

private theorem table_nonCancelling_input3P (x0 x1 : Fin 9) :
    (graphVocabulary.table
      (nonCancellingInterp.encodedMap vocabulary graphVocabulary input3P)
      ⟨2, adj⟩).getD (tupleIndex ![x0, x1]) false = true ↔
      x0 = 3 ∧ x1 = 2 := by
  refine (nonCancellingInterp.table_encodedMap vocabulary
    graphVocabulary (a := input3P) (by decide) (by decide) adj ![x0, x1]).trans ?_
  let _ : Fact (2 ≤ input3P.card) := ⟨by decide⟩
  let _ := vocabulary.decode input3P
  fin_cases x0 <;> fin_cases x1 <;>
    simp only [nonCancellingInterp, Formula.Realize, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual] <;>
    decide

/-- Output cardinality `9`, framed length `182`, and slot orientation guards (`12` vs `28` and
`21` vs `29, 55, 15`). -/
example :
    (advInterp.encodedMap vocabulary graphVocabulary input3P).card = 9 ∧
    (encStructure (advInterp.encodedMap vocabulary graphVocabulary input3P)).length = 182 ∧
    (graphVocabulary.table
      (advInterp.encodedMap vocabulary graphVocabulary input3P) ⟨2, adj⟩).getD 12 false = true ∧
    (graphVocabulary.table
      (advInterp.encodedMap vocabulary graphVocabulary input3P) ⟨2, adj⟩).getD 28 false = false ∧
    (graphVocabulary.table
      (nonCancellingInterp.encodedMap vocabulary graphVocabulary input3P) ⟨2, adj⟩).getD 21 false =
      true ∧
    (graphVocabulary.table
      (nonCancellingInterp.encodedMap vocabulary graphVocabulary input3P) ⟨2, adj⟩).getD 29 false =
      false ∧
    (graphVocabulary.table
      (nonCancellingInterp.encodedMap vocabulary graphVocabulary input3P) ⟨2, adj⟩).getD 55 false =
      false ∧
    (graphVocabulary.table
      (nonCancellingInterp.encodedMap vocabulary graphVocabulary input3P) ⟨2, adj⟩).getD 15 false =
      false := by
  have h12 : tupleIndex ![(3 : Fin 9), (1 : Fin 9)] = 12 := by decide
  have h28 : tupleIndex ![(1 : Fin 9), (3 : Fin 9)] = 28 := by decide
  have h21 : tupleIndex ![(3 : Fin 9), (2 : Fin 9)] = 21 := by decide
  have h29 : tupleIndex ![(2 : Fin 9), (3 : Fin 9)] = 29 := by decide
  have h55 : tupleIndex ![(1 : Fin 9), (6 : Fin 9)] = 55 := by decide
  have h15 : tupleIndex ![(6 : Fin 9), (1 : Fin 9)] = 15 := by decide
  refine ⟨advInterp.card_encodedMap vocabulary graphVocabulary (by decide) (by decide),
    by
      rw [advInterp.length_encStructure_encodedMap vocabulary graphVocabulary
        (by decide) (by decide)]
      decide,
    by
      rw [← h12]
      exact (table_advInterp_input3P 3 1).mpr ⟨rfl, rfl⟩,
    by
      rw [← h28, Bool.eq_false_iff]
      intro h
      have := (table_advInterp_input3P 1 3).mp h
      revert this
      decide,
    by
      rw [← h21]
      exact (table_nonCancelling_input3P 3 2).mpr ⟨rfl, rfl⟩,
    by
      rw [← h29, Bool.eq_false_iff]
      intro h
      have := (table_nonCancelling_input3P 2 3).mp h
      revert this
      decide,
    by
      rw [← h55, Bool.eq_false_iff]
      intro h
      have := (table_nonCancelling_input3P 1 6).mp h
      revert this
      decide,
    by
      rw [← h15, Bool.eq_false_iff]
      intro h
      have := (table_nonCancelling_input3P 6 1).mp h
      revert this
      decide⟩

/-- Pulled-back sentence accepts `input3P`. -/
example : input3P ∈ Ordered.queryLanguage vocabulary (advInterp.onSentence targetSent) := by
  have h12 : tupleIndex ![(3 : Fin 9), (1 : Fin 9)] = 12 := by decide
  rw [← advInterp.mem_queryLanguage_encodedMap_iff vocabulary
    graphVocabulary (by decide) targetSent]
  have hwf : graphVocabulary.WellFormed
      (advInterp.encodedMap vocabulary graphVocabulary input3P) :=
    (advInterp.wellFormed_encodedMap_iff vocabulary graphVocabulary).mpr ⟨by decide, by decide⟩
  have hcard : (advInterp.encodedMap vocabulary graphVocabulary input3P).card = 9 :=
    advInterp.card_encodedMap vocabulary graphVocabulary (by decide) (by decide)
  refine ⟨hwf, by lia, ?_⟩
  let _ : Fact (2 ≤ (advInterp.encodedMap vocabulary graphVocabulary input3P).card) := ⟨by lia⟩
  let _ := graphVocabulary.decode (advInterp.encodedMap vocabulary graphVocabulary input3P)
  simp only [targetSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf]
  refine ⟨⟨3, by lia⟩, ?_, ?_⟩
  · have hrel : (graphVocabulary.table
        (advInterp.encodedMap vocabulary graphVocabulary input3P) ⟨2, adj⟩).getD 12 false =
        true := by
      rw [← h12]
      exact (table_advInterp_input3P 3 1).mpr ⟨rfl, rfl⟩
    change (graphVocabulary.table
        (advInterp.encodedMap vocabulary graphVocabulary input3P)
        ⟨2, adj⟩).getD (3 + (advInterp.encodedMap vocabulary graphVocabulary input3P).card *
        (1 + (advInterp.encodedMap vocabulary graphVocabulary input3P).card * 0)) false = true
    simpa [hcard] using hrel
  · change ((advInterp.encodedMap vocabulary graphVocabulary input3P).card - 1).testBit 3 = true
    rw [hcard]
    decide

/-- Pulled-back sentence rejects `input3Empty`. -/
example : input3Empty ∉ Ordered.queryLanguage vocabulary (advInterp.onSentence targetSent) := by
  rintro ⟨_, _, hsat⟩
  let _ : Fact (2 ≤ input3Empty.card) := ⟨by decide⟩
  let _ := vocabulary.decode input3Empty
  change Fin input3Empty.card ⊨ advInterp.onSentence targetSent at hsat
  rw [advInterp.realize_onSentence (by decide) targetSent] at hsat
  let _ := advInterp.inputStructure (n := input3Empty.card)
  let _ : Fact (2 ≤ input3Empty.card ^ 2) := ⟨by decide⟩
  change Fin (input3Empty.card ^ 2) ⊨ targetSent at hsat
  simp only [targetSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf] at hsat
  obtain ⟨u, hu, -⟩ := hsat
  have hu' : (letI := vocabulary.decode input3Empty;
      (advInterp.rel adj).Realize
        (fun p : Fin 2 × Fin 2 =>
          (lexEquiv (n := input3Empty.card) (k := 2)).symm (![u, (1 : Fin 9)] p.1) p.2)) := hu
  clear hu
  rw [realize_advInterp (a := input3Empty)] at hu'
  revert u hu'
  decide

private def markedInterp : DomainInterpretation L L 1 where
  domain := Relations.formula₁ (L := language L) (.inl Relation.mark) (.var 0)
  rel
    | .mark => Relations.boundedFormula₁ (L := language L) (.inl Relation.mark) (.var (.inl (0, 0)))

/-- Size-`2` boundary, dimension-`1` identity, nullary/empty targets, small-domain `markedInterp`,
and malformed-input rejection. -/
example (x0 : Fin 3) (x : Fin 0 → Fin (input3P.card ^ 1)) :
    (advInterp.encodedMap vocabulary graphVocabulary input2P).card = 4 ∧
    ((vocabulary.table (idInterp.encodedMap vocabulary vocabulary input3P)
      ⟨1, Relation.mark⟩).getD (tupleIndex ![x0]) false = true ↔ x0 = 1) ∧
    (nullaryVocabulary.table (nullaryInterp.encodedMap vocabulary nullaryVocabulary input3P)
      ⟨0, ()⟩).getD (tupleIndex x) false = true ∧
    emptyTargetInterp.encodedMap vocabulary emptyVocabulary input3P = ⟨3, []⟩ ∧
    ¬emptyVocabulary.WellFormed
      (emptyTargetInterp.encodedMap vocabulary emptyVocabulary ⟨0, [ [] ]⟩) ∧
    ¬emptyVocabulary.WellFormed
      (emptyTargetInterp.encodedMap vocabulary emptyVocabulary ⟨1, [ [false] ]⟩) ∧
    ¬graphVocabulary.WellFormed (advInterp.encodedMap vocabulary graphVocabulary ⟨3, []⟩) ∧
    ¬graphVocabulary.WellFormed
      (advInterp.encodedMap vocabulary graphVocabulary ⟨3, [ [false, true, false], [] ]⟩) ∧
    ¬graphVocabulary.WellFormed
      (advInterp.encodedMap vocabulary graphVocabulary ⟨3, [ [false] ]⟩) ∧
    vocabulary.WellFormed (markedInterp.encodedMap vocabulary vocabulary input3P) ∧
    ¬vocabulary.WellFormed (markedInterp.encodedMap vocabulary vocabulary ⟨1, [ [true] ]⟩) := by
  refine ⟨advInterp.card_encodedMap vocabulary graphVocabulary (by decide) (by decide),
    ?_, ?_,
    by
      rw [emptyTargetInterp.encodedMap_of_admissible vocabulary emptyVocabulary
        (by decide) (by decide)]
      decide,
    by rw [emptyTargetInterp.wellFormed_encodedMap_iff]; decide,
    by rw [emptyTargetInterp.wellFormed_encodedMap_iff]; decide,
    by rw [advInterp.wellFormed_encodedMap_iff]; decide,
    by rw [advInterp.wellFormed_encodedMap_iff]; decide,
    by rw [advInterp.wellFormed_encodedMap_iff]; decide,
    (markedInterp.wellFormed_encodedMap_iff vocabulary vocabulary).mpr ⟨by decide, by decide⟩,
    by rw [markedInterp.wellFormed_encodedMap_iff]; decide⟩
  · refine (idInterp.table_encodedMap vocabulary vocabulary (a := input3P)
      (by decide) (by decide) Relation.mark ![x0]).trans ?_
    change (vocabulary.table input3P ⟨1, Relation.mark⟩).getD
        (tupleIndex ![(lexEquiv (n := 3) (k := 1)).symm x0 0]) false = true ↔ x0 = 1
    revert x0
    decide
  · rw [nullaryInterp.table_encodedMap vocabulary nullaryVocabulary (a := input3P)
      (by decide) (by decide) (r := 0) () x]
    change (vocabulary.table input3P ⟨1, Relation.mark⟩).getD (tupleIndex ![(1 : Fin 3)]) false =
      true
    decide

end CslibFrontierTests.OrderedModelChecking
