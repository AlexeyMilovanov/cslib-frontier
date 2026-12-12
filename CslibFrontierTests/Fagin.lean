/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (tests)

import CslibFrontier.Logics.FirstOrder.Encoding
import CslibFrontier.Logics.SecondOrder.Coloring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import CslibFrontier.Computability.Complexity.Fagin.Verifier
import CslibFrontier.Computability.Complexity.Fagin.Witness
import CslibFrontier.Computability.Complexity.Fagin.Converse

/-!
# Fagin's theorem, relational structure encodings, ESO witnesses, and NP characterization tests

Consolidated tests for structure encodings, materialized ESO witnesses, and Fagin's theorem.
-/

/-! ## Tests: encodings of finite relational structures -/
namespace CslibFrontierTests.FaginEncoding

open FirstOrder Language Structure CategoryTheory Cslib.Logic

/-- The vocabulary of graphs: the single binary symbol `adj`. -/
def graphVocabulary : Vocabulary Language.graph where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨2, adj⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun ⟨_, .adj⟩ => rfl }

@[simp]
theorem graphVocabulary_count : graphVocabulary.count = 1 :=
  rfl

@[simp]
theorem graphVocabulary_symbol (i : Fin graphVocabulary.count) :
    graphVocabulary.symbol i = ⟨2, adj⟩ :=
  rfl

/-- The language with a single nullary relation symbol. -/
def nullaryLanguage : Language :=
  ⟨fun _ => Empty, fun | 0 => Unit | _ + 1 => Empty⟩

instance : nullaryLanguage.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- The nullary symbol. -/
abbrev nullarySymbol : nullaryLanguage.Relations 0 := ()

/-- The vocabulary with the single nullary symbol. -/
def nullaryVocabulary : Vocabulary nullaryLanguage where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨0, ()⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun
        | ⟨0, ()⟩ => rfl
        | ⟨_ + 1, r⟩ => r.elim }

/-! ### Well-formedness -/

/-- The edge: two vertices, adjacent both ways, no loops. -/
def edge : EncodedStructure := ⟨2, [ [false, true, true, false] ]⟩

/-- Well-formedness and shape checks on `edge`, the empty graph, malformed inputs, and nullary
relations. -/
example :
    graphVocabulary.WellFormed edge ∧
    graphVocabulary.checkShape edge = true ∧
    graphVocabulary.WellFormed ⟨0, [ [] ]⟩ ∧
    ¬ graphVocabulary.WellFormed ⟨2, []⟩ ∧
    ¬ graphVocabulary.WellFormed ⟨2, [ [false, true, true, false], [] ]⟩ ∧
    ¬ graphVocabulary.WellFormed ⟨2, [ [false, true, true] ]⟩ ∧
    ¬ graphVocabulary.WellFormed ⟨0, []⟩ ∧
    nullaryVocabulary.WellFormed ⟨0, [ [true] ]⟩ ∧
    nullaryVocabulary.WellFormed ⟨3, [ [false] ]⟩ ∧
    ¬ nullaryVocabulary.WellFormed ⟨0, [ [] ]⟩ ∧
    ¬ nullaryVocabulary.WellFormed ⟨3, [ [false, false] ]⟩ := by
  decide +kernel

/-! ### Decoding -/

/-- The nullary relation holds in the decoded structure exactly when its bit is set, and malformed
inputs are never in a query language. -/
example (K : Set (Bundled Language.graph.Structure)) :
    (nullaryVocabulary.decode ⟨0, [ [true] ]⟩).RelMap nullarySymbol ![] ∧
    ¬ (nullaryVocabulary.decode ⟨3, [ [false] ]⟩).RelMap nullarySymbol ![] ∧
    ⟨2, [ [false, true, true] ]⟩ ∉ graphVocabulary.queryLanguage K :=
  ⟨by rw [Vocabulary.relMap_decode]; decide +kernel,
    by rw [Vocabulary.relMap_decode]; decide +kernel,
    fun h => absurd h.1 (by decide +kernel)⟩

/-- The edge decodes to the complete graph on two vertices. -/
theorem relMap_decode_edge (x y : Fin 2) :
    (graphVocabulary.decode edge).RelMap adj ![x, y] ↔ x ≠ y := by
  rw [Vocabulary.relMap_decode]
  fin_cases x <;> fin_cases y <;> decide +kernel

/-! ### Encoding -/

/-- Adjacency in the complete graph on two vertices. -/
theorem relMap_top_structure (x : Fin 2 → Fin 2) :
    (⊤ : SimpleGraph (Fin 2)).structure.RelMap adj x ↔ x 0 ≠ x 1 :=
  Iff.rfl

/-- The encoding of the complete graph on two vertices, numbered by itself, is the edge. -/
example : @Vocabulary.encode _ graphVocabulary (Fin 2) (⊤ : SimpleGraph (Fin 2)).structure 2
    (Equiv.refl _) = edge := by
  refine EncodedStructure.ext rfl
    (List.ext_getElem (by simp [Vocabulary.encode, edge]) fun i hi hi' => ?_)
  obtain rfl : i = 0 := by simpa [edge] using hi'
  simp only [Vocabulary.encode, List.getElem_ofFn, Vocabulary.relTable, graphVocabulary_symbol,
    Equiv.refl_symm, Equiv.coe_refl, Function.id_comp]
  refine List.ext_getElem (by simp [edge]) fun j hj hj' => ?_
  have hj4 : j < 4 := by simpa [edge] using hj'
  simp only [List.getElem_ofFn]
  interval_cases j <;> simp only [edge, relMap_top_structure, List.getElem_cons_zero,
    List.getElem_cons_succ, decide_eq_true_eq, decide_eq_false_iff_not] <;> decide +kernel +revert

/-- For a class closed under isomorphism, membership of an encoding is membership of the
structure: the encodings of the complete graph on two vertices along any numbering, and `edge`
itself, are in the query language of two-colorability, while `edge` is not one-colorable. -/
example (e : Fin 2 ≃ Fin 2) :
    ((letI := (⊤ : SimpleGraph (Fin 2)).structure; graphVocabulary.encode (Fin 2) e) ∈
      graphVocabulary.queryLanguage
        {M | ∃ f : M → Fin 2, ∀ x y, RelMap adj ![x, y] → f x ≠ f y}) ∧
    edge ∈ graphVocabulary.queryLanguage
      {M | ∃ f : M → Fin 2, ∀ x y, RelMap adj ![x, y] → f x ≠ f y} ∧
    edge ∉ graphVocabulary.queryLanguage
      {M | ∃ f : M → Fin 1, ∀ x y, RelMap adj ![x, y] → f x ≠ f y} := by
  refine ⟨?_,
    ⟨by decide +kernel, id, fun x y h => (relMap_decode_edge x y).1 h⟩,
    fun h => by
      obtain ⟨f, hf⟩ := h.2
      exact hf (0 : Fin 2) (1 : Fin 2) ((relMap_decode_edge 0 1).2 (by decide))
        (Subsingleton.elim _ _)⟩
  let _ := (⊤ : SimpleGraph (Fin 2)).structure
  rw [Vocabulary.mem_queryLanguage_encode (Cslib.Logic.ESO.Definable.colorable 2).isoClosed]
  exact ⟨id, fun x y h => h.ne⟩

end CslibFrontierTests.FaginEncoding

/-! ## Tests: existential second-order definable classes are in NP -/
namespace CslibFrontierTests.FaginNP

open FirstOrder Language Structure CategoryTheory Cslib.Logic Cslib.Logic.ESO Cslib.Complexity
open Turing.MultiTapeTM
open CslibFrontierTests.FaginEncoding

/-- The sentence `∃ U, ∀ x, U x` with one unary relation variable. -/
def allMarked : ESO.Sentence Language.graph :=
  ⟨Fin 1, fun _ => 1, ∀' (Relations.boundedFormula₁ (Sum.inr ⟨0, rfl⟩) &0)⟩

/-- Its layout: one block, degree one, so a certificate for an input of encoded length `N` has
`N` bits, the first `n` being the truth table of `U`. -/
def allMarkedLayout : allMarked.Layout where
  blocks := 1
  block := (Equiv.refl _).toEmbedding
  degree := 1
  arity_le _ := le_rfl

/-- The encoded length of the edge. -/
example : (encStructure edge).length = 14 := by decide +kernel

/-- The verifier accepts the edge with the all-ones certificate of the prescribed length. -/
example : ∃ w : List Bool, w.length = allMarkedLayout.polynomial.eval (encStructure edge).length ∧
    allMarkedLayout.verifier graphVocabulary (edge, w) = true :=
  ⟨List.replicate 14 true, by rw [Sentence.Layout.eval_polynomial]; decide, by decide +kernel⟩

/-- It rejects a certificate marking only the first vertex. -/
example :
    allMarkedLayout.verifier graphVocabulary (edge, true :: List.replicate 13 false) = false := by
  decide

/-- It rejects the malformed input with a short table, whatever the certificate. -/
example :
    allMarkedLayout.verifier graphVocabulary (⟨2, [ [true] ]⟩, List.replicate 14 true) = false := by
  decide

/-- The accepted certificates read as relations satisfying the first-order part. -/
example : (letI := graphVocabulary.decode edge; allMarked.Realize (Fin edge.card)) :=
  (allMarkedLayout.realize_iff_exists_certificate (v := graphVocabulary)
    (card_le_length_encStructure edge)
    (by decide +kernel)).2 ⟨List.replicate 14 true, by decide +kernel, by decide +kernel⟩

/-- The sentence holds in the empty structure, whose encoded length is two, with a certificate of
two unused bits. -/
example : ∃ w : List Bool,
    w.length = allMarkedLayout.polynomial.eval (encStructure ⟨0, [ [] ]⟩).length ∧
      allMarkedLayout.verifier graphVocabulary (⟨0, [ [] ]⟩, w) = true :=
  ⟨List.replicate 2 false, by rw [Sentence.Layout.eval_polynomial]; decide, by decide +kernel⟩

/-! ### Membership in NP -/

/-- The problem of `allMarked` is in `NP`. -/
example : graphVocabulary.queryLanguage
    {M : Bundled Language.graph.Structure | allMarked.Realize M} ∈ NP encStructure :=
  allMarked.queryLanguage_mem_NP graphVocabulary

/-- **Colorability is in NP**: the inputs encoding `n`-colorable finite directed graphs. -/
theorem colorable_mem_NP (n : ℕ) :
    graphVocabulary.queryLanguage
      {M | ∃ f : M → Fin n, ∀ x y, RelMap adj ![x, y] → f x ≠ f y} ∈ NP encStructure :=
  (Definable.colorable n).queryLanguage_mem_NP graphVocabulary

/-- **Colorability of simple graphs is in NP.** -/
theorem colorable_simpleGraph_mem_NP (n : ℕ) :
    graphVocabulary.queryLanguage {M | M ⊨ Theory.simpleGraph ∧
      ∃ f : M → Fin n, ∀ x y, RelMap adj ![x, y] → f x ≠ f y} ∈ NP encStructure :=
  (Definable.colorable_simpleGraph n).queryLanguage_mem_NP graphVocabulary

/-- The query language of three-colorability contains the encoding of every three-colorable
simple graph, along any numbering. -/
example {V : Type} (G : SimpleGraph V) (hG : G.Colorable 3) {m : ℕ} (e : V ≃ Fin m) :
    (letI := G.structure; graphVocabulary.encode V e) ∈ graphVocabulary.queryLanguage
      {M | M ⊨ Theory.simpleGraph ∧ ∃ f : M → Fin 3, ∀ x y, RelMap adj ![x, y] → f x ≠ f y} := by
  let _ := G.structure
  rw [Vocabulary.mem_queryLanguage_encode (Definable.colorable_simpleGraph 3).isoClosed]
  obtain ⟨C⟩ := hG
  exact ⟨inferInstance, C, fun x y h => C.valid h⟩

end CslibFrontierTests.FaginNP

/-! ## Tests for materialized existential relation witnesses -/
namespace CslibFrontierTests.FaginWitness

open FirstOrder Language Cslib.Logic Cslib.Logic.ESO
open CslibFrontierTests.FaginEncoding

/-- No input relation tables are present, so the universe size alone determines input length. -/
private def emptyVocabulary : Vocabulary Language.empty where
  count := 0
  symbol := Equiv.equivOfIsEmpty _ _

/-- Three witness variables, respectively unary, binary, and nullary. -/
private abbrev mixed : ESO.Sentence Language.empty :=
  ⟨Fin 3, ![1, 2, 0], ⊤⟩

/-- Block zero is unused; the three variables occupy blocks one, two, and three. -/
private def mixedLayout : mixed.Layout where
  blocks := 4
  block := ⟨Fin.succ, Fin.succ_injective 3⟩
  degree := 2
  arity_le i := by fin_cases i <;> decide

private abbrev mixedVocabulary :=
  varLanguage.vocabulary mixed.arity (Equiv.refl (Fin 3))

private abbrev expandedVocabulary := emptyVocabulary.sum mixedVocabulary

/-- At universe size two and input length five, the block width is twenty-five. The unary
relation contains zero, the binary relation contains only `(1, 0)`, and the nullary relation
is true. -/
private def certificate : List Bool :=
  (List.range 100).map fun j => decide (j = 25 ∨ j = 51 ∨ j = 75)

/-- The certificate has exactly the layout's prescribed length. -/
example : (encStructure ⟨2, []⟩).length = 5 ∧
    certificate.length = mixedLayout.polynomial.eval (encStructure ⟨2, []⟩).length := by
  rw [Sentence.Layout.eval_polynomial]
  decide +kernel

/-- Concrete materialization retains relation order and each declared arity. -/
example : mixedLayout.witnessInput (Equiv.refl _) (⟨2, []⟩, certificate) =
    ⟨2, [ [true, false], [false, true, false, false], [true] ]⟩ := by
  decide +kernel

example : expandedVocabulary.WellFormed
    (mixedLayout.witnessInput (Equiv.refl _) (⟨2, []⟩, certificate)) := by
  rw [Sentence.Layout.wellFormed_witnessInput_iff]
  decide +kernel

/-- The first tuple coordinate is the least significant radix digit: `(1, 0)` is true,
whereas `(0, 1)` is false. -/
example :
    (expandedVocabulary.decode
      (mixedLayout.witnessInput (Equiv.refl _) (⟨2, []⟩, certificate))).RelMap
      (Sum.inr ⟨1, rfl⟩) ![(1 : Fin 2), (0 : Fin 2)] ∧
    ¬ (expandedVocabulary.decode
      (mixedLayout.witnessInput (Equiv.refl _) (⟨2, []⟩, certificate))).RelMap
      (Sum.inr ⟨1, rfl⟩) ![(0 : Fin 2), (1 : Fin 2)] := by
  change _ = true ∧ ¬ _ = true
  decide +kernel

/-- The nullary relation is a single truth value, independent of any argument. -/
example : (expandedVocabulary.decode
    (mixedLayout.witnessInput (Equiv.refl _) (⟨2, []⟩, certificate))).RelMap
      (Sum.inr ⟨2, rfl⟩) ![] := by
  change _ = true
  decide +kernel

/-- Reordering the variable enumeration reorders tables while retaining their relation meanings. -/
example : mixedLayout.witnessInput (Equiv.swap (0 : Fin 3) 2) (⟨2, []⟩, certificate) =
    ⟨2, [ [true], [false, true, false, false], [true, false] ]⟩ := by
  decide +kernel

/-- Changing every bit of the unused block has no effect on the materialized relations. -/
example : mixedLayout.witnessInput (Equiv.refl _)
    (⟨2, []⟩, List.replicate 25 true ++ certificate.drop 25) =
    mixedLayout.witnessInput (Equiv.refl _) (⟨2, []⟩, certificate) := by
  decide +kernel

/-- A short word supplies false for absent positions, even though the tables retain full size. -/
example : mixedLayout.witnessInput (Equiv.refl _)
    (⟨2, []⟩, List.replicate 25 false ++ [true]) =
    ⟨2, [ [true, false], [false, false, false, false], [false] ]⟩ := by
  decide +kernel

/-- Additional bits outside all queried positions are ignored by the total materializer. -/
example : mixedLayout.witnessInput (Equiv.refl _) (⟨2, []⟩, certificate ++ [true, true]) =
    mixedLayout.witnessInput (Equiv.refl _) (⟨2, []⟩, certificate) := by
  decide +kernel

/-- In an empty universe, positive-arity tables are empty but a nullary table still has one bit.
The materializer itself is independent of the ordered query's separate `n ≥ 2` restriction. -/
example : mixedLayout.witnessInput (Equiv.refl _) (⟨0, []⟩, [false, false, false, true]) =
    ⟨0, [ [], [], [true] ]⟩ := by
  decide +kernel

/-- Existing source relations stay in front of the guessed tables. A missing certificate has
all-false witness relations. -/
example : mixedLayout.witnessInput (Equiv.refl _) (edge, []) =
    ⟨2, [ [false, true, true, false], [false, false], [false, false, false, false], [false] ]⟩ := by
  decide +kernel

private abbrev graphExpandedVocabulary := graphVocabulary.sum mixedVocabulary

/-- Source adjacency survives decoding the enlarged structure. -/
example :
    (graphExpandedVocabulary.decode (mixedLayout.witnessInput (Equiv.refl _) (edge, []))).RelMap
      (Sum.inl adj) ![(0 : Fin 2), (1 : Fin 2)] ∧
    ¬ (graphExpandedVocabulary.decode (mixedLayout.witnessInput (Equiv.refl _) (edge, []))).RelMap
      (Sum.inl adj) ![(0 : Fin 2), (0 : Fin 2)] := by
  change _ = true ∧ ¬ _ = true
  decide +kernel

/-- Appending witnesses cannot repair missing source tables, for any certificate. -/
example (w : List Bool) : ¬ graphExpandedVocabulary.WellFormed
    (mixedLayout.witnessInput (Equiv.refl _) (⟨2, []⟩, w)) := by
  rw [Sentence.Layout.wellFormed_witnessInput_iff]
  decide +kernel

/-- Extra source tables remain invalid. -/
example (w : List Bool) : ¬ graphExpandedVocabulary.WellFormed
    (mixedLayout.witnessInput (Equiv.refl _) (⟨2, [ [false, true, true, false], [] ]⟩, w)) := by
  rw [Sentence.Layout.wellFormed_witnessInput_iff]
  decide +kernel

/-- A source relation with the wrong number of entries remains invalid. -/
example (w : List Bool) : ¬ graphExpandedVocabulary.WellFormed
    (mixedLayout.witnessInput (Equiv.refl _) (⟨2, [ [false, true, true] ]⟩, w)) := by
  rw [Sentence.Layout.wellFormed_witnessInput_iff]
  decide +kernel

/-- Exact lengths include the frame around each materialized table. -/
example :
    (encStructure (mixedLayout.witnessInput (Equiv.refl _) (⟨2, []⟩, certificate))).length = 22 ∧
    (encStructure (mixedLayout.witnessInput (Equiv.refl _) (edge, []))).length = 31 := by
  decide +kernel

/-- A family with no relation variables needs no blocks. -/
private abbrev noWitness : ESO.Sentence Language.graph :=
  ⟨Fin 0, fun _ => 0, ⊤⟩

private def noWitnessLayout : noWitness.Layout where
  blocks := 0
  block := (Equiv.refl _).toEmbedding
  degree := 0
  arity_le _ := le_rfl

/-- The empty family neither reads the certificate nor adds relation tables. -/
example : noWitnessLayout.witnessInput (Equiv.refl _) (edge, [true, false]) = edge ∧
    noWitnessLayout.witnessInput (Equiv.refl _) (⟨2, []⟩, [true]) = ⟨2, []⟩ ∧
    noWitnessLayout.polynomial.eval 14 = 0 := by
  rw [Sentence.Layout.eval_polynomial]
  decide +kernel

end CslibFrontierTests.FaginWitness

/-! ## Tests: Fagin's theorem (`ESO.Definable K ↔ v.queryLanguage K ∈ NP encStructure`) -/
namespace CslibFrontierTests.Fagin

open FirstOrder Language Structure CategoryTheory Cslib.Logic Cslib.Logic.ESO Cslib.Complexity
open Turing.MultiTapeTM
open CslibFrontierTests.FaginEncoding CslibFrontierTests.FaginNP

/-! ### Length-checked verifiers -/

/-- `strictVerifier` accepts `edge` with a certificate of the prescribed length `14`. -/
example : strictVerifier encStructure allMarkedLayout.polynomial
    (allMarkedLayout.verifier graphVocabulary) (edge, List.replicate 14 true) = true := by
  rw [strictVerifier_eq_true_iff, Sentence.Layout.eval_polynomial]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- `strictVerifier` rejects a certificate that is too long (`15` bits instead of `14`), even when
all bits are `true`. -/
example : strictVerifier encStructure allMarkedLayout.polynomial
    (allMarkedLayout.verifier graphVocabulary) (edge, List.replicate 15 true) = false := by
  unfold strictVerifier
  rw [Sentence.Layout.eval_polynomial]
  decide +kernel

/-- `strictVerifier` rejects a certificate that is too short (`2` bits instead of `14`), even when
its prefix marks both vertices of `edge`. -/
example : strictVerifier encStructure allMarkedLayout.polynomial
    (allMarkedLayout.verifier graphVocabulary) (edge, [true, true]) = false := by
  unfold strictVerifier
  rw [Sentence.Layout.eval_polynomial]
  decide +kernel

/-! ### Small-domain and nullary-relation boundaries -/

/-- `cardEqSentence Language.graph 0` holds on `Fin 0` and fails on `Fin 1`. -/
example : (letI := graphVocabulary.decode ⟨0, [ [] ]⟩;
    (Fin 0) ⊨ FO.cardEqSentence Language.graph 0) :=
  letI := graphVocabulary.decode ⟨0, [ [] ]⟩
  (FO.realize_cardEqSentence 0).2 (by simp)

example : ¬ (letI := graphVocabulary.decode ⟨1, [ [false] ]⟩;
    (Fin 1) ⊨ FO.cardEqSentence Language.graph 0) := by
  let _ := graphVocabulary.decode ⟨1, [ [false] ]⟩
  rw [FO.realize_cardEqSentence]
  simp

/-- On the empty domain `Fin 0`, `nullarySymbolSentence` and `truthTableSentence` distinguish the
two nullary structures `⟨0, [[true]]⟩` and `⟨0, [[false]]⟩`. -/
example : (letI := nullaryVocabulary.decode ⟨0, [ [true] ]⟩;
    (Fin 0) ⊨ FO.truthTableSentence nullaryVocabulary.nullarySymbolSentence
      fun s => s ⟨0, by decide⟩ = true) := by
  classical
  let _ := nullaryVocabulary.decode ⟨0, [ [true] ]⟩
  rw [FO.realize_truthTableSentence, decide_eq_true_eq]
  exact (Vocabulary.relMap_decode (v := nullaryVocabulary) (a := ⟨0, [ [true] ]⟩)
    nullarySymbol _).2 (by decide +kernel)

example : ¬ (letI := nullaryVocabulary.decode ⟨0, [ [false] ]⟩;
    (Fin 0) ⊨ FO.truthTableSentence nullaryVocabulary.nullarySymbolSentence
      fun s => s ⟨0, by decide⟩ = true) := by
  classical
  let _ := nullaryVocabulary.decode ⟨0, [ [false] ]⟩
  rw [FO.realize_truthTableSentence, decide_eq_true_eq]
  exact mt (Vocabulary.relMap_decode (v := nullaryVocabulary) (a := ⟨0, [ [false] ]⟩)
    nullarySymbol _).1 (by decide +kernel)

/-! ### Guessed strict linear orders on arbitrary domains -/

/-- The usual strict order `<` on `ℕ`, as an interpretation of `orderLanguage`. -/
def natLt : ∀ _ : Unit, Set (Fin 2 → ℕ) := fun _ => {x | x 0 < x 1}

/-- The empty binary relation on `ℕ`, as an interpretation of `orderLanguage`. -/
def natEmpty : ∀ _ : Unit, Set (Fin 2 → ℕ) := fun _ => ∅

/-- On an infinite domain, where `realize_isStrictLinearOrderSentence` does not apply, the
unfolding lemma shows that the usual order `<` on `ℕ` satisfies `isStrictLinearOrderSentence`. -/
example : (letI := varLanguage.structure (arity := fun _ : Unit => 2) natLt;
    ℕ ⊨ isStrictLinearOrderSentence) :=
  (realize_isStrictLinearOrderSentence_iff_irrefl_trans_trichotomous natLt).2
    ⟨⟨fun a => lt_irrefl a, fun a _ c h => (lt_trans h.1 h.2 : a < c)⟩,
      fun a b => lt_trichotomy a b⟩

/-- The empty relation on `ℕ` is not a strict linear order: trichotomy fails at `0, 1`. -/
example : ¬ (letI := varLanguage.structure (arity := fun _ : Unit => 2) natEmpty;
    ℕ ⊨ isStrictLinearOrderSentence) := by
  rw [realize_isStrictLinearOrderSentence_iff_irrefl_trans_trichotomous]
  rintro ⟨-, htri⟩
  simpa [natEmpty] using htri 0 1

/-! ### Little-endian tuple order (`tupleIndex_lt_iff`) -/

/-- `tupleIndex` is little-endian (`x 0 + n * x 1`), so its strict order compares the highest
differing coordinate (`![2, 0] < ![0, 1]` on `Fin 2 → Fin 3`). -/
example : tupleIndex (![2, 0] : Fin 2 → Fin 3) < tupleIndex (![0, 1] : Fin 2 → Fin 3) := by
  decide +kernel

/-! ### Fagin's theorem on concrete classes -/

/-- **Converse of Fagin's theorem applied to `n`-colorability**: because the query language of
`n`-colorable directed graphs belongs to `NP encStructure`, the class of `n`-colorable directed
graphs is existential second-order definable via `Definable.of_queryLanguage_mem_NP`. -/
theorem colorable_definable_of_mem_NP (n : ℕ) :
    ESO.Definable {M : Bundled.{0} Language.graph.Structure |
      ∃ f : M → Fin n, ∀ x y, RelMap adj ![x, y] → f x ≠ f y} :=
  Definable.of_queryLanguage_mem_NP graphVocabulary (Definable.colorable n).isoClosed
    (colorable_mem_NP n)

/-- The triangle: three vertices, all distinct pairs adjacent. -/
def triangle : EncodedStructure :=
  ⟨3, [ [false, true, true, true, false, true, true, true, false] ]⟩

/-- **Semantic test of the `Definable` statement**: any existential second-order sentence
characterizing 2-colorability, such as the one whose existence `Definable.of_queryLanguage_mem_NP`
asserts, holds on the decoded 2-vertex edge and fails on the decoded 3-vertex triangle. This
exercises structure decoding (`Vocabulary.decode`) and the statement of `ESO.Definable`, not the
sentence built in the proof. -/
example :
    ∃ Φ : ESO.Sentence Language.graph,
      (∀ (M : Bundled.{0} Language.graph.Structure) [Finite M],
        (∃ f : M → Fin 2, ∀ x y, RelMap adj ![x, y] → f x ≠ f y) ↔ Φ.Realize M) ∧
      (letI := graphVocabulary.decode edge; Φ.Realize (Fin edge.card)) ∧
      ¬ (letI := graphVocabulary.decode triangle; Φ.Realize (Fin triangle.card)) := by
  obtain ⟨Φ, hΦ⟩ := colorable_definable_of_mem_NP 2
  refine ⟨Φ, fun M _ => hΦ M, ?_, ?_⟩
  · let _ := graphVocabulary.decode edge
    exact (hΦ ⟨Fin edge.card, inferInstance⟩).1 ⟨id, fun x y h => (relMap_decode_edge x y).1 h⟩
  · let _ := graphVocabulary.decode triangle
    rw [← hΦ ⟨Fin triangle.card, inferInstance⟩]
    rintro ⟨f, hf⟩
    have h01 : f (0 : Fin 3) ≠ f (1 : Fin 3) :=
      hf (0 : Fin 3) (1 : Fin 3)
        ((Vocabulary.relMap_decode graphVocabulary triangle adj _).2 (by decide +kernel))
    have h02 : f (0 : Fin 3) ≠ f (2 : Fin 3) :=
      hf (0 : Fin 3) (2 : Fin 3)
        ((Vocabulary.relMap_decode graphVocabulary triangle adj _).2 (by decide +kernel))
    have h12 : f (1 : Fin 3) ≠ f (2 : Fin 3) :=
      hf (1 : Fin 3) (2 : Fin 3)
        ((Vocabulary.relMap_decode graphVocabulary triangle adj _).2 (by decide +kernel))
    revert h01 h02 h12
    generalize f (0 : Fin 3) = c0, f (1 : Fin 3) = c1, f (2 : Fin 3) = c2
    fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> decide

/-- **Fagin's equivalence on directed graphs**: for any isomorphism-closed class `K` of finite
directed graphs, `ESO.Definable K ↔ graphVocabulary.queryLanguage K ∈ NP encStructure`. -/
theorem graph_definable_iff_mem_NP {K : Set (Bundled.{0} Language.graph.Structure)}
    (hK : IsoClosed K) :
    ESO.Definable K ↔ graphVocabulary.queryLanguage K ∈ NP encStructure :=
  graphVocabulary.definable_iff_queryLanguage_mem_NP hK

/-- **Fagin's equivalence on nullary structures**: for any isomorphism-closed class `K` over
`nullaryLanguage`, `ESO.Definable K ↔ nullaryVocabulary.queryLanguage K ∈ NP encStructure`. -/
theorem nullary_definable_iff_mem_NP {K : Set (Bundled.{0} nullaryLanguage.Structure)}
    (hK : IsoClosed K) :
    ESO.Definable K ↔ nullaryVocabulary.queryLanguage K ∈ NP encStructure :=
  nullaryVocabulary.definable_iff_queryLanguage_mem_NP hK

end CslibFrontierTests.Fagin
