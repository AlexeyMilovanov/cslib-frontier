/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.FirstOrder.Ordered.DeterministicTransitiveClosure
import CslibFrontier.Logics.FirstOrder.Ordered.Encoding
import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple.Power
import CslibFrontier.Logics.FirstOrder.Ordered.Constants
import CslibFrontier.Computability.Complexity.Fagin.SAT
import CslibFrontier.Logics.FirstOrder.Problems.ColoringReduction
import CslibFrontier.Logics.FirstOrder.Problems.ColoringToCNF
import CslibFrontier.Logics.FirstOrder.Problems.IndependentSetReduction
import CslibFrontier.Logics.SecondOrder.Coloring
import CslibFrontier.Logics.SecondOrder.IndependentSet

/-!
# Ordered first-order logic, deterministic transitive closure, constants, and order-free reductions

Consolidated tests for deterministic transitive closure, native input layouts, target constants,
and SAT/3COL reductions.
-/

set_option linter.privateModule false

/-! ## Regression clients for deterministic transitive closure and its embedding into FO(TC). -/
namespace Section_FODeterministicClosure
open FirstOrder Language Cslib.Logic Cslib.Logic.FO

local instance {M : Type*} : Language.empty.Structure M := Language.emptyStructure

namespace DeterministicClosure

/-- Every pair of vertices is an edge. -/
private def fullBody : Operator.Formula Language.empty TC.shape [] (Bool ⊕ Fin 2) := .ofFO ⊤

/-- The single edge `false → true`. -/
private def stepBody : Operator.Formula Language.empty TC.shape [] (Bool ⊕ Fin 2) :=
  .ofFO ((Term.var (.inr 0)).equal (.var (.inl false)) ⊓
    (Term.var (.inr 1)).equal (.var (.inl true)))

private def vertex (b : Bool) : Fin 1 → Language.empty.Term Bool := fun _ => .var b

private theorem pair_zero (us ws : Fin 1 → Bool) : TC.pair us ws 0 = us 0 := rfl

private theorem pair_one (us ws : Fin 1 → Bool) : TC.pair us ws 1 = ws 0 := rfl

private theorem realize_stepBody (I : Operator.Interpretation TC.shape Bool)
    (us ws : Fin 1 → Bool) :
    stepBody.Realize I ScopedEnv.empty (Sum.elim id (TC.pair us ws)) ↔
      us 0 = false ∧ ws 0 = true := by
  simp [stepBody, pair_zero, pair_one]

-- Closure follows the edge `false → true` of the complete graph on `Bool`.
example : (TC.tc fullBody (TC.pair (vertex false) (vertex true))).Realize
    TC.interpretation ScopedEnv.empty id :=
  TC.realize_tc_of_body _ _ _ _ _ (by simp [fullBody])

-- Deterministic closure does not: `false` has two successors, so it has no unique one.
private theorem not_dtc_full : ¬ (TC.tc fullBody (TC.pair (vertex false) (vertex true))).Realize
    DTC.interpretation ScopedEnv.empty id := by
  rw [DTC.realize_tc_pair]
  intro h
  rcases h.cases_head with heq | ⟨c, hc, _⟩
  · have := congrFun heq 0
    simp [vertex] at this
  · have h₁ := hc.2 (fun _ => false) (by simp [fullBody])
    have h₂ := hc.2 (fun _ => true) (by simp [fullBody])
    have := congrFun (h₁.trans h₂.symm) 0
    simp at this

-- On the subgraph with the single edge `false → true`, the successor is unique: deterministic
-- closure is not monotone in its body.
example : (TC.tc stepBody (TC.pair (vertex false) (vertex true))).Realize
    DTC.interpretation ScopedEnv.empty id := by
  rw [DTC.realize_tc_pair]
  refine .single ⟨(realize_stepBody _ _ _).2 ⟨rfl, rfl⟩, fun zs hz => ?_⟩
  funext i
  rw [Subsingleton.elim i 0]
  exact ((realize_stepBody _ _ _).1 hz).2

-- Negated deterministic closure: `true` has no successor, so `false` is unreachable from it.
example : (Operator.Formula.neg (TC.tc stepBody (TC.pair (vertex true) (vertex false)))).Realize
    DTC.interpretation ScopedEnv.empty id := by
  rw [Operator.Formula.realize_neg, DTC.realize_tc_pair]
  intro h
  rcases h.cases_head with heq | ⟨c, hc, _⟩
  · have := congrFun heq 0
    simp [vertex] at this
  · have := ((realize_stepBody _ _ _).1 hc.1).1
    simp [vertex] at this

-- Width zero: the empty tuple reaches itself, even on an empty domain.
example : (TC.tc (k := 0) (.ofFO (⊥ : Language.empty.Formula (Empty ⊕ Fin 0)))
    (TC.pair (k := 0) (Fin.elim0 : Fin 0 → Language.empty.Term Empty) Fin.elim0)).Realize
    DTC.interpretation (ScopedEnv.empty : Operator.RelEnv [] Empty) Empty.elim :=
  DTC.realize_tc_refl _ _ _ _

-- The FO(TC) translation agrees with deterministic closure on the separating example.
example : ¬ (DTC.toTC (TC.tc fullBody (TC.pair (vertex false) (vertex true)))).Realize
    TC.interpretation ScopedEnv.empty id := by
  rw [DTC.realize_toTC]
  exact not_dtc_full

-- Definability chain FO ⊆ FO(DTC) ⊆ FO(TC).
example {L : Language} {K : Ordered.Query L} (h : Ordered.Definable K) :
    Ordered.TCDefinable K :=
  h.dtcDefinable.tcDefinable

end DeterministicClosure
end Section_FODeterministicClosure

/-! ## Native input-layout formulas at markers, payloads, terminators, and padding -/
namespace Section_FOInputEncoding
namespace CslibFrontierTests.FOInputEncoding

open FirstOrder Language Cslib.Logic Turing.MultiTapeTM

private inductive Relation : ℕ → Type
  | flag : Relation 0
  | mark : Relation 1

private abbrev L : Language where
  Functions _ := Empty
  Relations := Relation

private def vocabulary : Vocabulary L where
  count := 2
  symbol :=
    { toFun := fun i => if i = 0 then ⟨0, .flag⟩ else ⟨1, .mark⟩
      invFun := fun ⟨_, r⟩ => match r with | .flag => 0 | .mark => 1
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by rintro ⟨_, r⟩; cases r <;> rfl }

private def input : EncodedStructure := ⟨2, [ [true], [false, true] ]⟩

private theorem wellFormed : vocabulary.WellFormed input := by decide +kernel

private local instance : Fact (2 ≤ 16) := ⟨by decide⟩

private local instance : Fact (2 ≤ 2) := ⟨by decide⟩

private local instance : vocabulary.powerLanguage.Structure (Fin 16) :=
  vocabulary.powerStructure input 16

-- The endpoint is 13, after a cardinality frame and nullary and unary relation frames.
example : vocabulary.inputLength.Realize ![(13 : Fin 16)] := by
  rw [vocabulary.realize_inputLength wellFormed (by decide)]
  rfl

example : ¬ vocabulary.inputLength.Realize ![(12 : Fin 16)] := by
  rw [vocabulary.realize_inputLength wellFormed (by decide)]
  decide

-- Both the nullary payload and the final true unary payload are preserved.
example : vocabulary.inputBit.Realize ![(6 : Fin 16)] ∧
    vocabulary.inputBit.Realize ![(11 : Fin 16)] := by
  rw [vocabulary.realize_inputBit wellFormed (by decide),
    vocabulary.realize_inputBit wellFormed (by decide)]
  decide

-- A marker is true even when the payload that follows it is false.
example : vocabulary.inputBit.Realize ![(8 : Fin 16)] ∧
    ¬ vocabulary.inputBit.Realize ![(9 : Fin 16)] := by
  rw [vocabulary.realize_inputBit wellFormed (by decide),
    vocabulary.realize_inputBit wellFormed (by decide)]
  decide

-- The unary-cardinality terminator, table terminator, and out-of-word padding are false.
example : ¬ vocabulary.inputBit.Realize ![(4 : Fin 16)] ∧
    ¬ vocabulary.inputBit.Realize ![(12 : Fin 16)] ∧
    ¬ vocabulary.inputBit.Realize ![(15 : Fin 16)] := by
  rw [vocabulary.realize_inputBit wellFormed (by decide),
    vocabulary.realize_inputBit wellFormed (by decide),
    vocabulary.realize_inputBit wellFormed (by decide)]
  decide

private def source : FO.Ordered.Structure L where
  size := 2
  size_ge_two := by decide
  input := { RelMap := fun r xs => match r with | .flag => True | .mark => xs 0 = 1 }

private theorem arity_le_two (i : Fin vocabulary.count) : vocabulary.arity i ≤ 2 := by
  fin_cases i <;> decide

-- The power bridge must preserve lexicographic ranks: (0,1) is 1, while (1,0) is 2.
example :
    letI : L.Structure (Fin 2) := source.input
    ((vocabulary.orderedPowerInterpretation 2 arity_le_two).rel vocabulary.powerIsElem).Realize
        (fun p => (![0, 1] : Fin 2 → Fin 2) p.2) ∧
      ¬ ((vocabulary.orderedPowerInterpretation 2 arity_le_two).rel vocabulary.powerIsElem).Realize
        (fun p => (![1, 0] : Fin 2 → Fin 2) p.2) := by
  let _ : L.Structure (Fin 2) := source.input
  constructor
  · apply (vocabulary.realize_orderedPower_rel 2 arity_le_two (by decide) source
      vocabulary.powerIsElem (fun _ => (![0, 1] : Fin 2 → Fin 2))).mpr
    change FO.Ordered.lexRank (![0, 1] : Fin 2 → Fin 2) < 2
    decide
  · intro h
    have hh := (vocabulary.realize_orderedPower_rel 2 arity_le_two (by decide) source
      vocabulary.powerIsElem (fun _ => (![1, 0] : Fin 2 → Fin 2))).mp h
    change FO.Ordered.lexRank (![1, 0] : Fin 2 → Fin 2) < 2 at hh
    exact (by decide : ¬ FO.Ordered.lexRank (![1, 0] : Fin 2 → Fin 2) < 2) hh

end CslibFrontierTests.FOInputEncoding
end Section_FOInputEncoding

/-! ## Nonvacuous clients of formula-defined target constants -/
namespace Section_FirstOrderConstants
namespace Cslib.Tests.FirstOrderConstants

open FirstOrder Language Structure
open Cslib.Logic.FO

abbrev L : Language := Language.empty

local instance {n : ℕ} : L.Structure (Fin n) := Language.emptyStructure
local instance : Fact (2 ≤ 2) := ⟨by decide⟩
local instance : Fact (2 ≤ 3) := ⟨by decide⟩

example : (Ordered.constants L).Valid (Fin 2) := Ordered.constants_valid
example : (Ordered.constants L).Valid (Fin 3) := Ordered.constants_valid

example : (((Ordered.constants L).value (Ordered.constants_valid (n := 3)) .max).val ()).val = 2 :=
  Ordered.constants_value_val .max

example : (((Ordered.constants L).value (Ordered.constants_valid (n := 2)) .one).val ()).val = 1 :=
  Ordered.constants_value_val .one

/-- A target formula mixing a free variable with a newly interpreted target constant. -/
def atMax : L[[Ordered.NumericFunction 0]].Formula Unit :=
  Term.equal (.var ()) (L.con .max).term

example (v : Unit → (Ordered.forget L).Model (Fin 3)) :
    ((Ordered.constants L).onFormula atMax).Realize (fun p => (v p.1).val p.2) ↔
      (v ()).val () = ((Ordered.constants L).value Ordered.constants_valid .max).val () := by
  rw [(Ordered.constants L).realize_onFormula Ordered.constants_valid]
  simp only [atMax, Formula.realize_equal, Term.realize_var, Term.realize_constants]
  exact ⟨fun h => congrArg (fun x => x.val ()) h,
    fun h => Interpretation.Model.ext (funext fun i => by cases i; exact h)⟩

/-- Quantification with a target constant remains a native first-order sentence. -/
noncomputable def hasMax : L[[Ordered.NumericFunction 0]].Sentence :=
  closeEx Unit atMax

example : Fin 3 ⊨ (Ordered.constants L).onSentence hasMax := by
  rw [(Ordered.constants L).realize_onSentence Ordered.constants_valid]
  simp only [hasMax, closeEx, Sentence.Realize, Formula.realize_iExs,
    Formula.realize_relabel, atMax, Formula.realize_equal, Term.realize_var,
    Term.realize_constants]
  exact ⟨fun _ => (Ordered.constants L).value Ordered.constants_valid .max, rfl⟩

/-- A formula with two distinct target constants, including under negation. -/
def separated : L[[Ordered.NumericFunction 0]].Sentence :=
  ((L.con .zero).term.equal (L.con .one).term).not

example : Fin 2 ⊨ (Ordered.constants L).onSentence separated := by
  rw [(Ordered.constants L).realize_onSentence Ordered.constants_valid]
  simp only [separated, Sentence.Realize, Formula.realize_not, Formula.realize_equal,
    Term.realize_constants]
  intro h
  have hv := congrArg (fun x : (Ordered.forget L).Model (Fin 2) => (x.val ()).val) h
  change (((Ordered.constants L).value Ordered.constants_valid .zero).val ()).val =
    (((Ordered.constants L).value Ordered.constants_valid .one).val ()).val at hv
  simp only [Ordered.constants_value_val] at hv
  contradiction

/-- Definitions selecting no tuple are not silently assigned arbitrary values. -/
def absent : (Ordered.forget L).WithConstants Unit where
  constant _ := ⊥

example : ¬ absent.Valid (Fin 2) := by
  intro h
  obtain ⟨x, hx, _⟩ := h ()
  exact Formula.realize_bot.mp hx

/-- Definitions selecting multiple tuples fail the uniqueness requirement. -/
def ambiguous : (Ordered.forget L).WithConstants Unit where
  constant _ := ⊤

example : ¬ ambiguous.Valid (Fin 2) := by
  intro h
  have heq := (h ()).unique (y₁ := Ordered.forgetEquiv.symm (0 : Fin 2))
    (y₂ := Ordered.forgetEquiv.symm (1 : Fin 2))
    (Formula.realize_top.mpr trivial) (Formula.realize_top.mpr trivial)
  have hv := congrArg (fun x : (Ordered.forget L).Model (Fin 2) => (x.val ()).val) heq
  change 0 = 1 at hv
  contradiction

/-- No target constants impose no nonemptiness requirement on an interpreted domain. -/
def noConstants : (Interpretation.empty L L).WithConstants Empty where
  constant c := c.elim

example : noConstants.Valid (Fin 0) := fun c => c.elim

/-- An input relation selects an element without any source constant symbols. -/
inductive Mark : ℕ → Type
  | mark : Mark 1

abbrev markedLanguage : Language := ⟨fun _ => Empty, Mark⟩

local instance : markedLanguage.IsRelational := fun _ => inferInstance

local instance : markedLanguage.Structure (Fin 3) where
  RelMap r xs := match r with | .mark => xs 0 = 2

/-- The target constant is defined solely by the input unary relation. -/
def marked : (Interpretation.id markedLanguage).WithConstants Unit where
  constant _ := Relations.formula₁ (L := markedLanguage) .mark (.var ())

theorem marked_valid : marked.Valid (Fin 3) := by
  intro c
  refine ⟨Interpretation.idEquiv.symm (2 : Fin 3), ?_, ?_⟩
  · simp only [marked, Formula.realize_rel₁]
    rfl
  · intro x hx
    simp only [marked, Formula.realize_rel₁] at hx
    apply Interpretation.Model.ext
    funext i
    cases i
    exact hx

/-- The free variable survives quantification of another variable and of the selected constant. -/
noncomputable def quantifiedFree : markedLanguage[[Unit]].Formula Unit :=
  Formula.iAlls Unit
    (((Term.var (Sum.inr ())).equal (markedLanguage.con ()).term).imp
      ((Term.var (Sum.inr ())).equal (.var (Sum.inl ()))))

example (v : Unit → (Interpretation.id markedLanguage).Model (Fin 3)) :
    (marked.onFormula quantifiedFree).Realize (fun p => (v p.1).val p.2) ↔
      v () = marked.value marked_valid () := by
  rw [marked.realize_onFormula marked_valid]
  simp only [quantifiedFree, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_equal, Term.realize_var, Term.realize_constants]
  constructor
  · intro h
    exact (h (fun _ => marked.value marked_valid ()) rfl).symm
  · intro h x hx
    exact hx.trans h.symm

end Cslib.Tests.FirstOrderConstants
end Section_FirstOrderConstants

/-! ## Tests for order-free reductions to SAT and 3COL -/
namespace Section_FirstOrderReductions
namespace CslibFrontierTests.FirstOrderReductions

open FirstOrder Language Structure CategoryTheory Cslib.Logic Cslib.Logic.FO Cslib.Complexity

/-! ### Concrete CNF structures -/

/-- The formula `x ∧ ¬x`: element `0` names the clause `x₀`, element `1` the clause `¬x₀`. -/
@[instance_reducible]
def contradiction : cnf.Structure (Fin 2) where
  RelMap R x := match R with
    | .pos => x 0 = 0 ∧ x 1 = 0
    | .neg => x 0 = 1 ∧ x 1 = 0

/-- The formula `x`: element `0` names the clause `x₀`. -/
@[instance_reducible]
def unitClause : cnf.Structure (Fin 1) where
  RelMap R _ := match R with
    | .pos => True
    | .neg => False

/-- The formula with the empty clause. -/
@[instance_reducible]
def emptyClause : cnf.Structure (Fin 1) where
  RelMap _ _ := False

/-- Every element names the clause `x₀ ∨ x₁ ∨ ¬x₀ ∨ ¬x₁`, with four literals. -/
@[instance_reducible]
def wideClause : cnf.Structure (Fin 2) where
  RelMap _ _ := True

theorem not_satisfiable_contradiction : ¬(letI := contradiction; cnf.Satisfiable (Fin 2)) := by
  let _ := contradiction
  rintro ⟨A, hA⟩
  obtain ⟨y, ⟨⟨-, hy⟩, h⟩ | ⟨⟨h01, -⟩, -⟩⟩ := hA 0
  · obtain ⟨z, ⟨⟨h10, -⟩, -⟩ | ⟨⟨-, hz⟩, h'⟩⟩ := hA 1
    · simp at h10
    · change y = 0 at hy
      change z = 0 at hz
      subst hy hz
      exact h' h
  · simp at h01

theorem satisfiable_unitClause : letI := unitClause; cnf.Satisfiable (Fin 1) := by
  let _ := unitClause
  exact ⟨fun _ => True, fun _ => ⟨0, .inl ⟨trivial, trivial⟩⟩⟩

theorem not_satisfiable_emptyClause : ¬(letI := emptyClause; cnf.Satisfiable (Fin 1)) := by
  let _ := emptyClause
  rintro ⟨A, hA⟩
  obtain ⟨y, ⟨h, -⟩ | ⟨h, -⟩⟩ := hA 0 <;> exact h

theorem isThreeCNF_contradiction : letI := contradiction; cnf.IsThreeCNF (Fin 2) := by
  let _ := contradiction
  intro c
  rw [cnf.encard_literals_le_three_iff]
  rintro ⟨l, hlit, hl⟩
  have h0 (i : Fin 4) : (l i).2 = 0 := by
    have := hlit i
    rcases hb : (l i).1 <;> simp only [cnf.mem_literals, hb, cnf.lit_true, cnf.lit_false] at this
    · exact this.2
    · exact this.2
  have hinj : Function.Injective fun i => (l i).1 :=
    fun i j h => hl (Prod.ext h ((h0 i).trans (h0 j).symm))
  have := Fintype.card_le_of_injective _ hinj
  simp at this

theorem not_isThreeCNF_wideClause : ¬(letI := wideClause; cnf.IsThreeCNF (Fin 2)) := by
  let _ := wideClause
  intro h
  refine (cnf.encard_literals_le_three_iff 0).1 (h 0)
    ⟨![(true, 0), (true, 1), (false, 0), (false, 1)], fun _ => trivial, ?_⟩
  decide

/-- SAT has members and non-members, so the classes in the headline results are not trivial. -/
example :
    (letI := unitClause; (Bundled.of (Fin 1) : Bundled cnf.Structure)) ∈ cnf.SAT ∧
    (letI := contradiction; (Bundled.of (Fin 2) : Bundled cnf.Structure)) ∉ cnf.ThreeSAT :=
  ⟨satisfiable_unitClause, fun h => not_satisfiable_contradiction h.2⟩

/-- The graph of the unsatisfiable 3-CNF structure `x ∧ ¬x` is not three-colorable. -/
example : ¬(letI := contradiction;
    graph.Colorable 3 (cnf.coloringInterpretation.Model (Fin 2))) := by
  let _ := contradiction
  rw [cnf.colorable_coloringInterpretation_iff]
  exact fun h => not_satisfiable_contradiction h.2

/-- The graph of the empty clause is not three-colorable. -/
example : ¬(letI := emptyClause;
    graph.Colorable 3 (cnf.coloringInterpretation.Model (Fin 1))) := by
  let _ := emptyClause
  rw [cnf.colorable_coloringInterpretation_iff]
  exact fun h => not_satisfiable_emptyClause h.2

/-- The graph of a clause with four literals is not three-colorable, although the clause is
satisfiable: it is not a 3-CNF structure. -/
example : ¬(letI := wideClause;
    graph.Colorable 3 (cnf.coloringInterpretation.Model (Fin 2))) := by
  let _ := wideClause
  rw [cnf.colorable_coloringInterpretation_iff]
  exact fun h => not_isThreeCNF_wideClause h.1

/-- The graph of the satisfiable formula `x` is three-colorable. -/
example : letI := unitClause; graph.Colorable 3 (cnf.coloringInterpretation.Model (Fin 1)) := by
  let _ := unitClause
  rw [cnf.colorable_coloringInterpretation_iff]
  exact ⟨cnf.isThreeCNF_of_subsingleton, satisfiable_unitClause⟩

/-- The compiled interpretation applied to `x ∧ ¬x`, a disjoint union of two copies of the graph
of the tagged interpretation, one for each ordered pair of distinct elements, is not
three-colorable. -/
example : ¬(letI := contradiction; graph.Colorable 3
    ((cnf.coloringInterpretation.toInterpretation cnf.coloringSubsingleton).Model (Fin 2))) := by
  let _ := contradiction
  intro h
  have h' := graph.Colorable.of_equiv (TaggedInterpretation.copiesEquiv _).symm h
  rw [graph.colorable_copies_iff, cnf.colorable_coloringInterpretation_iff] at h'
  exact not_satisfiable_contradiction h'.2

/-! ### Clients of the reductions -/

/-- **3COL and 3SAT reduce to SAT**, 3SAT reduces to classical 3COL, and 3COL is ESO-definable. -/
example :
    Reduces graph.ThreeColorable.{0} cnf.SAT.{0} ∧
    Reduces cnf.ThreeSAT.{0} cnf.SAT.{0} ∧
    ESO.Definable graph.ThreeColorable.{0} ∧
    Reduces cnf.SAT.{0} cnf.SAT.{0} ∧
    Reduces cnf.ThreeSAT.{0} graph.SimpleThreeColorable.{0} :=
  ⟨graph.definable_ThreeColorable.reduces_SAT fun _ _ => graph.colorable_of_isEmpty,
   cnf.reduces_SAT_of_queryLanguage_mem_NP cnf.vocabulary cnf.isoClosed_ThreeSAT
     cnf.queryLanguage_ThreeSAT_mem_NP
     (fun _ _ => ⟨cnf.isThreeCNF_of_isEmpty, cnf.satisfiable_of_isEmpty⟩),
   (ESO.definable_iff_reduces_SAT fun _ _ => graph.colorable_of_isEmpty).2
     (graph.definable_ThreeColorable.reduces_SAT fun _ _ => graph.colorable_of_isEmpty),
   (cnf.reduces_SAT_iff_isoClosed_and_queryLanguage_mem_NP cnf.vocabulary
     fun _ _ => cnf.satisfiable_of_isEmpty).2 ⟨cnf.isoClosed_SAT, cnf.queryLanguage_SAT_mem_NP⟩,
   cnf.reduces_ThreeSAT_SimpleThreeColorable⟩

/-- The reductions compose: 3SAT reduces to 3COL, which reduces to SAT. -/
example : Reduces cnf.ThreeSAT.{0} cnf.SAT.{0} :=
  cnf.reduces_ThreeSAT_ThreeColorable.trans
    (graph.definable_ThreeColorable.reduces_SAT fun _ _ => graph.colorable_of_isEmpty)
    cnf.isoClosed_SAT

/-! ### Milestone-two clients -/

/-- Every clause contains a positive literal, on a nontrivial universe. -/
@[instance_reducible]
def positiveClauses : cnf.Structure (Fin 2) where
  RelMap R _ := match R with
    | .pos => True
    | .neg => False

/-- The occurrence graph of a satisfiable nontrivial structure has the requested independent set. -/
example : letI := positiveClauses;
    (Bundled.of (cnf.independentSetInterpretation.Model (Fin 2)) : Bundled sizedGraph.Structure) ∈
      sizedGraph.IndependentSet := by
  let _ := positiveClauses
  rw [cnf.mem_independentSet_iff_satisfiable]
  exact ⟨fun _ => True, fun _ => ⟨0, .inl ⟨trivial, trivial⟩⟩⟩

/-- The contradiction has no independent set of the requested size. -/
example : ¬(letI := contradiction;
    (Bundled.of (cnf.independentSetInterpretation.Model (Fin 2)) : Bundled sizedGraph.Structure) ∈
      sizedGraph.IndependentSet) := by
  let _ := contradiction
  rw [cnf.mem_independentSet_iff_satisfiable]
  exact not_satisfiable_contradiction

/-- The ESO sentence rejects the same concrete no-instance. -/
example : ¬(letI := contradiction;
    sizedGraph.independentSetSentence.Realize
      (cnf.independentSetInterpretation.Model (Fin 2))) := by
  let _ := contradiction
  rw [sizedGraph.realize_independentSetSentence]
  change (Bundled.of (cnf.independentSetInterpretation.Model (Fin 2)) :
    Bundled sizedGraph.Structure) ∉ sizedGraph.IndependentSet
  rw [cnf.mem_independentSet_iff_satisfiable]
  exact not_satisfiable_contradiction

/-- The graph of a satisfiable unit clause maps back to a satisfiable 3-CNF structure. -/
example : letI := unitClause;
    cnf.IsThreeCNF
        (graph.cnfInterpretation.Model (cnf.coloringInterpretation.Model (Fin 1))) ∧
      cnf.Satisfiable
        (graph.cnfInterpretation.Model (cnf.coloringInterpretation.Model (Fin 1))) := by
  let _ := unitClause
  refine ⟨graph.isThreeCNF_cnfInterpretation, ?_⟩
  rw [graph.satisfiable_cnfInterpretation_iff, cnf.colorable_coloringInterpretation_iff]
  exact ⟨cnf.isThreeCNF_of_subsingleton, satisfiable_unitClause⟩

/-- The two order-free 3SAT/3COL interpretations compose, and `Clique` and `VertexCover` are
ESO-definable. -/
example :
    Reduces cnf.ThreeSAT.{0} cnf.ThreeSAT.{0} ∧
    ReducesNontrivial cnf.SAT.{0} sizedGraph.IndependentSet.{0} ∧
    ESO.Definable sizedGraph.Clique.{0} ∧
    ESO.Definable sizedGraph.VertexCover.{0} :=
  ⟨cnf.reduces_ThreeSAT_ThreeColorable.trans graph.reduces_ThreeColorable_ThreeSAT
     cnf.isoClosed_ThreeSAT,
   cnf.reducesNontrivial_SAT_IndependentSet,
   sizedGraph.definable_Clique,
   sizedGraph.definable_VertexCover⟩

/-- The empty-clause coloring graph maps to an unsatisfiable 3-CNF structure. -/
example : ¬(letI := emptyClause;
    cnf.Satisfiable
      (graph.cnfInterpretation.Model (cnf.coloringInterpretation.Model (Fin 1)))) := by
  let _ := emptyClause
  rw [graph.satisfiable_cnfInterpretation_iff, cnf.colorable_coloringInterpretation_iff]
  exact fun h => not_satisfiable_emptyClause h.2

/-- A graph with a loop, even on a singleton universe, maps to an unsatisfiable CNF structure. -/
example : ¬(letI : Language.graph.Structure (Fin 1) := { RelMap := fun _ _ => True };
    cnf.Satisfiable (graph.cnfInterpretation.Model (Fin 1))) := by
  let : Language.graph.Structure (Fin 1) := { RelMap := fun _ _ => True }
  rw [graph.satisfiable_cnfInterpretation_iff]
  rintro ⟨f, hf⟩
  exact hf 0 0 trivial rfl

/-- The satisfiable unit clause supplies a concrete member of classical 3COL. -/
example : letI := unitClause;
    (Bundled.of (cnf.coloringInterpretation.Model (Fin 1)) : Bundled Language.graph.Structure) ∈
      graph.SimpleThreeColorable := by
  let _ := unitClause
  exact ⟨cnf.simpleGraph_coloringInterpretation cnf.isThreeCNF_of_subsingleton
    satisfiable_unitClause.literals_nonempty,
    cnf.colorable_coloringInterpretation_iff.2
      ⟨cnf.isThreeCNF_of_subsingleton, satisfiable_unitClause⟩⟩

/-- An unsatisfiable formula supplies a non-member of classical 3COL. -/
example : ¬(letI := contradiction;
    (Bundled.of (cnf.coloringInterpretation.Model (Fin 2)) : Bundled Language.graph.Structure) ∈
      graph.SimpleThreeColorable) := by
  let _ := contradiction
  exact fun h => not_satisfiable_contradiction
    (cnf.colorable_coloringInterpretation_iff.1 h.2).2

/-- The nontrivial notion is strictly weaker than unrestricted order-free reducibility. -/
example : ReducesNontrivial cnf.SAT.{0} sizedGraph.IndependentSet.{0} ∧
    ¬Reduces cnf.SAT.{0} sizedGraph.IndependentSet.{0} :=
  ⟨cnf.reducesNontrivial_SAT_IndependentSet, cnf.not_reduces_SAT_IndependentSet⟩

/-- Composing the occurrence graph with graph complementation gives a nontrivial reduction. -/
example : ReducesNontrivial cnf.SAT.{0} sizedGraph.Clique.{0} :=
  cnf.reducesNontrivial_SAT_IndependentSet.trans_reduces
    sizedGraph.qfReduces_IndependentSet_Clique.reduces sizedGraph.isoClosed_Clique

/-- Independent set exercises reflexivity and extension across the small structures. -/
example : Reduces sizedGraph.IndependentSet.{0} sizedGraph.IndependentSet.{0} :=
  .of_reducesNontrivial (.refl sizedGraph.isoClosed_IndependentSet)
    (fun _ _ _ => sizedGraph.mem_IndependentSet_of_subsingleton)
    (fun _ _ _ => sizedGraph.mem_IndependentSet_of_subsingleton)

/-- The tagged palette is nonempty, so its compiled interpretation preserves nontriviality and
can be followed by another reduction that only promises correctness on nontrivial structures. -/
example : ReducesNontrivial cnf.ThreeSAT.{0} graph.ThreeColorable.{0} := by
  apply ReducesNontrivial.trans_of_nontrivial
    (cnf.coloringInterpretation.toInterpretation (Interpretation.empty cnf Language.graph))
    ?_ (.refl graph.isoClosed_ThreeColorable) graph.isoClosed_ThreeColorable
  apply TaggedInterpretation.nontrivial_and_mem_iff_toInterpretation
    graph.isoClosed_ThreeColorable graph.copyInvariant_ThreeColorable
  · intro M _ _ _
    exact ⟨⟨.trueV, Fin.elim0, formula_realize_top⟩⟩
  · intro M _ _
    exact cnf.colorable_coloringInterpretation_iff.symm

/-- The nonempty-structure corollary applies even to a class excluding every empty structure. -/
example : ∃ (ι : Type) (_ : Finite ι) (I : Interpretation cnf cnf ι),
    ∀ (M : Bundled.{0} cnf.Structure) [Finite M] [Nonempty M],
      ¬IsEmpty M ↔ (Bundled.of (I.Model M) : Bundled cnf.Structure) ∈ cnf.SAT :=
  (ESO.Definable.of_fo FO.Definable.isEmpty.compl).exists_interpretation_SAT_of_nonempty

/-- The Fagin corollary has the same nonempty client. -/
example : ∃ (ι : Type) (_ : Finite ι) (I : Interpretation cnf cnf ι),
    ∀ (M : Bundled.{0} cnf.Structure) [Finite M] [Nonempty M],
      ¬IsEmpty M ↔ (Bundled.of (I.Model M) : Bundled cnf.Structure) ∈ cnf.SAT :=
  cnf.exists_interpretation_SAT_of_queryLanguage_mem_NP cnf.vocabulary
    FO.Definable.isEmpty.compl.isoClosed
    ((ESO.Definable.of_fo FO.Definable.isEmpty.compl).queryLanguage_mem_NP cnf.vocabulary)

/-- Membership follows from an order-free reduction to SAT. -/
example : cnf.vocabulary.queryLanguage cnf.ThreeSAT ∈ NP encStructure :=
  cnf.queryLanguage_mem_NP_of_reduces_SAT cnf.vocabulary
    (cnf.reduces_ThreeSAT_ThreeColorable.trans
      (graph.definable_ThreeColorable.reduces_SAT fun _ _ => graph.colorable_of_isEmpty)
      cnf.isoClosed_SAT)

end CslibFrontierTests.FirstOrderReductions
end Section_FirstOrderReductions
