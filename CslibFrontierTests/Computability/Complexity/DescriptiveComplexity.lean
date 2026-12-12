/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered.Pullback
import CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered.Quotient
import CslibFrontier.Computability.Complexity.Classes.PSPACE.FirstOrder
import CslibFrontier.Computability.Complexity.FaginMonadic
import CslibFrontier.Init
import CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.CycleSwap

/-!
# Descriptive Complexity Concrete Witnesses

Consolidated concrete finite-structure and FO/PFP/MSO witnesses (Abiteboul-Vianu, PSPACE
FirstOrder, Fagin monadic).
-/

set_option linter.privateModule false
section
open FirstOrder Language

namespace Cslib.Logic.FO.Unordered.Pullback.Tests

/-- Concrete pullback witness on `Fin 2`: verifies `RankSpec`, `realize_eqvF`, `realize_bitF`,
`realize_onLFPSentence`, and `realize_onPFPSentence` on a nontrivial ordered sentence
(`∃ x y, x ≠ y`). -/
example :
    let ltLang : Language.{0, 0} :=
      { Functions := fun _ => Empty
        Relations := fun | 2 => Unit | _ => Empty }
    letI : ltLang.Structure (Fin 2) :=
      { funMap := fun f => Empty.elim f
        RelMap := fun {n} R v =>
          match n, R with
          | 2, () => v 0 < v 1 }
    letI : Language.empty.Structure (Fin 2) := ⟨fun f => Empty.elim f, fun r => Empty.elim r⟩
    let ltF : LFP.Formula ltLang [] (Fin 1 ⊕ Fin 1) :=
      ⟨.ofFO (Relations.formula₂ (L := ltLang) () (.var (.inl 0)) (.var (.inr 0))), rfl⟩
    let relF : ∀ {r}, Language.empty.Relations r → LFP.Formula ltLang [] (Fin r × Fin 1) :=
      fun R => Empty.elim R
    let φLFP : LFP.Formula (Ordered.language Language.empty) [] Empty :=
      ⟨.ex (.ex (.neg (.ofFO ((Term.var (some none)).equal (.var none))))), rfl⟩
    (eqvF ltF).Realize ScopedEnv.empty (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 0)) ∧
      ¬ (eqvF ltF).Realize ScopedEnv.empty (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1)) ∧
      (bitF ltF).Realize ScopedEnv.empty (Sum.elim (fun _ => (1 : Fin 2)) (fun _ => 0)) ∧
      (onLFPSentence ltF relF φLFP).Realize (M := Fin 2) ScopedEnv.empty Empty.elim ∧
      (onPFPSentence ltF relF φLFP.val).Realize (M := Fin 2)
        PFP.interpretation ScopedEnv.empty Empty.elim := by
  intro ltLang
  let _ : ltLang.Structure (Fin 2) :=
    { funMap := fun f => Empty.elim f
      RelMap := fun {n} R v =>
        match n, R with
        | 2, () => v 0 < v 1 }
  let _ : Language.empty.Structure (Fin 2) := ⟨fun f => Empty.elim f, fun r => Empty.elim r⟩
  let _ : Fact (2 ≤ 2) := ⟨le_rfl⟩
  intro ltF relF φLFP
  have hr : RankSpec ltF (fun u : Fin 1 → Fin 2 => u 0) :=
    { surj := fun y => ⟨fun _ => y, rfl⟩
      realize_lt := fun u w => by
        change Structure.RelMap (L := ltLang) (n := 2) () ![u 0, w 0] ↔ u 0 < w 0
        rfl }
  have hrel : ∀ {r} (R : Language.empty.Relations r) (v : Fin r × Fin 1 → Fin 2),
      (relF R).Realize ScopedEnv.empty v ↔
        Structure.RelMap R (fun i => v (i, 0)) := fun R => Empty.elim R
  refine ⟨(realize_eqvF hr _ _).mpr rfl,
    fun h => absurd ((realize_eqvF hr _ _).mp h) (by decide),
    (realize_bitF hr _ _).mpr (by decide),
    (realize_onLFPSentence ltF relF (by decide : 2 ≤ 2) hr hrel φLFP).mpr
      ⟨0, 1, by simp [Operator.Formula.Realize]⟩,
    (realize_onPFPSentence ltF relF (by decide : 2 ≤ 2) hr hrel φLFP.val).mpr
      ⟨0, 1, by simp [Operator.Formula.Realize]⟩⟩

-- External-`module` transparency checks: `eqvF`, `bitF`, `onFormula` (all 6 constructors),
-- `onLFPSentence`, and `onPFPSentence` unfold definitionally through ordinary public imports
-- (no `import all`).
example {L L' : Language.{0, 0}} [L'.IsRelational] {k : ℕ}
    (ltF : LFP.Formula L [] (Fin k ⊕ Fin k))
    (relF : ∀ {r : ℕ}, L'.Relations r → LFP.Formula L [] (Fin r × Fin k))
    {Γ : List ℕ} {α : Type}
    (φFO : (Ordered.language L').Formula α)
    {r : ℕ} (b : Operator.RelVar Γ r) (ts : Fin r → (Ordered.language L').Term α)
    (φ ψ : LFP.RawFormula (Ordered.language L') Γ α)
    (χ : LFP.RawFormula (Ordered.language L') Γ (Option α))
    (body : Fin 1 → LFP.RawFormula (Ordered.language L') (r :: Γ) (α ⊕ Fin r))
    (sentLFP : LFP.Formula (Ordered.language L') [] Empty)
    (sentPFP : PFP.Formula (Ordered.language L') [] Empty) :
    (eqvF ltF).val =
        .conj (.neg ltF.val) (.neg (ltF.val.relabel (Sum.elim Sum.inr Sum.inl))) ∧
      (bitF ltF).val =
        LFP.lfp ((bitBody ltF).relabel (Sum.map Empty.elim id))
          (pairTuple (fun i => .var (.inl i)) (fun i => .var (.inr i))) ∧
      onFormula ltF relF (.ofFO (Γ := Γ) φFO) =
        liftNil (Γ.map (· * k))
          ((onBoundedFormula ltF relF φFO).relabel
            fun p => (Sum.elim id Fin.elim0 p.1, p.2)) ∧
      onFormula ltF relF (.rel b ts) =
        withTerms ltF ts (.rel (b.scale k) (fun i => .var (.inr i))) ∧
      onFormula ltF relF (.neg φ) = .neg (onFormula ltF relF φ) ∧
      onFormula ltF relF (.conj φ ψ) =
        .conj (onFormula ltF relF φ) (onFormula ltF relF ψ) ∧
      onFormula ltF relF (.ex χ) = Operator.Tuple.exBlock (onFormula ltF relF χ) ∧
      onFormula ltF relF (.op r body ts) =
        withTerms ltF ts (LFP.lfp
          (((onFormula ltF relF (body 0)).relabel Operator.Tuple.scopeMap).relabel
            (Sum.map Sum.inl id))
          (fun i => .var (.inr i))) ∧
      (onLFPSentence ltF relF sentLFP).val = onPFPSentence ltF relF sentLFP.val ∧
      onPFPSentence ltF relF sentPFP = (onFormula ltF relF sentPFP).relabel Prod.fst :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete 1-element witness (`Fin 1`, where `2 ≤ q` fails and `ltF` is identically false):
through ordinary `module` imports, `onFormula`, `onLFPSentence`, and `onPFPSentence` evaluate
`(.ofFO ⊤)` to `True` and `eqvF` evaluates to `True`, ruling out spurious conjuncts guarded by
`∃ u v, ltF u v`. -/
example :
    let ltLang : Language.{0, 0} :=
      { Functions := fun _ => Empty
        Relations := fun | 2 => Unit | _ => Empty }
    letI : ltLang.Structure (Fin 1) :=
      { funMap := fun f => Empty.elim f
        RelMap := fun {n} R v =>
          match n, R with
          | 2, () => v 0 < v 1 }
    let ltF : LFP.Formula ltLang [] (Fin 1 ⊕ Fin 1) :=
      ⟨.ofFO (Relations.formula₂ (L := ltLang) () (.var (.inl 0)) (.var (.inr 0))), rfl⟩
    let relF : ∀ {r}, Language.empty.Relations r → LFP.Formula ltLang [] (Fin r × Fin 1) :=
      fun R => Empty.elim R
    let topLFP : LFP.Formula (Ordered.language Language.empty) [] Empty := ⟨.ofFO ⊤, rfl⟩
    (onFormula ltF relF (.ofFO (Γ := []) (α := Empty) ⊤)).Realize
        (M := Fin 1) LFP.interpretation ScopedEnv.empty (Empty.elim ∘ Prod.fst) ∧
      (onLFPSentence ltF relF topLFP).Realize (M := Fin 1) ScopedEnv.empty Empty.elim ∧
      (onPFPSentence ltF relF (.ofFO ⊤)).Realize (M := Fin 1)
        PFP.interpretation ScopedEnv.empty Empty.elim ∧
      (eqvF ltF).Realize (M := Fin 1) ScopedEnv.empty
        (Sum.elim (fun _ => (0 : Fin 1)) (fun _ => 0)) := by
  intro ltLang
  let _ : ltLang.Structure (Fin 1) :=
    { funMap := fun f => Empty.elim f
      RelMap := fun {n} R v =>
        match n, R with
        | 2, () => v 0 < v 1 }
  intro ltF relF topLFP
  have htop : ∀ (I : Operator.Interpretation LFP.shape (Fin 1)),
      (onFormula ltF relF (.ofFO (Γ := []) (α := Empty) ⊤)).Realize
        I ScopedEnv.empty (Empty.elim ∘ Prod.fst) := fun I => by
    change (liftNil [] ((onBoundedFormula ltF relF
      (BoundedFormula.falsum.imp BoundedFormula.falsum)).relabel _)).Realize
      I ScopedEnv.empty (Empty.elim ∘ Prod.fst)
    simp only [liftNil, onBoundedFormula, Operator.Formula.realize_relabelRel,
      Operator.Formula.realize_relabel, Operator.Formula.realize_disj,
      Operator.Formula.realize_neg, Operator.Formula.realize_ofFO,
      FirstOrder.Language.Formula.realize_bot, not_false_eq_true, or_false]
  refine ⟨htop LFP.interpretation, ?_, ?_, ?_⟩
  · simpa only [onLFPSentence, LFP.Formula.Realize, Operator.Formula.realize_relabel] using
      htop LFP.interpretation
  · simpa only [onPFPSentence, Operator.Formula.realize_relabel] using
      htop PFP.interpretation
  · simp only [eqvF, app2, ltF, LFP.Formula.Realize, Operator.Formula.realize_conj,
      Operator.Formula.realize_neg, Operator.Formula.realize_relabel]
    change ¬ ((0 : Fin 1) < 0) ∧ ¬ ((0 : Fin 1) < 0)
    decide

end Cslib.Logic.FO.Unordered.Pullback.Tests

end

section
open FirstOrder Language

namespace Cslib.Logic.FO.Unordered.Quotient.Tests

/-- End-to-end check on `Fin 2` over the empty relational vocabulary: exercises Mathlib's
`IsStrictWeakOrder` via `ltInf_isStrictWeakOrder`, `exists_quotRank`,
`eqvInf_iff_pebbleWinsForever`, `pebbleWinsForever_comp`, `exists_lfp_ltInf`, `two_le_quotSize`,
`realize_quotRelF`, and `realize_translatePFPSentence`. -/
example :
    letI : Language.empty.Structure (Fin 2) := ⟨fun f => Empty.elim f, fun r => Empty.elim r⟩
    let v : Cslib.Logic.Vocabulary Language.empty := ⟨0, Equiv.equivOfIsEmpty _ _⟩
    let φ : PFP.Formula Language.empty [] Empty :=
      .ex (.ex (.neg (.ofFO ((Term.var (some none)).equal (.var none)))))
    let k := max 2 (pfpDepth φ)
    ∃ (q : ℕ) (hq : 2 ≤ q) (rank : (Fin k → Fin 2) → Fin q),
      letI := quotStructure v rank
      letI : Fact (2 ≤ q) := ⟨hq⟩
      IsStrictWeakOrder (Fin k → Fin 2) (ltInf v k (M := Fin 2)) ∧
      (∀ u : Fin k → Fin 2, eqvInf v k u u) ∧
      (∀ {r} (R : (quotLang v k).Relations r),
        ∃ ltF : LFP.Formula Language.empty [] (Fin k ⊕ Fin k),
          ∀ env, (quotRelF v ltF R).Realize ScopedEnv.empty env ↔
            (quotStructure v rank).RelMap R (fun i => rank (fun j => env (i, j)))) ∧
      (translatePFPSentence v φ (Nat.le_max_right 2 _)).Realize
        (M := Fin q) PFP.interpretation ScopedEnv.empty Empty.elim := by
  let _ : Language.empty.Structure (Fin 2) := ⟨fun f => Empty.elim f, fun r => Empty.elim r⟩
  intro v φ k
  have hwo : IsStrictWeakOrder (Fin k → Fin 2) (ltInf v k (M := Fin 2)) :=
    ltInf_isStrictWeakOrder v k
  obtain ⟨q, rank, hsurj, hlt, heqv⟩ := exists_quotRank v k (M := Fin 2)
  have hq : 2 ≤ q := two_le_quotSize (Nat.le_max_left 2 _) (a := (0 : Fin 2)) (b := 1)
    (by decide) heqv
  obtain ⟨ltF, hltF⟩ := exists_lfp_ltInf v k
  have hr : Pullback.RankSpec ltF rank :=
    ⟨hsurj, fun u w => (hltF u w).trans (hlt u w)⟩
  refine ⟨q, hq, rank, hwo, ?_, ?_, ?_⟩
  · intro u
    have hself : eqvInf v k u u := (heqv u u).mpr rfl
    exact (eqvInf_iff_pebbleWinsForever v k u u).mpr
      (pebbleWinsForever_comp ((eqvInf_iff_pebbleWinsForever v k u u).mp hself) id)
  · intro _ R
    exact ⟨ltF, fun env => realize_quotRelF hr heqv R env⟩
  · exact (realize_translatePFPSentence hq hsurj heqv φ (Nat.le_max_right 2 _)).mpr
      ⟨0, 1, by simp [Operator.Formula.Realize]⟩

end Cslib.Logic.FO.Unordered.Quotient.Tests

end

namespace CslibFrontierTests.PSPACEFirstOrder

open _root_.FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Complexity Turing.MultiTapeTM

/-- Concrete non-monotone stabilizing vs. oscillating FO(PFP) evaluation, LFP/PFP policy
separation, malformed/undersized input rejection, exact realization agreement, and `PSPACE`
membership. -/
example :
    let emptyVocab : Vocabulary Language.empty :=
      { count := 0, symbol := Equiv.equivOfIsEmpty _ _ }
    let oscFormula : PFP.Formula (Ordered.language Language.empty) [] Empty :=
      PFP.pfp (k := 1) (.neg (.rel .here (fun _ => .var (.inr 0))))
        (fun _ => Ordered.zero Language.empty)
    let nonMonoBody : PFP.Formula (Ordered.language Language.empty) [1] (Empty ⊕ Fin 1) :=
      .disj (.neg (.ex (.rel .here (fun _ => .var none))))
        (.ofFO ((Term.var (.inr 0)).equal (Ordered.one Language.empty)))
    let nonMonoAtOne : PFP.Formula (Ordered.language Language.empty) [] Empty :=
      PFP.pfp nonMonoBody (fun _ => Ordered.one Language.empty)
    nonMonoAtOne.wellFormed LFP.policy = false ∧
      nonMonoAtOne.wellFormed PFP.policy = true ∧
      PFP.ModelChecker.modelChecker emptyVocab (.ofFO ⊤) ⟨1, []⟩ = false ∧
      PFP.ModelChecker.modelChecker emptyVocab (.ofFO ⊤) ⟨2, [ [true] ]⟩ = false ∧
      PFP.ModelChecker.modelChecker emptyVocab oscFormula ⟨2, []⟩ = false ∧
      PFP.ModelChecker.modelChecker emptyVocab
        (PFP.pfp nonMonoBody (fun _ => Ordered.zero Language.empty)) ⟨2, []⟩ = false ∧
      PFP.ModelChecker.modelChecker emptyVocab nonMonoAtOne ⟨2, []⟩ = true ∧
      (letI := emptyVocab.decode ⟨2, []⟩
       letI : Fact (2 ≤ (⟨2, []⟩ : EncodedStructure).card) := ⟨le_rfl⟩
       nonMonoAtOne.Realize (M := Fin 2) PFP.interpretation ScopedEnv.empty Empty.elim) ∧
      Ordered.Query.encodedLanguage
        ({M | nonMonoAtOne.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim} :
          Ordered.Query Language.empty) emptyVocab ∈ PSPACE encStructure ∧
      ComputableInPolySpace (PFP.ModelChecker.modelChecker emptyVocab nonMonoAtOne)
        encStructure encBool := by
  intro emptyVocab oscFormula nonMonoBody nonMonoAtOne
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_,
    Ordered.PFPDefinable.encodedLanguage_mem_PSPACE emptyVocab
      (K := {M | nonMonoAtOne.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim})
      ⟨nonMonoAtOne, fun _ => Iff.rfl⟩,
    PFP.ModelChecker.computableInPolySpace_modelChecker emptyVocab nonMonoAtOne⟩
  have heval := PFP.ModelChecker.eval_eq_true_iff emptyVocab (a := ⟨2, []⟩) le_rfl
    nonMonoAtOne [] Empty.elim
  have hrels : @LFP.ModelChecker.relations [] 2 [] = ScopedEnv.empty := by ext k r; exact nomatch r
  have hempty : (fun x : Empty => (Empty.elim x : Fin 2).val) = Empty.elim := Subsingleton.elim _ _
  rw [hrels, hempty] at heval
  exact heval.mp (by decide)

end CslibFrontierTests.PSPACEFirstOrder

namespace CslibFrontierTests.FaginMonadic

open _root_.FirstOrder Language CategoryTheory SimpleGraph
open Cslib.Logic Cslib.Logic.ESO Cslib.Logic.FO.Locality Cslib.Logic.FO.Ordered Cslib.Complexity
open scoped Fin.IntCast

/-! ### Part 1: Concrete polarity witnesses for `Sentence.disconnected` and `Sentence.connected` -/

/-- `cycleGraph 4` is connected: `Sentence.connected` holds and `Sentence.disconnected` fails. -/
example :
    (letI := (cycleGraph 4).structure; Sentence.connected.Realize (Fin 4)) ∧
    ¬ (letI := (cycleGraph 4).structure; Sentence.disconnected.Realize (Fin 4)) := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  exact ⟨(Sentence.realize_connected_structure_iff _).2 hconn,
    fun h => (Sentence.realize_disconnected_structure_iff _).1 h hconn⟩

/-- On the 1-vertex graph `K₁` (`Fin 1`), `Sentence.connected` holds and
`Sentence.disconnected` fails. -/
example :
    (letI := (⊥ : SimpleGraph (Fin 1)).structure; Sentence.connected.Realize (Fin 1)) ∧
    ¬ (letI := (⊥ : SimpleGraph (Fin 1)).structure; Sentence.disconnected.Realize (Fin 1)) := by
  have hconn : (⊥ : SimpleGraph (Fin 1)).Connected :=
    ⟨fun u v => by rw [Subsingleton.elim u v]⟩
  exact ⟨(Sentence.realize_connected_structure_iff _).2 hconn,
    fun h => (Sentence.realize_disconnected_structure_iff _).1 h hconn⟩

/-- `cycleGraph 3 ⊕g cycleGraph 3` is disconnected: `Sentence.disconnected` holds and
`Sentence.connected` fails. -/
example :
    (letI := (cycleGraph 3 ⊕g cycleGraph 3).structure;
      Sentence.disconnected.Realize (Fin 3 ⊕ Fin 3)) ∧
    ¬ (letI := (cycleGraph 3 ⊕g cycleGraph 3).structure;
      Sentence.connected.Realize (Fin 3 ⊕ Fin 3)) := by
  have hdisc : ¬ (cycleGraph 3 ⊕g cycleGraph 3).Connected := not_connected_sum
  exact ⟨(Sentence.realize_disconnected_structure_iff _).2 hdisc,
    fun h => hdisc ((Sentence.realize_connected_structure_iff _).1 h)⟩

/-- On the empty graph (`Fin 0`), `Sentence.disconnected` holds and `Sentence.connected` fails. -/
example :
    (letI := (⊥ : SimpleGraph (Fin 0)).structure; Sentence.disconnected.Realize (Fin 0)) ∧
    ¬ (letI := (⊥ : SimpleGraph (Fin 0)).structure; Sentence.connected.Realize (Fin 0)) := by
  have hdisc : ¬ (⊥ : SimpleGraph (Fin 0)).Connected := fun h => h.nonempty.elim Fin.elim0
  exact ⟨(Sentence.realize_disconnected_structure_iff _).2 hdisc,
    fun h => hdisc ((Sentence.realize_connected_structure_iff _).1 h)⟩

/-! ### Part 2: Concrete colored cycle-swap witness on `C_8 → C_4 ⊕g C_4` (`r = 1`) -/

/-- Alternating parity coloring on `C_8` (`c ↦ c % 2 = 0`) has identical radius-`1` windows at
`0` and `4`, yielding a concrete radius-`1` Hanf equivalence `(C_8, R) ⇆_1 (C_4 ⊕g C_4, R')`. -/
example :
    let R : Unit → Set (Fin 1 → Fin 8) := fun _ => {t | (t 0).val % 2 = 0}
    let R' : Unit → Set (Fin 1 → Fin 4 ⊕ Fin 4) :=
      fun i => {t | (fun j => finSumFinEquiv (t j)) ∈ R i}
    @HanfEquiv (Language.graph.sum (varLanguage fun _ : Unit => 1)) (Fin 8) (Fin 4 ⊕ Fin 4)
      (@sumStructure _ _ _ (cycleGraph 8).structure (varLanguage.structure R))
      (@sumStructure _ _ _ (cycleGraph 4 ⊕g cycleGraph 4).structure (varLanguage.structure R'))
      0 1 Fin.elim0 Fin.elim0 := by
  refine hanfEquiv_colored_cycleGraph (a := 4) (b := 4) (r := 1) (by decide) (by decide)
    (fun _ => rfl) (fun _ => {t | (t 0).val % 2 = 0}) ?_
  intro s hs1 hs2 _
  have hcases : s = -1 ∨ s = 0 ∨ s = 1 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

/-! ### Part 3: Client instantiation of all four Fagin (1975) separations -/

example :
    ¬ MonadicGraphDefinable (fun _ G => G.Connected) ∧
    (∃ K : Set (Bundled.{0} Language.graph.Structure),
      MonadicDefinable K ∧ ¬ MonadicCoDefinable K) ∧
    (∃ K : Set (Bundled.{0} Language.graph.Structure), Definable K ∧ ¬ MonadicDefinable K) ∧
    (∃ K : Set (Bundled.{0} Language.graph.Structure),
      IsoClosed K ∧ graphVocabulary.queryLanguage K ∈ L encStructure ∧ ¬ MonadicDefinable K) :=
  ⟨not_monadicGraphDefinable_connected,
   exists_monadicDefinable_not_monadicCoDefinable_graph,
   exists_definable_not_monadicDefinable_graph,
   exists_queryLanguage_mem_L_not_monadicDefinable_graph⟩

end CslibFrontierTests.FaginMonadic
