/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.SecondOrder.Krom.TransitiveClosure
public import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple.Krom
public import CslibFrontier.Logics.FirstOrder.Ordered.TransitiveClosure
public import CslibFrontier.Logics.FirstOrder.Ordered.Problems.Reachability
import Mathlib.Tactic.FinCases

/-!
# SO∃-Krom definability of ordered queries

An ordered query is `KromDefinable` when one SO∃-Krom sentence over the canonical ordered
vocabulary `language L` (the input relations, `=`, `≤`, `BIT`, and the constants `0`, `1`, `max`;
Immerman's Provisos 1.14–1.15, [Immerman1999]) with arbitrary first-order guards defines it on
every canonical ordered structure (`Fin n` with `2 ≤ n`). `UnaryKromDefinable` restricts all
existentially quantified relation variables to arity `1`.

**Guard-syntax and vocabulary scope:** Clause guards in `KromDefinable` are arbitrary first-order
formulas over `language L` (including `BIT`, which is not first-order definable from `<`). Thus
only the clause *shape* matches [Gradel2007, §3.2.4, Definition 3.2.21], while the guard
*vocabulary* is richer than Grädel's ordered structures (`FO[<]`), giving the BIT-proviso form of
[Gradel2007, §3.2.4, Theorem 3.2.24]. By contrast, `HornDefinable` in
`CslibFrontier/Logics/SecondOrder/Horn/Ordered.lean` uses quantifier-free guards over
`language (succLanguage L)` (also including `BIT`), and [Gradel1992] is understood (from its
abstract and secondary accounts; full text not consulted) to use quantifier-free guards over
successor structures without `BIT`. Neither the BIT-free form (guards over `≤` only) nor the
quantifier-free successor form of [Gradel1992] is proved here.

By `ESO.Krom.Sentence.exists_tc_realize_iff` using the distinct numeric constants `0` and `1`,
every `KromDefinable` query is `TCDefinable` (`TCDefinable.of_krom`,
`KromDefinable.tcDefinable`). Full-tuple ordered interpretations pull back `KromDefinable` queries
(`KromDefinable.of_fullTupleInterpretation`).

On ordered directed graphs, the complements of both canonical `0`-to-`max` reachability (`Reachᶜ`)
and marked `s`–`t` reachability (`STReachᶜ`) are defined by three quantifier-free unary Krom
clauses expressing a forward-closed cut `U` separating source(s) from target(s)
(`unaryKromDefinable_compl_Reach`, `unaryKromDefinable_compl_STReach`).

## Main definitions

* `Cslib.Logic.FO.Ordered.KromDefinable`: definability by one SO∃-Krom sentence over `language L`
  (input relations, `=`, `≤`, `BIT`, `0`, `1`, `max`) with arbitrary first-order guards.
* `Cslib.Logic.FO.Ordered.UnaryKromDefinable`: definability by one unary (arity-`1`) SO∃-Krom
  sentence over `language L`.
* `Cslib.Logic.FO.Ordered.reachComplSentence`, `Cslib.Logic.FO.Ordered.stReachComplSentence`:
  three-clause quantifier-free unary SO∃-Krom witnesses for `Reachᶜ` and `STReachᶜ`.

## Main results

* `Cslib.Logic.FO.Ordered.TCDefinable.of_krom`, `Cslib.Logic.FO.Ordered.KromDefinable.tcDefinable`:
  SO∃-Krom definable queries are FO(TC) definable.
* `Cslib.Logic.FO.Ordered.KromDefinable.of_fullTupleInterpretation`: full-tuple interpretations
  pull back SO∃-Krom definability.
* `Cslib.Logic.FO.Ordered.unaryKromDefinable_compl_Reach`,
  `Cslib.Logic.FO.Ordered.unaryKromDefinable_compl_STReach`: `Reachᶜ` and `STReachᶜ` are unary
  (and quantifier-free) SO∃-Krom definable.

## References

* [E. Grädel, *Finite Model Theory and Descriptive Complexity*][Gradel2007], §3.2.4,
  Definition 3.2.21, Example 3.2.22, and Theorem 3.2.24 (Springer 2007 page numbers unverified),
  for SO∃-Krom (with arbitrary first-order guards over ordered structures) and reachability
  complement.
* [E. Grädel, *Capturing complexity classes by fragments of second-order logic*][Gradel1992],
  for SO∃-Krom = NL over successor structures (consulted through its abstract only;
  quantifier-free guard details and section/theorem locators are unverified).
* [N. Immerman, *Descriptive Complexity*][Immerman1999], Section 1.2 (Provisos 1.14–1.15) and
  Section 3.3 (`REACH`).
-/

public section

open FirstOrder Language

namespace Cslib.Logic.FO.Ordered

variable {L : Language}

/-- Ordered `SO∃-Krom` definability with arbitrary finite relation-variable arities and arbitrary
first-order guards over `language L` (input relations, `=`, `≤`, `BIT`, and the constants `0`,
`1`, `max`; Immerman's Provisos 1.14–1.15). Only the clause *shape* matches [Gradel2007, §3.2.4,
Definition 3.2.21]; the guard *vocabulary* is richer than `FO[<]` because `BIT` is not
first-order definable from `<`. Neither the BIT-free form (guards over `≤` only) nor the
quantifier-free successor form attributed to [Gradel1992] is proved here. -/
@[expose] def KromDefinable (K : Query L) : Prop :=
  ∃ Φ : ESO.Krom.Sentence (language L), ∀ M : Structure L, M ∈ K ↔ Φ.Realize M

/-- Monadic/unary `SO∃-Krom` definability over `language L` (every existentially quantified
relation variable has arity `1`). -/
@[expose] def UnaryKromDefinable (K : Query L) : Prop :=
  ∃ Φ : ESO.Krom.Sentence (language L), Φ.IsUnary ∧ ∀ M : Structure L, M ∈ K ↔ Φ.Realize M

/-- Unary SO∃-Krom definability implies general SO∃-Krom definability. -/
theorem UnaryKromDefinable.kromDefinable {K : Query L} (hK : UnaryKromDefinable K) :
    KromDefinable K :=
  let ⟨Φ, _, hΦ⟩ := hK
  ⟨Φ, hΦ⟩

/-- **SO∃-Krom sentences define FO(TC) queries.** Every query defined by an SO∃-Krom sentence over
the ordered vocabulary is `TCDefinable`, using the distinct numeric constants `0` and `1` for
literal tagging. -/
theorem TCDefinable.of_krom {K : Query L} (Φ : ESO.Krom.Sentence (language L))
    (hΦ : ∀ M : Structure L, M ∈ K ↔ Φ.Realize M) : TCDefinable K := by
  obtain ⟨φ, hφ⟩ := Φ.exists_tc_realize_iff (M := fun M : Structure L => Fin M.size)
    (zero L) (one L) fun _ => realize_zero_ne_one _
  exact ⟨φ, fun M => (hΦ M).trans (hφ M).symm⟩

/-- **SO∃-Krom definable queries are FO(TC) definable.** -/
theorem KromDefinable.tcDefinable {K : Query L} (hK : KromDefinable K) : TCDefinable K := by
  obtain ⟨Φ, hΦ⟩ := hK
  exact TCDefinable.of_krom Φ hΦ

/-- **Full-tuple ordered interpretations pull back SO∃-Krom definability.** -/
theorem KromDefinable.of_fullTupleInterpretation {L' : Language} [L'.IsRelational] {k : ℕ}
    (hk : 0 < k) (I : FullTupleInterpretation L L' k) {K : Query L} {K' : Query L'}
    (hK' : KromDefinable K')
    (hred : ∀ M : Structure L,
      M ∈ K ↔ I.toDomainInterpretation.map (I.admissible_toDomainInterpretation hk) M ∈ K') :
    KromDefinable K := by
  obtain ⟨Φ, hΦ⟩ := hK'
  refine ⟨I.onKromSentence Φ, fun M => ?_⟩
  exact (hred M).trans ((hΦ _).trans (I.realize_onKromSentence_map hk Φ M).symm)

/-! ### Unary quantifier-free SO∃-Krom witnesses for `Reachᶜ` and `STReachᶜ` -/

/-- The unary relation-variable arity (`1`) used by the cut sentences for `Reachᶜ` and
`STReachᶜ`. -/
private abbrev cutArity : Unit → ℕ := fun _ => 1

/-- The three unary Krom clauses of a cut sentence. -/
private def cutClauses (srcGuard tgtGuard : (language L).Formula (Fin 1))
    (edgeGuard : (language L).Formula (Fin 2)) : List (ESO.Krom.Clause (language L) cutArity) :=
  [ ⟨1, srcGuard, some ⟨⟨(), ![0]⟩, true⟩, none⟩,
    ⟨2, edgeGuard, some ⟨⟨(), ![0]⟩, false⟩, some ⟨⟨(), ![1]⟩, true⟩⟩,
    ⟨1, tgtGuard, some ⟨⟨(), ![0]⟩, false⟩, none⟩ ]

/-- Generic three-clause unary SO∃-Krom cut sentence:
`src x → U x`, `edge x y → ¬U x ∨ U y`, and `tgt x → ¬U x`. -/
private def cutSentence (srcGuard tgtGuard : (language L).Formula (Fin 1))
    (edgeGuard : (language L).Formula (Fin 2)) : ESO.Krom.Sentence (language L) where
  Var := Unit
  arity := cutArity
  clauses := cutClauses srcGuard tgtGuard edgeGuard

private theorem isQF_cutSentence {srcGuard tgtGuard : (language L).Formula (Fin 1)}
    {edgeGuard : (language L).Formula (Fin 2)}
    (hs : srcGuard.IsQF) (he : edgeGuard.IsQF) (ht : tgtGuard.IsQF) :
    (cutSentence srcGuard tgtGuard edgeGuard).IsQF := by
  change ∀ C ∈ cutClauses srcGuard tgtGuard edgeGuard, C.guard.IsQF
  simp only [cutClauses, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨hs, he, ht⟩

/-- A unary cut sentence holds in `M` iff no `srcGuard`-element can reach a `tgtGuard`-element
along `edgeGuard`. -/
private theorem realize_cutSentence {srcGuard tgtGuard : (language L).Formula (Fin 1)}
    {edgeGuard : (language L).Formula (Fin 2)} (M : Structure L) :
    (cutSentence srcGuard tgtGuard edgeGuard).Realize M ↔
      ¬ ∃ s t : Fin M.size, srcGuard.Realize ![s] ∧ tgtGuard.Realize ![t] ∧
        Relation.ReflTransGen (fun a b => edgeGuard.Realize ![a, b]) s t := by
  have hcomp1 {k : ℕ} (v : Fin k → Fin M.size) (i : Fin k) : v ∘ ![i] = ![v i] :=
    funext fun j => (Fin.eq_zero j).symm ▸ rfl
  have hvec1 (v : Fin 1 → Fin M.size) : v = ![v 0] :=
    funext fun j => (Fin.eq_zero j).symm ▸ rfl
  have hvec2 (v : Fin 2 → Fin M.size) : v = ![v 0, v 1] :=
    funext fun j => by
      fin_cases j
      · rfl
      · rfl
  constructor
  · rintro ⟨R, hR⟩ ⟨s, t, hs, ht, hpath⟩
    let R' : Unit → Set (Fin 1 → Fin M.size) := R
    change ∀ C ∈ cutClauses srcGuard tgtGuard edgeGuard, C.Holds R' at hR
    simp only [cutClauses, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hR
    obtain ⟨hsrc, hstep, htgt⟩ := hR
    have hsU : ![s] ∈ R' () := by
      simpa only [Option.elim_some, Option.elim_none, or_false, ESO.Krom.Lit.Holds, ↓reduceIte,
        ESO.Horn.Atom.Holds, hcomp1, Matrix.cons_val_zero] using hsrc ![s] hs
    have hclosed : ∀ {x y : Fin M.size},
        Relation.ReflTransGen (fun a b => edgeGuard.Realize ![a, b]) x y →
        ![x] ∈ R' () → ![y] ∈ R' () := by
      intro x y hxy hx
      induction hxy with
      | refl => exact hx
      | @tail a b _ hab ih =>
        have h := hstep ![a, b] hab
        simp only [Option.elim_some, ESO.Krom.Lit.Holds, Bool.false_eq_true, ↓reduceIte,
          ESO.Horn.Atom.Holds, hcomp1, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at h
        exact h.resolve_left (not_not.mpr ih)
    have hnot := htgt ![t] ht
    simp only [Option.elim_some, Option.elim_none, or_false, ESO.Krom.Lit.Holds, Bool.false_eq_true,
      ↓reduceIte, ESO.Horn.Atom.Holds, hcomp1, Matrix.cons_val_zero] at hnot
    exact hnot (hclosed hpath hsU)
  · intro hnot
    refine ⟨fun _ => ({x : Fin 1 → Fin M.size | ∃ s : Fin M.size, srcGuard.Realize ![s] ∧
      Relation.ReflTransGen (fun a b => edgeGuard.Realize ![a, b]) s (x 0)} :
        Set (Fin 1 → Fin M.size)), ?_⟩
    change ∀ C ∈ cutClauses srcGuard tgtGuard edgeGuard, C.Holds _
    simp only [cutClauses, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    refine ⟨fun v hv => Or.inl ⟨v 0, hvec1 v ▸ hv, .refl⟩, fun v hv => ?_, fun v hv => ?_⟩
    · by_cases h0 : ∃ s : Fin M.size, srcGuard.Realize ![s] ∧
          Relation.ReflTransGen (fun a b => edgeGuard.Realize ![a, b]) s (v 0)
      · rcases h0 with ⟨s, hs, hpath⟩
        exact Or.inr ⟨s, hs, hpath.tail (hvec2 v ▸ hv)⟩
      · exact Or.inl h0
    · refine Or.inl ?_
      rintro ⟨s, hs, hpath⟩
      exact hnot ⟨s, v 0, hs, hvec1 v ▸ hv, hpath⟩

/-- The three-clause quantifier-free unary SO∃-Krom sentence defining `Reachᶜ`:
`x = 0 → U x`, `adj x y → ¬U x ∨ U y`, and `x = max → ¬U x`. -/
noncomputable def reachComplSentence : ESO.Krom.Sentence (language Language.graph) :=
  cutSentence
    (Term.equal (.var 0) (zero Language.graph))
    (Term.equal (.var 0) (max Language.graph))
    (Relations.formula₂
      ((LHom.sumInl : Language.graph →ᴸ language Language.graph).onRelation Language.adj)
      (.var 0) (.var 1))

/-- `reachComplSentence` uses only unary (`arity = 1`) second-order relation variables. -/
theorem isUnary_reachComplSentence : reachComplSentence.IsUnary := fun _ => rfl

/-- Every clause guard of `reachComplSentence` is quantifier-free. -/
theorem isQF_reachComplSentence : reachComplSentence.IsQF :=
  isQF_cutSentence (BoundedFormula.IsAtomic.equal _ _).isQF
    (BoundedFormula.IsAtomic.rel _ _).isQF (BoundedFormula.IsAtomic.equal _ _).isQF

/-- **Cut characterization of `Reachᶜ`**: `reachComplSentence` holds in `M` iff `M ∉ Reach`. -/
theorem realize_reachComplSentence (M : Structure Language.graph) :
    reachComplSentence.Realize M ↔ M ∈ Reachᶜ := by
  rw [reachComplSentence, realize_cutSentence, Set.mem_compl_iff]
  have hedge : (fun a b : Fin M.size => (Relations.formula₂
      ((LHom.sumInl : Language.graph →ᴸ language Language.graph).onRelation Language.adj)
      (.var 0) (.var 1) : (language Language.graph).Formula (Fin 2)).Realize ![a, b]) =
      graphAdj M := by
    funext a b
    simp only [Formula.realize_rel₂, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rfl
  rw [hedge]
  refine not_congr ⟨?_, fun h => ⟨0, M.maxElem, ?_, ?_, h⟩⟩
  · rintro ⟨s, t, hs, ht, hpath⟩
    simp only [Formula.realize_equal, Term.realize_var, Matrix.cons_val_zero, Fin.ext_iff,
      realize_zero_val, realize_max_val] at hs ht
    rw [show s = 0 from Fin.ext hs, show t = M.maxElem from Fin.ext ht] at hpath
    exact hpath
  · simp only [Formula.realize_equal, Term.realize_var, Matrix.cons_val_zero, Fin.ext_iff,
      realize_zero_val, Fin.val_zero]
  · simp only [Formula.realize_equal, Term.realize_var, Matrix.cons_val_zero, Fin.ext_iff,
      realize_max_val]

/-- **`Reachᶜ` is unary SO∃-Krom definable.** -/
theorem unaryKromDefinable_compl_Reach : UnaryKromDefinable Reachᶜ :=
  ⟨reachComplSentence, isUnary_reachComplSentence, fun M => (realize_reachComplSentence M).symm⟩

/-- **`Reachᶜ` is SO∃-Krom definable.** -/
theorem kromDefinable_compl_Reach : KromDefinable Reachᶜ :=
  unaryKromDefinable_compl_Reach.kromDefinable

/-- The three-clause quantifier-free unary SO∃-Krom sentence defining `STReachᶜ`:
`source x → U x`, `adj x y → ¬U x ∨ U y`, and `target x → ¬U x`. -/
noncomputable def stReachComplSentence : ESO.Krom.Sentence (language stGraphLanguage) :=
  cutSentence
    (Relations.formula₁
      ((LHom.sumInl : stGraphLanguage →ᴸ language stGraphLanguage).onRelation (.inr .source))
      (.var 0))
    (Relations.formula₁
      ((LHom.sumInl : stGraphLanguage →ᴸ language stGraphLanguage).onRelation (.inr .target))
      (.var 0))
    (Relations.formula₂
      ((LHom.sumInl : stGraphLanguage →ᴸ language stGraphLanguage).onRelation (.inl .adj))
      (.var 0) (.var 1))

/-- `stReachComplSentence` uses only unary (`arity = 1`) second-order relation variables. -/
theorem isUnary_stReachComplSentence : stReachComplSentence.IsUnary := fun _ => rfl

/-- Every clause guard of `stReachComplSentence` is quantifier-free. -/
theorem isQF_stReachComplSentence : stReachComplSentence.IsQF :=
  isQF_cutSentence (BoundedFormula.IsAtomic.rel _ _).isQF
    (BoundedFormula.IsAtomic.rel _ _).isQF (BoundedFormula.IsAtomic.rel _ _).isQF

/-- **Cut characterization of `STReachᶜ`**: `stReachComplSentence` holds in `M` iff
`M ∉ STReach`. -/
theorem realize_stReachComplSentence (M : Structure stGraphLanguage) :
    stReachComplSentence.Realize M ↔ M ∈ STReachᶜ := by
  rw [stReachComplSentence, realize_cutSentence, Set.mem_compl_iff]
  exact not_congr (exists₂_congr fun s t => by
    simp only [Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rfl)

/-- **`STReachᶜ` is unary SO∃-Krom definable.** -/
theorem unaryKromDefinable_compl_STReach : UnaryKromDefinable STReachᶜ :=
  ⟨stReachComplSentence, isUnary_stReachComplSentence,
    fun M => (realize_stReachComplSentence M).symm⟩

end Cslib.Logic.FO.Ordered
