/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Computability.WordRewrite
public import CslibFrontier.Foundations.TermRewriting.CriticalPair
import Cslib.Foundations.Relation.Termination
import CslibFrontier.Foundations.TermRewriting.Termination

/-!
# String Rewriting (Semi-Thue Systems) as Monadic Term Rewriting

This module bridges Frontier's finite-word rewriting (`Cslib.PostCorrespondence.Domino` and
`Cslib.PostCorrespondence.Rewrites`) with first-order term rewriting (`Cslib.TermRewriting.Step`),
realizing string rewriting / semi-Thue systems as monadic (purely unary) term rewriting systems
[Jantzen1997, Baader1998].

Each letter `a : α` becomes a unary function symbol of `monadicLang α`, a word `a₁ ⋯ aₙ` becomes
the nested unary application `wordToTerm [a₁, …, aₙ] t = a₁(⋯(aₙ(t))⋯)`, and a domino `d`
becomes the single-variable rule `wordRule d : d.top(x) → d.bottom(x)`. Because `monadicLang α`
has no symbols of arity `≠ 1`, every term decomposes uniquely into a prefix word and a leaf
variable (`wordEquivTerm : List α × β ≃ (monadicLang α).Term β`), and `Step (wordRules R)`
preserves the leaf variable while acting identically to `PostCorrespondence.Rewrites R` on the word
component—unconditionally, including for empty-LHS (inserting) rules `d.top = []`.

Consequently, multi-step rewriting, equational equivalence, joinability, normal forms, local
confluence, confluence, termination, and convergence transfer directly between `Rewrites R` and
`Step (wordRules R)`, bringing the critical-pair theorem, computable `criticalPairsOfList`, and
Newman's lemma to bear on semi-Thue systems.

## Main definitions

* `Cslib.TermRewriting.monadicLang`: the purely unary first-order language over an alphabet `α`.
* `Cslib.TermRewriting.wordToTerm`, `Cslib.TermRewriting.termToWord`,
  `Cslib.TermRewriting.wordEquivTerm`: word-to-term encoding and its exact equivalence with
  `List α × β`.
* `Cslib.TermRewriting.wordRule`, `Cslib.TermRewriting.wordRules`: translation of
  `PostCorrespondence.Domino` rules into `Rule (monadicLang α) Unit`.

## Main results

* `Cslib.TermRewriting.wordToTerm_injective`: injectivity of `wordToTerm · t` for any base term
  `t`.
* `Cslib.TermRewriting.step_wordRules_iff`,
  `Cslib.TermRewriting.step_wordRules_wordToTerm_var_iff`,
  `Cslib.TermRewriting.step_wordRules_of_rewrites`: exact single-step equivalence between
  `Step (wordRules R)` and `PostCorrespondence.Rewrites R`, plus lifting over arbitrary base terms.
* `Cslib.TermRewriting.reflTransGen_step_wordRules_iff`,
  `Cslib.TermRewriting.eqvGen_step_wordRules_iff`,
  `Cslib.TermRewriting.join_reflTransGen_step_wordRules_iff`,
  `Cslib.TermRewriting.normal_step_wordRules_iff`: transfer of transitive-reflexive closure,
  equational equivalence, joinability, and normal forms.
* `Cslib.TermRewriting.locallyConfluent_step_wordRules_iff`,
  `Cslib.TermRewriting.confluent_step_wordRules_iff`,
  `Cslib.TermRewriting.terminating_step_wordRules_iff`,
  `Cslib.TermRewriting.convergent_step_wordRules_iff`: exact transfer of rewriting properties for
  any nonempty variable type `β`.
* `Cslib.TermRewriting.locallyConfluent_rewrites_iff_criticalPairs_joinable`,
  `Cslib.TermRewriting.confluent_rewrites_iff_criticalPairs_joinable`,
  `Cslib.TermRewriting.confluent_rewrites_of_terminating_of_criticalPairsOfList`: direct
  critical-pair and Newman confluence criteria for semi-Thue / `WordRewrite` systems.

## References

* [F. Baader, T. Nipkow, *Term Rewriting and All That*][Baader1998]
* [M. Jantzen, *Basics of Term Rewriting*][Jantzen1997]
-/

public section

namespace Cslib.TermRewriting

open FirstOrder FirstOrder.Language Relation Cslib.PostCorrespondence

universe u w w'

variable {α : Type u} {β : Type w} {γ : Type w'}

/-! ### Monadic Language and Word–Term Encoding -/

/-- The purely unary first-order language over an alphabet `α`: each letter `a : α` is a unary
function symbol, and there are no symbols of any other arity or relation symbols. -/
abbrev monadicLang (α : Type u) : FirstOrder.Language.{u, 0} where
  Functions
    | 1 => α
    | _ => PEmpty
  Relations _ := PEmpty

/-- Decidable equality on function symbols of `monadicLang α` whenever `α` has `DecidableEq`. -/
instance instDecidableEqMonadicLangFunctions [DecidableEq α] :
    ∀ n, DecidableEq ((monadicLang α).Functions n)
  | 1 => inferInstanceAs (DecidableEq α)
  | 0 | _ + 2 => inferInstanceAs (DecidableEq PEmpty)

/-- Encode a word `a₁ ⋯ aₙ` as the nested unary application `a₁(⋯(aₙ(t))⋯)` over `monadicLang α`. -/
@[expose] def wordToTerm : List α → (monadicLang α).Term β → (monadicLang α).Term β
  | [], t => t
  | a :: w, t => Term.func (l := 1) a ![wordToTerm w t]

@[simp] theorem wordToTerm_nil (t : (monadicLang α).Term β) : wordToTerm [] t = t := rfl

@[simp] theorem wordToTerm_cons (a : α) (w : List α) (t : (monadicLang α).Term β) :
    wordToTerm (a :: w) t = Term.func (l := 1) a ![wordToTerm w t] := rfl

@[simp] theorem wordToTerm_append (u v : List α) (t : (monadicLang α).Term β) :
    wordToTerm (u ++ v) t = wordToTerm u (wordToTerm v t) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih]

@[simp] theorem subst_wordToTerm (w : List α) (t : (monadicLang α).Term β)
    (σ : β → (monadicLang α).Term γ) :
    (wordToTerm w t).subst σ = wordToTerm w (t.subst σ) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [wordToTerm_cons, Term.subst]
    congr 1
    funext ⟨j, hj⟩
    match j, hj with
    | 0, _ => exact ih

@[simp] theorem relabel_wordToTerm (w : List α) (t : (monadicLang α).Term β) (f : β → γ) :
    (wordToTerm w t).relabel f = wordToTerm w (t.relabel f) := by
  simpa only [relabel_eq_subst] using subst_wordToTerm w t (fun x => .var (f x))

@[simp] theorem termVars_wordToTerm (w : List α) (t : (monadicLang α).Term β) :
    termVars (wordToTerm w t) = termVars t := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    ext x
    simp [termVars_func, ih]

/-- Decode any term over `monadicLang α` into its prefix word and unique leaf variable. -/
@[expose] def termToWord : (monadicLang α).Term β → List α × β
  | .var x => ([], x)
  | @Term.func _ _ 1 a ts =>
    let p := termToWord (ts 0)
    (a :: p.1, p.2)
  | @Term.func _ _ 0 f _ => PEmpty.elim f
  | @Term.func _ _ (_ + 2) f _ => PEmpty.elim f

@[simp] theorem termToWord_var (x : β) :
    termToWord (α := α) (.var x) = ([], x) := rfl

@[simp] theorem termToWord_wordToTerm (w : List α) (t : (monadicLang α).Term β) :
    termToWord (wordToTerm w t) = (w ++ (termToWord t).1, (termToWord t).2) := by
  induction w with
  | nil => simp
  | cons a w ih => simp [termToWord, ih]

/-- Every term over `monadicLang α` equals `wordToTerm` of its decoded word and leaf variable. -/
theorem wordToTerm_termToWord (t : (monadicLang α).Term β) :
    wordToTerm (termToWord t).1 (.var (termToWord t).2) = t := by
  induction t with
  | var _ => rfl
  | @func n f ts ih =>
    match n, f with
    | 1, a =>
      simp only [termToWord, wordToTerm_cons, ih 0]
      congr 1
      funext ⟨j, hj⟩
      match j, hj with
      | 0, _ => rfl

/-- Exact equivalence between pairs `(word, leaf variable)` and terms over `monadicLang α`. -/
@[expose] def wordEquivTerm : List α × β ≃ (monadicLang α).Term β where
  toFun p := wordToTerm p.1 (.var p.2)
  invFun := termToWord
  left_inv _ := by simp
  right_inv := wordToTerm_termToWord

/-- Prepending a word to any fixed base term `t` is injective. -/
theorem wordToTerm_injective (t : (monadicLang α).Term β) :
    Function.Injective (fun w : List α => wordToTerm w t) := by
  intro u v huv
  have h := congrArg (fun s => (termToWord s).1) huv
  simp only [termToWord_wordToTerm] at h
  exact List.append_cancel_right h

/-! ### Monadic Contexts and Semi-Thue Rewrite Rules -/

private def contextWord : Context (monadicLang α) β → List α
  | .hole => []
  | @Context.func _ _ 1 a _ ctx _ => a :: contextWord ctx
  | @Context.func _ _ 0 f _ _ _ => PEmpty.elim f
  | @Context.func _ _ (_ + 2) f _ _ _ => PEmpty.elim f

private theorem context_fill_eq_wordToTerm (c : Context (monadicLang α) β)
    (t : (monadicLang α).Term β) : c.fill t = wordToTerm (contextWord c) t := by
  induction c with
  | hole => rfl
  | @func n f i ctx args ih =>
    match n, f, i with
    | 1, a, ⟨0, _⟩ =>
      simp only [Context.fill_func, contextWord, wordToTerm_cons, ih]
      congr 1
      funext ⟨j, hj⟩
      match j, hj with
      | 0, _ => rfl

private def wordContext (dummy : (monadicLang α).Term β) :
    List α → Context (monadicLang α) β
  | [] => .hole
  | a :: p => .func (n := 1) a 0 (wordContext dummy p) ![dummy]

private theorem wordContext_fill (dummy : (monadicLang α).Term β) (p : List α)
    (t : (monadicLang α).Term β) : (wordContext dummy p).fill t = wordToTerm p t := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [wordContext, Context.fill_func, wordToTerm_cons]
    congr 1
    funext ⟨j, hj⟩
    match j, hj with
    | 0, _ => exact ih

/-- Translate a domino (semi-Thue rule) `d` into the monadic first-order rewrite rule
`d.top(x) → d.bottom(x)` over a single variable `() : Unit`. -/
@[expose] def wordRule (d : Domino α) : Rule (monadicLang α) Unit :=
  ⟨wordToTerm d.top (.var ()), wordToTerm d.bottom (.var ())⟩

/-- The set of monadic first-order rewrite rules induced by a semi-Thue rule predicate `R`. -/
@[expose] def wordRules (R : Domino α → Prop) : Set (Rule (monadicLang α) Unit) :=
  wordRule '' {d | R d}

/-- For a finite domino list `D`, `wordRules (· ∈ D)` coincides with `{r | r ∈ D.map wordRule}`. -/
theorem wordRules_mem_list (D : List (Domino α)) :
    wordRules (· ∈ D) = {r | r ∈ D.map wordRule} := by
  ext r
  simp [wordRules]

/-! ### Exact Step, Closure, and Property Equivalences -/

/-- Exact single-step equivalence: `Step (wordRules R)` relates two monadic terms if and only if
they share the same leaf variable and their prefix words are related by a single
`PostCorrespondence.Rewrites R` step (unconditionally, including for empty-LHS rules). -/
theorem step_wordRules_iff {R : Domino α → Prop} {s t : (monadicLang α).Term β} :
    Step (wordRules R) s t ↔
      (termToWord s).2 = (termToWord t).2 ∧
        Rewrites R (termToWord s).1 (termToWord t).1 := by
  rw [step_iff_exists_context]
  constructor
  · rintro ⟨r, ⟨d, hd, rfl⟩, c, σ, rfl, rfl⟩
    refine ⟨?_, contextWord c, d, (termToWord (σ ())).1, hd, ?_, ?_⟩ <;>
      simp [wordRule, context_fill_eq_wordToTerm, List.append_assoc]
  · rintro ⟨hvar, p, d, w, hd, hs, ht⟩
    refine ⟨wordRule d, ⟨d, hd, rfl⟩, wordContext s p,
      fun _ => wordToTerm w (.var (termToWord s).2), ?_, ?_⟩
    · rw [wordContext_fill, wordRule, subst_wordToTerm, Term.subst, ← wordToTerm_append,
        ← wordToTerm_append, ← hs, wordToTerm_termToWord]
    · rw [wordContext_fill, wordRule, subst_wordToTerm, Term.subst, ← wordToTerm_append,
        ← wordToTerm_append, ← ht, hvar, wordToTerm_termToWord]

/-- Single-step equivalence on word encodings anchored at a variable `x : β`. -/
theorem step_wordRules_wordToTerm_var_iff {R : Domino α → Prop} {u v : List α} {x : β} :
    Step (wordRules R) (wordToTerm u (.var x)) (wordToTerm v (.var x)) ↔ Rewrites R u v := by
  simp [step_wordRules_iff]

/-- Every single-step word rewrite lifts to a monadic term rewrite step over any base term `t`. -/
theorem step_wordRules_of_rewrites {R : Domino α → Prop} {u v : List α}
    (t : (monadicLang α).Term β) (h : Rewrites R u v) :
    Step (wordRules R) (wordToTerm u t) (wordToTerm v t) := by
  rw [step_wordRules_iff]
  simp only [termToWord_wordToTerm, true_and]
  exact h.append_right (termToWord t).1

/-- Multi-step rewriting equivalence between `Step (wordRules R)` and `Rewrites R`. -/
theorem reflTransGen_step_wordRules_iff {R : Domino α → Prop} {s t : (monadicLang α).Term β} :
    ReflTransGen (Step (wordRules R)) s t ↔
      (termToWord s).2 = (termToWord t).2 ∧
        ReflTransGen (Rewrites R) (termToWord s).1 (termToWord t).1 := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨rfl, .refl⟩
    | tail _ hstep ih =>
      obtain ⟨hvar, hrew⟩ := step_wordRules_iff.mp hstep
      exact ⟨ih.1.trans hvar, ih.2.tail hrew⟩
  · rintro ⟨hvar, hrew⟩
    rw [← wordToTerm_termToWord s, ← wordToTerm_termToWord t, ← hvar]
    exact ReflTransGen.lift (fun w => wordToTerm w (.var (termToWord s).2))
      (fun _ _ h => step_wordRules_wordToTerm_var_iff.mpr h) _ _ hrew

/-- Equational-closure equivalence between `Step (wordRules R)` and `Rewrites R`. -/
theorem eqvGen_step_wordRules_iff {R : Domino α → Prop} {s t : (monadicLang α).Term β} :
    EqvGen (Step (wordRules R)) s t ↔
      (termToWord s).2 = (termToWord t).2 ∧
        EqvGen (Rewrites R) (termToWord s).1 (termToWord t).1 := by
  constructor
  · intro h
    have hq := congrArg (Quot.lift
      (fun u : (monadicLang α).Term β => ((termToWord u).2, Quot.mk (Rewrites R) (termToWord u).1))
      fun _ _ hs => Prod.ext (step_wordRules_iff.mp hs).1
        (Quot.sound (step_wordRules_iff.mp hs).2)) (Quot.eqvGen_sound h)
    exact ⟨congrArg Prod.fst hq, Quot.eqvGen_exact (congrArg Prod.snd hq)⟩
  · rintro ⟨hvar, heqv⟩
    rw [← wordToTerm_termToWord s, ← wordToTerm_termToWord t, ← hvar]
    exact Quot.eqvGen_exact <| congrArg (Quot.lift
      (fun w => Quot.mk (Step (wordRules R)) (wordToTerm w (.var (termToWord s).2)))
      fun _ _ hr => Quot.sound (step_wordRules_wordToTerm_var_iff.mpr hr)) (Quot.eqvGen_sound heqv)

/-- Multi-step joinability equivalence between `Step (wordRules R)` and `Rewrites R`. -/
theorem join_reflTransGen_step_wordRules_iff {R : Domino α → Prop}
    {s t : (monadicLang α).Term β} :
    Join (ReflTransGen (Step (wordRules R))) s t ↔
      (termToWord s).2 = (termToWord t).2 ∧
        Join (ReflTransGen (Rewrites R)) (termToWord s).1 (termToWord t).1 := by
  constructor
  · rintro ⟨w, hsw, htw⟩
    obtain ⟨hvs, hrs⟩ := reflTransGen_step_wordRules_iff.mp hsw
    obtain ⟨hvt, hrt⟩ := reflTransGen_step_wordRules_iff.mp htw
    exact ⟨hvs.trans hvt.symm, (termToWord w).1, hrs, hrt⟩
  · rintro ⟨hvar, w, hsw, htw⟩
    refine ⟨wordToTerm w (.var (termToWord s).2), ?_, ?_⟩
    · exact reflTransGen_step_wordRules_iff.mpr ⟨by simp, by simpa using hsw⟩
    · exact reflTransGen_step_wordRules_iff.mpr ⟨by simpa using hvar.symm, by simpa using htw⟩

/-- Normal-form equivalence between `Step (wordRules R)` and `Rewrites R`. -/
theorem normal_step_wordRules_iff {R : Domino α → Prop} {s : (monadicLang α).Term β} :
    Normal (Step (wordRules R)) s ↔ Normal (Rewrites R) (termToWord s).1 := by
  constructor
  · intro hn ⟨v, hv⟩
    exact hn ⟨wordToTerm v (.var (termToWord s).2),
      step_wordRules_iff.mpr ⟨by simp, by simpa using hv⟩⟩
  · intro hn ⟨t, ht⟩
    exact hn ⟨(termToWord t).1, (step_wordRules_iff.mp ht).2⟩

/-- Local confluence transfers equivalently between `Step (wordRules R)` and `Rewrites R` for every
nonempty variable type `β`. -/
theorem locallyConfluent_step_wordRules_iff [Nonempty β] {R : Domino α → Prop} :
    LocallyConfluent (Step (β := β) (wordRules R)) ↔ LocallyConfluent (Rewrites R) := by
  obtain ⟨x⟩ := ‹Nonempty β›
  constructor
  · intro hlc u v₁ v₂ h₁ h₂
    simpa using (join_reflTransGen_step_wordRules_iff.mp
      (hlc (step_wordRules_wordToTerm_var_iff (x := x).mpr h₁)
        (step_wordRules_wordToTerm_var_iff (x := x).mpr h₂))).2
  · intro hlc s t₁ t₂ h₁ h₂
    obtain ⟨hv₁, hr₁⟩ := step_wordRules_iff.mp h₁
    obtain ⟨hv₂, hr₂⟩ := step_wordRules_iff.mp h₂
    exact join_reflTransGen_step_wordRules_iff.mpr ⟨hv₁.symm.trans hv₂, hlc hr₁ hr₂⟩

/-- Confluence transfers equivalently between `Step (wordRules R)` and `Rewrites R` for every
nonempty variable type `β`. -/
theorem confluent_step_wordRules_iff [Nonempty β] {R : Domino α → Prop} :
    Confluent (Step (β := β) (wordRules R)) ↔ Confluent (Rewrites R) := by
  obtain ⟨x⟩ := ‹Nonempty β›
  constructor
  · intro hc u v₁ v₂ h₁ h₂
    have hlift {w₁ w₂ : List α} (h : ReflTransGen (Rewrites R) w₁ w₂) :
        ReflTransGen (Step (wordRules R)) (wordToTerm w₁ (.var x)) (wordToTerm w₂ (.var x)) := by
      simpa [reflTransGen_step_wordRules_iff] using h
    simpa using (join_reflTransGen_step_wordRules_iff.mp (hc (hlift h₁) (hlift h₂))).2
  · intro hc s t₁ t₂ h₁ h₂
    obtain ⟨hv₁, hr₁⟩ := reflTransGen_step_wordRules_iff.mp h₁
    obtain ⟨hv₂, hr₂⟩ := reflTransGen_step_wordRules_iff.mp h₂
    exact join_reflTransGen_step_wordRules_iff.mpr ⟨hv₁.symm.trans hv₂, hc hr₁ hr₂⟩

/-- Termination transfers equivalently between `Step (wordRules R)` and `Rewrites R` for every
nonempty variable type `β`. -/
theorem terminating_step_wordRules_iff [Nonempty β] {R : Domino α → Prop} :
    Terminating (Step (β := β) (wordRules R)) ↔ Terminating (Rewrites R) := by
  obtain ⟨x⟩ := ‹Nonempty β›
  constructor
  · intro hterm
    exact Subrelation.wf (fun h => step_wordRules_wordToTerm_var_iff.mpr h)
      (InvImage.wf (fun w => wordToTerm w (.var x)) hterm)
  · intro hterm
    exact Subrelation.wf (fun h => (step_wordRules_iff.mp h).2)
      (InvImage.wf (fun s => (termToWord s).1) hterm)

/-- Convergence (confluence and termination) transfers equivalently between `Step (wordRules R)`
and `Rewrites R` for every nonempty variable type `β`. -/
theorem convergent_step_wordRules_iff [Nonempty β] {R : Domino α → Prop} :
    Convergent (Step (β := β) (wordRules R)) ↔ Convergent (Rewrites R) :=
  and_congr confluent_step_wordRules_iff terminating_step_wordRules_iff

/-! ### Critical-Pair and Newman Confluence Criteria for Semi-Thue Systems -/

private theorem wordRules_vars_subset (R : Domino α → Prop) :
    ∀ r ∈ wordRules R, termVars r.rhs ⊆ termVars r.lhs := by
  rintro r ⟨d, -, rfl⟩
  simp [wordRule]

/-- **Critical-pair theorem for semi-Thue systems:** `PostCorrespondence.Rewrites R` is locally
confluent if and only if every critical pair of its monadic encoding `wordRules R` is joinable. -/
theorem locallyConfluent_rewrites_iff_criticalPairs_joinable {R : Domino α → Prop} :
    LocallyConfluent (Rewrites R) ↔
      ∀ t₁ t₂, IsCriticalPair (wordRules R) t₁ t₂ →
        Join (ReflTransGen (Step (wordRules R))) t₁ t₂ :=
  (locallyConfluent_step_wordRules_iff (β := Unit ⊕ Unit)).symm.trans
    (locallyConfluent_sum_iff_criticalPairs_joinable (wordRules_vars_subset R))

/-- **Knuth–Bendix confluence characterization for terminating semi-Thue systems:** a terminating
word-rewriting system `Rewrites R` is confluent if and only if all critical pairs of `wordRules R`
are joinable (via CSLib's Newman's lemma). -/
theorem confluent_rewrites_iff_criticalPairs_joinable {R : Domino α → Prop}
    (hterm : Terminating (Rewrites R)) :
    Confluent (Rewrites R) ↔
      ∀ t₁ t₂, IsCriticalPair (wordRules R) t₁ t₂ →
        Join (ReflTransGen (Step (wordRules R))) t₁ t₂ := by
  refine ⟨fun hc => locallyConfluent_rewrites_iff_criticalPairs_joinable.mp hc.to_locallyConfluent,
    fun hcp => LocallyConfluent.terminating_toConfluent
      (locallyConfluent_rewrites_iff_criticalPairs_joinable.mpr hcp) hterm⟩

/-- **Computable critical-pair confluence criterion for finite semi-Thue systems:** a terminating
finite domino system `D` is confluent whenever every critical pair enumerated by
`criticalPairsOfList (D.map wordRule)` has joinable underlying words under `Rewrites (· ∈ D)`. -/
theorem confluent_rewrites_of_terminating_of_criticalPairsOfList [DecidableEq α]
    {D : List (Domino α)} (hterm : Terminating (Rewrites (· ∈ D)))
    (hjoin : ∀ p ∈ criticalPairsOfList (D.map wordRule),
      Join (ReflTransGen (Rewrites (· ∈ D))) (termToWord p.1).1 (termToWord p.2).1) :
    Confluent (Rewrites (· ∈ D)) := by
  refine (confluent_rewrites_iff_criticalPairs_joinable hterm).mpr ?_
  rw [wordRules_mem_list]
  refine criticalPairs_joinable_of_criticalPairsOfList fun p hp => ?_
  have hcp : IsCriticalPair (wordRules (· ∈ D)) p.1 p.2 := by
    rw [wordRules_mem_list]
    exact isCriticalPair_of_mem_criticalPairsOfList hp
  obtain ⟨s, hs₁, hs₂⟩ := hcp.exists_peak
  have hvar : (termToWord p.1).2 = (termToWord p.2).2 :=
    (step_wordRules_iff.mp hs₁).1.symm.trans (step_wordRules_iff.mp hs₂).1
  rw [← wordRules_mem_list]
  exact join_reflTransGen_step_wordRules_iff.mpr ⟨hvar, hjoin p hp⟩

/-! ### Checked Semi-Thue Convergence Demonstration and Boundary Witnesses -/

section Examples

private def boolWordSystem : List (Domino Bool) :=
  [⟨[false, false], [false]⟩, ⟨[true, false], [false, true]⟩]

@[instance_reducible]
private noncomputable def boolWordStructure : (monadicLang Bool).Structure ℕ where
  funMap := fun {n} f a =>
    match n, f with
    | 1, false => a 0 + 1
    | 1, true => 2 * a 0
  RelMap := fun {_} r => PEmpty.elim r

private theorem boolWord_terminating :
    Terminating (Rewrites (· ∈ boolWordSystem)) := by
  refine (terminating_step_wordRules_iff (β := Unit)).mp ?_
  refine @terminating_of_strictlyMonotone _ _ _ _ boolWordStructure inferInstance (· < ·)
    Nat.lt_wfRel.wf ?_ _ ?_
  · intro n f a i x y hxy
    match n, f, i with
    | 1, false, ⟨0, _⟩ =>
      change Function.update a 0 x 0 + 1 < Function.update a 0 y 0 + 1
      simp only [Function.update_self]
      omega
    | 1, true, ⟨0, _⟩ =>
      change 2 * Function.update a 0 x 0 < 2 * Function.update a 0 y 0
      simp only [Function.update_self]
      omega
  · rintro r ⟨d, hd, rfl⟩ ρ
    simp only [Set.mem_ofPred_eq, boolWordSystem, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      simp only [wordRule, wordToTerm_cons, wordToTerm_nil, Term.realize,
        Structure.funMap, Matrix.cons_val_fin_one] <;>
      omega

private theorem unifyList_unary [DecidableEq α] [DecidableEq β] (a b : α)
    (s t : (monadicLang α).Term β)
    (rest : List ((monadicLang α).Term β × (monadicLang α).Term β)) :
    unifyList ((Term.func (l := 1) a ![s], Term.func (l := 1) b ![t]) :: rest) =
      if a = b then unifyList ((s, t) :: rest) else none := by
  refine (unifyList_func_func (L := monadicLang α) (m := 1) (n := 1) a ![s] b ![t] rest).trans ?_
  simp only [↓reduceDIte, List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero, List.ofFn_zero,
    List.cons_append, List.nil_append]
  split_ifs <;> rfl

private theorem unifyList_var_unary [DecidableEq α] [DecidableEq β] (x : β) (a : α)
    (s : (monadicLang α).Term β)
    (rest : List ((monadicLang α).Term β × (monadicLang α).Term β)) :
    unifyList ((.var x, Term.func (l := 1) a ![s]) :: rest) =
      if x ∈ s.varFinset then
        none
      else
        (unifyList (rest.map fun p =>
            (p.1.subst (singleSubst x (Term.func (l := 1) a ![s])),
              p.2.subst (singleSubst x (Term.func (l := 1) a ![s]))))).map
          (substComp · (singleSubst x (Term.func (l := 1) a ![s]))) := by
  refine (unifyList_var_func (L := monadicLang α) x (n := 1) a ![s] rest).trans ?_
  have hv : (Term.func (l := 1) a ![s] : (monadicLang α).Term β).varFinset = s.varFinset := by
    ext y
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨0, _⟩, hy⟩ => hy, fun hy => ⟨0, hy⟩⟩
  rw [hv]

private theorem replaceAt?_unary_zero_nil (a : α) (s u : (monadicLang α).Term β) :
    replaceAt? (Term.func (l := 1) a ![s]) [0] u = some (Term.func (l := 1) a ![u]) := by
  simp only [replaceAt?_func_cons, Nat.zero_lt_one, ↓reduceDIte, replaceAt?_nil, Option.map_some,
    Option.some.injEq]
  congr 1
  funext ⟨j, hj⟩
  match j, hj with
  | 0, _ => rfl

/-- Positive full-pipeline semi-Thue demonstration: the 2-rule system `{aa → a, ba → ab}` over
`Bool` terminates (via `terminating_of_strictlyMonotone` through `WordRewrite`), has its 2 critical
pairs enumerated by `criticalPairsOfList` and joined directly on words, and is therefore convergent
with unique normal forms for every word in `List Bool`. -/
private example :
    Convergent (Rewrites (· ∈ boolWordSystem)) ∧
      ∀ w : List Bool,
        ∃! n, ReflTransGen (Rewrites (· ∈ boolWordSystem)) w n ∧
          Normal (Rewrites (· ∈ boolWordSystem)) n := by
  have hconf : Confluent (Rewrites (· ∈ boolWordSystem)) := by
    refine confluent_rewrites_of_terminating_of_criticalPairsOfList boolWord_terminating
      fun p hp => ?_
    let r₁ := wordRule (⟨[false, false], [false]⟩ : Domino Bool)
    let r₂ := wordRule (⟨[true, false], [false, true]⟩ : Domino Bool)
    have hnv1 : nonVarPositions (r₁.lhs.relabel (Sum.inl : Unit → Unit ⊕ Unit)) =
        [ [], [0] ] := by
      simp [r₁, wordRule, nonVarPositions, List.finRange_succ]
    have hnv2 : nonVarPositions (r₂.lhs.relabel (Sum.inl : Unit → Unit ⊕ Unit)) =
        [ [], [0] ] := by
      simp [r₂, wordRule, nonVarPositions, List.finRange_succ]
    have hne : r₁ ≠ r₂ := by decide
    have hat0 (a : Bool) (s : (monadicLang Bool).Term (Unit ⊕ Unit)) :
        atPos? (Term.func (l := 1) a ![s]) [0] = some s := rfl
    change p ∈ criticalPairsOfList [r₁, r₂] at hp
    simp only [criticalPairsOfList, hnv1, hnv2, List.flatMap_cons, List.flatMap_nil,
      List.filterMap_cons, List.filterMap_nil, hne, hne.symm, true_and, false_and, ↓reduceIte,
      List.cons_ne_nil] at hp
    simp only [r₁, r₂, wordRule, relabel_wordToTerm, Term.relabel] at hp
    simp only [wordToTerm_cons, wordToTerm_nil, atPos?_nil, hat0,
      replaceAt?_unary_zero_nil, unify, unifyList_unary, unifyList_var_unary, unifyList_nil,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Term.varFinset, Finset.mem_singleton, reduceCtorEq, List.map_nil, Option.map_some,
      List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · simp only [Term.subst, substComp_apply, singleSubst, Function.update_self,
        termToWord, Matrix.cons_val_fin_one]
      exact ⟨[false, false], .refl, .refl⟩
    · simp only [Term.subst, substComp_apply, singleSubst, Function.update_self,
        termToWord, Matrix.cons_val_fin_one]
      have hba : Rewrites (· ∈ boolWordSystem) [true, false] [false, true] :=
        ⟨[], ⟨[true, false], [false, true]⟩, [],
          List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, rfl⟩
      have haba : Rewrites (· ∈ boolWordSystem) [false, true, false] [false, false, true] :=
        hba.append_left [false]
      have haab : Rewrites (· ∈ boolWordSystem) [false, false, true] [false, true] :=
        ⟨[], ⟨[false, false], [false]⟩, [true], List.mem_cons_self .., rfl, rfl⟩
      exact ⟨[false, true], .head haba (.single haab), .single hba⟩
  have hconv : Convergent (Rewrites (· ∈ boolWordSystem)) := ⟨hconf, boolWord_terminating⟩
  exact ⟨hconv, hconv.unique_normal⟩

/-- Boundary witness: empty-LHS (inserting) rules `d.top = []` fire identically on both sides of
`step_wordRules_wordToTerm_var_iff` (non-vacuous step `[true] → [true, false]`), whereas replacing
`.var x` by a non-variable base term `t` breaks the converse direction because a rule can overlap
into `t`. -/
private example :
    (Step (β := Unit) (wordRules (· = ⟨[], [false]⟩))
      (wordToTerm [true] (.var ())) (wordToTerm [true, false] (.var ())) ∧
        Rewrites (· = ⟨[], [false]⟩) [true] [true, false]) ∧
    Step (wordRules (· = ⟨[false, true], [true, true]⟩))
      (wordToTerm [false] (wordToTerm [true] (.var ())))
      (wordToTerm [true] (wordToTerm [true] (.var ()))) ∧
    ¬ Rewrites (· = ⟨[false, true], [true, true]⟩) [false] [true] := by
  have hempty : Rewrites (· = ⟨[], [false]⟩) [true] [true, false] :=
    ⟨[true], ⟨[], [false]⟩, [], rfl, rfl, rfl⟩
  refine ⟨⟨step_wordRules_wordToTerm_var_iff.mpr hempty, hempty⟩, ?_, ?_⟩
  · rw [← wordToTerm_append, ← wordToTerm_append, step_wordRules_wordToTerm_var_iff]
    exact ⟨[], ⟨[false, true], [true, true]⟩, [], rfl, rfl, rfl⟩
  · rintro ⟨p, d, s, rfl, hlen, -⟩
    have := congrArg List.length hlen
    simp only [List.length_cons, List.length_nil, List.length_append] at this
    omega

/-- Boundary witness: `[Nonempty β]` is essential for transferring termination from
`Step (β := β) (wordRules R)` back to `Rewrites R`. When `β = Empty`, `(monadicLang Bool).Term β`
is empty so `Step` is vacuously convergent even for the looping rule `ε → ε`. -/
private example :
    let R : Domino Bool → Prop := (· = ⟨[], []⟩)
    Convergent (Step (β := Empty) (wordRules R)) ∧ ¬ Terminating (Rewrites R) := by
  intro R
  have hempty : ∀ t : (monadicLang Bool).Term Empty, False := fun t => (termToWord t).2.elim
  refine ⟨⟨fun {s _ _} _ _ => (hempty s).elim, ⟨fun s => (hempty s).elim⟩⟩, fun hterm => ?_⟩
  have hloop : Rewrites R [] [] := ⟨[], ⟨[], []⟩, [], rfl, rfl, rfl⟩
  exact (Terminating.iff_isEmpty_chain.mp hterm).false ⟨fun _ => [], fun _ => hloop⟩

end Examples

end Cslib.TermRewriting
