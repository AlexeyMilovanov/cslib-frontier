/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.InductiveInference.Effective
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Interval.Finset.Nat

/-!
# Pattern languages

A **pattern** is a string of constants and variables. Its **language** consists of the strings
obtained by replacing every variable by a nonempty string of constants, each occurrence of the
same variable by the same string. Pattern languages are the class whose identifiability from text
is milestone 5 of #8452, after [Angluin1980Patterns] (source not checked).

This module proves that the pattern languages have **finite thickness**: a string lies in only
finitely many pattern languages. Renaming variables injectively does not change a language, so
each pattern with a variable names its language together with infinitely many other patterns, and
the count is of languages, as `FiniteThickness` requires. A pattern whose language contains `w`
is no longer than `w`, and its constants occur in `w`. Renaming its variables in order of first
occurrence gives a pattern naming the same language whose variables are below the length of `w`,
so finitely many patterns name all such languages.

## Main definitions

- `Pattern`: strings of constants `Sum.inl a` and variables `Sum.inr v`.
- `Pattern.subst`: the string obtained by replacing each variable `v` by `f v`.
- `Pattern.language`: the images of a pattern under nonerasing substitutions.
- `Pattern.rename`: renaming the variables of a pattern.

## Main statements

- `Pattern.language_rename`: renaming variables injectively preserves the language.
- `Pattern.length_le_of_mem_language`: a pattern is no longer than the strings of its language.
- `Pattern.finiteThickness_range_language`: the pattern languages have finite thickness.

## Implementation notes

Substitutions are nonerasing: a variable may not be replaced by the empty string. With erasing
substitutions finite thickness fails over a nonempty alphabet: the empty string would lie in the
languages of `x`, `x x`, `x x x`, …, which are distinct, since the shortest nonempty strings of
the language of `x` repeated `k` times have length `k`. The empty pattern is allowed; its language
is `{[]}`. A substitution only needs to be nonempty on the variables that occur in the pattern, so
the language does not depend on what it does elsewhere. Over an empty alphabet no variable can be
replaced and there are no constants, so only the empty pattern has a nonempty language.

These definitions were not compared with [Angluin1980Patterns]. The source may differ in ways
that do not affect finite thickness: it may exclude the empty pattern, fix a finite alphabet, or
name variables differently.
-/

public section

open Set

namespace Cslib.MachineLearning.InductiveInference

variable {α : Type*}

/-- A **pattern** over the alphabet `α`: a string of constants `Sum.inl a` and variables
`Sum.inr v`. -/
abbrev Pattern (α : Type*) := List (α ⊕ ℕ)

namespace Pattern

/-- The string obtained from `p` by replacing each variable `v` by `f v`; constants stay. -/
@[expose] def subst (f : ℕ → List α) (p : Pattern α) : List α :=
  p.flatMap (Sum.elim (fun a ↦ [a]) f)

/-- The **language** of `p`: its images under the substitutions that replace each variable of `p`
by a nonempty string, every occurrence of a variable by the same string. -/
@[expose] def language (p : Pattern α) : Set (List α) :=
  {w | ∃ f : ℕ → List α, (∀ v, (.inr v : α ⊕ ℕ) ∈ p → f v ≠ []) ∧ p.subst f = w}

/-- The pattern `p` with each variable `v` renamed to `r v`. -/
@[expose] def rename (r : ℕ → ℕ) (p : Pattern α) : Pattern α :=
  p.map (Sum.map id r)

@[simp] theorem subst_nil (f : ℕ → List α) : subst f ([] : Pattern α) = [] := rfl

@[simp] theorem subst_cons (f : ℕ → List α) (s : α ⊕ ℕ) (p : Pattern α) :
    subst f (s :: p) = s.elim (fun a ↦ [a]) f ++ subst f p := by
  simp [subst]

theorem subst_rename (g : ℕ → List α) (r : ℕ → ℕ) (p : Pattern α) :
    (p.rename r).subst g = p.subst (g ∘ r) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    cases s <;> simp_all [rename]

/-- A substitution depends only on its values on the variables of the pattern. -/
theorem subst_congr {f g : ℕ → List α} {p : Pattern α}
    (h : ∀ v, (.inr v : α ⊕ ℕ) ∈ p → f v = g v) : p.subst f = p.subst g := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    cases s with
    | inl a => simp_all
    | inr v =>
      simp only [subst_cons, Sum.elim_inr, h v List.mem_cons_self,
        ih fun u hu ↦ h u (List.mem_cons_of_mem _ hu)]

/-- Renaming the variables injectively does not change the language. -/
theorem language_rename {r : ℕ → ℕ} {p : Pattern α}
    (hr : InjOn r {v | (.inr v : α ⊕ ℕ) ∈ p}) : (p.rename r).language = p.language := by
  ext w
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g ∘ r, fun v hv ↦ hg (r v) ?_, (subst_rename g r p).symm⟩
    exact List.mem_map.mpr ⟨.inr v, hv, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f ∘ Function.invFunOn r {v | (.inr v : α ⊕ ℕ) ∈ p}, ?_, ?_⟩
    · intro u hu
      obtain ⟨s, hs, hsu⟩ := List.mem_map.mp hu
      cases s with
      | inl a => simp at hsu
      | inr v =>
        simp only [Sum.map_inr, Sum.inr.injEq] at hsu
        subst hsu
        simpa only [Function.comp_apply, hr.leftInvOn_invFunOn hs] using hf v hs
    · rw [subst_rename]
      exact subst_congr fun v hv ↦ by
        simp only [Function.comp_apply, hr.leftInvOn_invFunOn hv]

/-- Under a substitution that is nonempty on its variables, a pattern is no longer than its
image. -/
theorem length_le_length_subst {f : ℕ → List α} {p : Pattern α}
    (hf : ∀ v, (.inr v : α ⊕ ℕ) ∈ p → f v ≠ []) : p.length ≤ (p.subst f).length := by
  induction p with
  | nil => simp
  | cons s p ih =>
    have ih := ih fun v hv ↦ hf v (List.mem_cons_of_mem _ hv)
    cases s with
    | inl a =>
      simp only [subst_cons, Sum.elim_inl, List.length_append, List.length_cons]
      omega
    | inr v =>
      have := List.length_pos_iff_ne_nil.mpr (hf v List.mem_cons_self)
      simp only [subst_cons, Sum.elim_inr, List.length_append, List.length_cons]
      omega

/-- A pattern is no longer than the strings of its language. -/
theorem length_le_of_mem_language {p : Pattern α} {w : List α} (hw : w ∈ p.language) :
    p.length ≤ w.length := by
  obtain ⟨f, hf, rfl⟩ := hw
  exact length_le_length_subst hf

/-- The constants of a pattern occur in every string of its language. -/
theorem mem_of_mem_language {p : Pattern α} {w : List α} (hw : w ∈ p.language) {a : α}
    (ha : (.inl a : α ⊕ ℕ) ∈ p) : a ∈ w := by
  obtain ⟨f, -, rfl⟩ := hw
  exact List.mem_flatMap.mpr ⟨.inl a, ha, by simp⟩

/-- The variables of `p`, in order of occurrence, with repetitions. -/
@[expose] def vars (p : Pattern α) : List ℕ :=
  p.filterMap Sum.getRight?

theorem mem_vars {p : Pattern α} {v : ℕ} : v ∈ p.vars ↔ (.inr v : α ⊕ ℕ) ∈ p := by
  simp [vars, List.mem_filterMap, Sum.getRight?_eq_some_iff]

/-- `p` with each variable renamed to the position of its first occurrence among the variables
of `p`. -/
@[expose] def canonical (p : Pattern α) : Pattern α :=
  let vs := p.vars
  p.rename fun v ↦ vs.idxOf v

theorem language_canonical (p : Pattern α) : p.canonical.language = p.language :=
  language_rename fun _ hu _ _ h ↦
    (List.idxOf_inj (mem_vars.mpr hu)).mp h

theorem length_canonical (p : Pattern α) : p.canonical.length = p.length :=
  List.length_map _

/-- The variables of `p.canonical` are below the length of `p`. -/
theorem lt_length_of_mem_canonical {p : Pattern α} {u : ℕ}
    (hu : (.inr u : α ⊕ ℕ) ∈ p.canonical) : u < p.length := by
  obtain ⟨s, hs, hsu⟩ := List.mem_map.mp hu
  cases s with
  | inl a => simp at hsu
  | inr v =>
    simp only [Sum.map_inr, Sum.inr.injEq] at hsu
    subst hsu
    calc p.vars.idxOf v < p.vars.length := List.idxOf_lt_length_iff.mpr (mem_vars.mpr hs)
      _ ≤ p.length := List.length_filterMap_le _ _

/-- The pattern languages have **finite thickness**: every string lies in only finitely many of
them. -/
theorem finiteThickness_range_language : FiniteThickness (range (language (α := α))) := by
  intro w
  let T : Set (α ⊕ ℕ) := Sum.inl '' {a | a ∈ w} ∪ Sum.inr '' Iio w.length
  have hT : T.Finite := (w.finite_toSet.image _).union ((finite_Iio _).image _)
  have : Finite T := hT.to_subtype
  let S : Set (Pattern α) := {q | q.length ≤ w.length ∧ ∀ s ∈ q, s ∈ T}
  have hS : S.Finite := by
    refine ((List.finite_length_le T w.length).image (List.map Subtype.val)).subset ?_
    rintro q ⟨hlen, hq⟩
    exact ⟨q.pmap Subtype.mk hq, by simpa using hlen, by simp [List.map_pmap]⟩
  refine (hS.image language).subset ?_
  rintro _ ⟨⟨p, rfl⟩, hw⟩
  refine ⟨p.canonical, ⟨?_, fun s hs ↦ ?_⟩, language_canonical p⟩
  · rw [length_canonical]
    exact length_le_of_mem_language hw
  · cases s with
    | inl a =>
      refine .inl ⟨a, mem_of_mem_language hw ?_, rfl⟩
      obtain ⟨s, hs, hsa⟩ := List.mem_map.mp hs
      cases s with
      | inl b => simp only [Sum.map_inl, id, Sum.inl.injEq] at hsa; exact hsa ▸ hs
      | inr v => simp at hsa
    | inr u =>
      exact .inr ⟨u, (lt_length_of_mem_canonical hs).trans_le (length_le_of_mem_language hw),
        rfl⟩

end Pattern

end Cslib.MachineLearning.InductiveInference
